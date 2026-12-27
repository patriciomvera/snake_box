import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926016521) (leaf 79791760605869319544422404)) (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797)))) (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 87420906365063) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))))) (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059469) (leaf 120899075936032527735685256)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1237015) (.fork (leaf 30238650327047) (leaf 47830836371463)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 119307280490633) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361547) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111123) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 18143888236557) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 106113677910169) (leaf 123708011454623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229436549) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 57727112241161)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751766697) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568007182266614972436) (leaf 103915996995749))) (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 103915996881045))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702859460773) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)))) (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 66524816023607) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 57729259986953)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035271)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 59928551710733))))) (.fork (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 121510062301381)) (.fork (leaf 114912724033677) (.fork (leaf 121510062301325) (leaf 130306155323533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109789777520525452) (leaf 61028197523471)))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113)))))) (.fork (.fork (.fork (.fork (leaf 140244250453817950360633488) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 121510330671253) (leaf 134705007206549)))) (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 65426781003847)) (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882121)) (.fork (leaf 66526426865737) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)))) (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345474265) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15369789603) (.fork (leaf 15504007363) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 130307497681061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))))) (.fork (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856913489)))) (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 68727329300565) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929)))) (.fork (.fork (leaf 66528440393785) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4243773) (leaf 4227393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327)))))) (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4342105) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4440461) (leaf 4489613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4440525) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4473321) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4489711) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 483339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12214255635) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))) (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996)))))) (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 117661971955796) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x144c8ffe47ff97dd5128e0e7603ac01de80f0c8788078b85c16f3e423dd144c8ffe47ff97da1117e0481039c03abc1dae876e03b88c2cef3e423dd144c8a27432723ff91ffe5f4944fd013f813fe0e7f03a083af81dee07b503db03dec0f7c8f7f03e003e181f0e5e5f03dc347400f8c8679192183ff90ada05a0abcd0a2647ff37badbe88873abd8d047c6fa0212240e89705a1ffe5f37473781d880ed88ede03b902cfca38a1d92144c8ffe6f99a3f9ef65428991ffc8fff2f95a1f411f4e0fae097f5e7c851323ff91ffe5ef92f91a18680ff0be12bcf90fff2f8783fb80ff2074d07cf83ffc09805f1403ee228991ffc8fff130c821eee7ac28991ffc8fff03d2a1352790c28991ffcde91051323ff9bd0e0a2647ff37c110f8a3739bcf90a2647ff21680167e5efc07dd03ef86b7b77daa3a007fe13435e7c87ff82ff80fa40ff707f7a28991ffc84d62ec9a3ff90b400b3f07fd217d87ddc28990b848c9e47ff23ffcbd1e5ece42e88174817fc0cb7032e01d441dbe07d207fb83fbd09ac5d936f6a147901f76887bba170ffe6f5b955d817dc0fbb5e00dc1e851323ff9bd928785026b5e82851323ff9bd868efb03c60d68ef41c1005bd76841503b103b780ee451c52dce876487ff97ab81f3e07d0bd6b0a266f428ffe851323ff909ac0fff279096db510f61f72144c8ffe6f4e17a44144c85c247ff37a7d174c061a07fb01358a3c80fbe443ddb6f851323ff909ad79f2144c8ffe43a201d401d4e0754026b17a4cba523a3a1ffc856dbcfb07d519255e7c851323ff91ffe043e073781ce80e9a8e9f07530d6baf3e4135417df764e0f135c7a1ffe074c076b01fc90feb79f2abb1797abce28e9703b501e100f9c0f9e07f301fd0bb26dd1e4a78483c8200379b508180efabb010a2742e0b7979172c07c403eb1797c0fbcd1d007fda19e4094405a0027e55d782a55c3c82003791508140740074383a78bb26de552e1e07468513a3ff90a9451d002f904db517de0755435e233d813ee0d060513af77029e004a2a8890a2742e0b78d90b9207c107d301288bc6ed1d003fe219e40b4004fc20475524ae1e0fbaaf16a1d781edc0f6f2f1781ee5167f6d9a1ffc856d98e90ffe6efca1528bc065e102ec9b474026da86bc46bda1af92f920cf6067d833fc1a0c068a067f178650ada4cf6af528a27433c853c0144e84a202d0155d5135d1ece144e8ffe42941767d094405f607d7a5f240cf205a02b9c931046b4b2632144e876129c603b9d0cf209f70513af76c094433baaaeb5df643b0970f0763d74b4bb5685f02e9483e3cb1888b1e05132289d1ffc85a0025103efd7552867502f882fb813ec06bc46bd235ed19ec067c067d834180d200698034501a58254c5dcc42930401d0e6087324733236b80db40db7037a81c946a9d4ca20f42ddc642b41515428e6504a967d047c4513b76cc28e60794428282578bb6a885e1aa7223b878c886da1ed521bb00de014ad87bd0ffe456b4b3e8513213d00f5a8ffe4a3981320a0208c277c23040042e0b764d0a540a5607c7b75041f5e8b3e2da4a2178262ee972144c8ffe47c7b7668ba7e3ebe0b400a2747ff211600ada04a2027e563d87ff23ffcba7c04582ec3222fc1cde075803b623b7cbb0e51e40ec9054aba530fff2ebf23be80f08078643c414744b8781dfa0b848c9e47ff23ffcbac885d002e8832dc0cb80e9f03b703fbdbae051e41f770a2647ff21528b9485d69459f174fc7fd55ed8bacc5d3b1ff50a27433cbbed87ff975800e9a0ed7b9975d5a43b503e780fea5c1542a55d1e847bb75150900075e03b081dc4baa00ee768e8170f29c64289d190e06791eed97528b73a3b1e1ffc854a02b68289d0945576a1ffccc3a28f2174a6e0ec28991ffc8675ba77047c4244839dae0b4321cb83e51d02e9681300ba648edf07dda21eee8e43ffcba5c07dc47dbd086ae8f5d2887ff81f411f4e5cc20f91087bb98f0fff0260021ecb692dcc7058f016740b3207e86e7087ed83fa973d07dbc3ffcba1e5d1645ff03f98b94a3fba1ffe5d0b474301d800f6a0f9f43e95cc787ff81fd01fee5ca50ff10a27464f23ffcb9fe5cf5465b819701d3e076e03e003fbd094573e2193c8fff032c83a980ee20f872e6387f9859f97285af6d71f6b9e28e9703b503deee22428991ffc8fff2da4a2c78167e05a102ce816640e9a0ed703df01fe90fd087ed433a83ff91ffe5cce42f805e310be20d7a46bda19f019f60690034c01a280d2c12a6026401e95b9828c1f7c235c462e252155ae64c3ffcb9401e961ffe5c4e0f4b0b3f2e61172b8b69287ceb94d0528b95705c2464f23ffcb9748ba6032d172943fcc289d1ffc8fff2e5781d380ed80f7e03e816db513ec0ad694ad5cabb959047c4244dca5843ddca883a283b181f5d718ab94a874c03fadc44859fdb4987ff215580ad96f7298013cd60b848c9e47ff9724d174c0ba7032c819681e2e07d503fcb709128d570f2144e85c2464f23ffcb8f885d102e9032dc0cb80751076f81e200fa40fef4a35012881f768b3f2dce021ecb6ba4f3542ab5b71ae1da1528b8825c222e3b23beeb8f4289d1ffe5c66429401d881edc07ce07cfa1288167e5b4959a421b650db407320803cd8e87ff971851d8c07d0459fd7ec851323ff91ffe087b2e2216cf1163c0b3f02d0816740b3207fa43f421fb50cea5c462e252155809800ffe456b0f9096c64f1de1ffc8fff03f1215b2dcd42899146d69b61ffe0ed62ddf87f287ff8251c1df4078403c322cfedcec1001b870840ca3a50a2747ff97088b84c852803b103bec1edc0f9f47c7ad69409444c410513b707c23b885a0027e498cab8f051aae0ec1f5428d43efa08f8848903a25bed8643cd909d52d7ad87ff81f710f900fbb07db81d901f7d70320ea36fb6144c8ffe6e0581f201f760fb7077f01d186b7a5c06b1890a2647ff213580ada43f787fd0b1e2e00a1ee1a3a005a00f8d0a2647ff21358b7ea0ec707dd01d18144c8ffe42d015ea90ceb43821ffcd1d02df823a780adb006e7bb63ddc02d057aa8200a3ffc104c0827021f01ce00e82074e475396f7db7c0d1d002d00756859f8e8e898b95760b73a3a3a08f8dbb32deaa12201dbe0764459fdba6864f36f19b79c8cb703a883eed167d6ef6b798dbb91d1d5bc843fa83edd167d64620b405b8ab6df5bc307db943807dfd6ee4b77c8fe703fa82cfec8c56ddc144edb66025116e2adb8c11f10912075103aa02cfcb7156cf2144c8ffe433a96eb00ee807561d52db9c823e36e9509100edf03b222cf8b7156d26b7440e8e02d05b9c823e22cf8b738848903a8821eeda4d6d98b6d15eda1ffe0ed7078701f40b72407fa6ac821686dc5c28991ffc8c87033a956357ab45b892db9a217a0dd428991ffe0b1e02cc816740fda87e85e7421454145e064e5ee4b6860876206c4432b219f01b4f0ec20b405b74459fd0e0abd4baa5aac82152adb6d6dbdb6c43eeeb230db491f7d0fff07f781fe40fe45b3c0fb90fe703fad91887ff83df90f8407c5b5030a2747ff21160aaec056cb6af0a2742b4130010adc0adf2abb027d8b698d37a6da9226b83cd56d40b1023d3a144c8a360953363a28e7c289d0f3489ae9e6905c2464f23ffcb678861e0310032d80ea80ee603fca289d09445087144f0fff2d2116cb913f40741075f01ef91f0c11d12d4116cc0865167fa144e89f7b5a90fff2d91a3a9c0ee407c403fc36a0d0db4073208039562ad0643ffcb62e8750076f01f041fdcdb1a46439023ad0d4289d0ff88679ab150a2647ff23ffcb5b28ce6033a81470b616874003a103afcb5023dfab5ccdaef2d7916c150f1cdafa144f0a276d7b16bfcb5f88faf44fbdae98513a10f8b5ee1d56144edaf944fbd67983ab03b9ebd6c13eaabac289d148e5ad403ab57ba8513a1dd109456a8e144e8525052316920acf20756b5cf07622b3c8fafab3cd75f8513a3ffc0e9c076c03fd22fec13ee5a836c9101b680dd83af514215ac0ad3a047440802847c6cb35ad28513a321ebdf43ffcb4fc5ab5076b81db00f0c0f7e07cf96a0d0db406ec039905ce8b578ba7705fd8a108511c4a14047b211e9936926e21ffe07fa678a83ff91ffe07e242b65986823e36a15117e090f03ac01d88b55207664b9d156951b9cd66d0dd30a2742510289db51c0774433c8289d13ee05c25d4ba50dc0db4072103990456516fe8bfb0978a2a99154e9418039622639131e8dae05ef81789ee243ff90ad8557603ae2f088784c12a61e323490a6cad6a04b50569e20db3699aaf7a289e0ebc0ef607b759188513a3ffc1cde074003a6b5ef4144ebaa00513a27daabac289d134e05250293028fc0a420a46b4d91715254d0a274260026b80e7834d003bada64870f81c96c83c3c981d6c5a5d073d03ffcb2300f7e9e3b0ffe42b61694d1d6c0e7a2d2b15feacc343ffc0e8458b91efd0fff2d24169391efcd8ac1f1d0fff2d2501d3893961feab01ad6790ead047c47ff8243c0ed8cc564a26077485132289d1ffc8fff02b416891117e0e6f03ac03af80ec4076c476f01dc80adc0766426b155d80eb88c1f0453947a8ab9c4d890513b62040ee8867904fb8a10aad2c28991ffcd964026b03ffcb42289fa03a081ef986500a27425159fe86cf21b4119ec0cfb06c3835ec2f18f7261ffe5a09475381f100ff08a2742510f986cff410010b828fff2cfe21290094a0739075701e191e1e056eb2710a2744fb59e2820023ff9b2d059ee420503a780eaac3f745f705e310d788cf603400341a664c3ffcb3a4876007b703e7d0adc07c94513a128813ec59e2429355caa9b92401d0e60873143992399d1b5c06d8036d036e81b9c06f506f381b640e4a06ee85370a2747ff966d90f820fee60470128813ec53724803b0c249ae607304398a1cc91cceac5306d701b600db40dba216a237380dea0de7036c81bb80be10a6a1ffe59ac43af03b5d69a00a274251027d8a6e4d8517bd10a2647ff23ffcb2300f7e03fd219d4b30c0a274260027d8b31c3af707ff96655942886ec4376a1b681b6e07250b8d2f88ec91c3ffcb2d2559d5b1901e9578eebc22254d0a264513a3ffc13ce04f403d82ebd4b2f811f208f88a264513a3ffcaaec09f61d7b965dd09e807b06699b56600db406ec250a12f887ff81e61b2dcca14437621bb50db40db70392cd8887ff965a4a39e12a625f687a582f84a108200a11f1088408869ba90401423e2289d190e595c42210221813ef308a08f88a26464f23ff91ffe594b44fd014000a02074003af03bd81edc0f7e43e081f1009ad62e6144ed928433c815b813ee0a276c96a269c0a4a4328020021705b26e84a4025281ce41d5c0f0f078b1574477fc289d6c88593143b001f50ab941f26811c0a275f308d342c8c44744b2548f86af6f55756ace10928513a5f20939685252ace4a14a5f98798836b21b650db88dae036d036e81c3c072c039901c9a78cc11f1193cd8c442d102d180cba0fb7443d96400af668e3f4390a36b80db406d607238387c144ebe232bbca2a9d148c3e56453b33a385132289d1ffc8568056f815b80fc2d5760251027d8b1c258f0433a81474ab6258c80fed58ec2c6401fd9b1d54dea144e89ae1e5f58e8210687a482f805e311af68cfb034504a98a92d2f7208028a264513a28d8146e05152c62963200fec84f407afb4119ab30052002910f33111ec88e7046b810590dacbdf946d7026f809da5d36144e8679281b35d2aadc87a4823e23279b14c8500028081ee5b1728568098b03dd910f73bda144c8ffe4260162b01f1c8675079f2f088784c087b292283dd90add3be6144e86790513a21ec09443a987b870a264513b5ed8b06485682c20a2b7c0adc587844f3828d80a2a5896427b15eb50cf361ba144ed87f2bd6b623d0a4a40356c40be3e8513a1288a7b69007439821cc91cce8dae036d036e81b9c06d903770cd21d35cf088784d4912144e86790251155d5144ebbf744d755ba8513b61950cf20a274251013f0aaea887b2605a17c2c36d52a9dfbc289d098009ae05132efddabb6d856428b55bb8513b5eb5094458550513a130013ec087b2abab302d0be0178c46bda33ec0d1412a695bf0a27429201498200e87304398a1cc91cce8dae036c01b681b740dce037a8379c0db2072503770f88c74b30a6a9f3e58354803a1cc10e648e6746d701b681b740dce036c81bba1354289d09f01473aaeb0a2742510289db01c581403ecae9c878ae86da06f701c94098057f44b698321ca1c089f602f805e3108b00d7b467d81a28254c581642930401d7bf54ca2a66c931795bf57f44643821ec1ffccef626fa07a2826003ff9afe88c872bfd143812f1886bc46bda1af919ec0cfb067f834180d140cfe02b604a987322d2420f430ffe42b605ce8af783e716bf9be3e8be4d7c09f38b5f0178443c2609531519da4850c9a08028a2742e123ff91ffe052c029683dbc1f3c07d043e435ed80944087b04fb12f9108b0056c0513b5f5826585512a7b70a264513a19e4200eb73403ec21cc11f2e8dae06e7038787998855242f810b51a39e0590095301f359bb88475027a07ac8513b5e9d0cf359e6148f5eea200ed59e78070a2742928f9c2bd7cd616ae7c28991ffc8675aeef047c464f21688168d3a22144e8a4e7ae507fe03ec03feabd3c3efd1ffc856d9f414f9f051323ff9af10854a026b15ddcaf1a579544f3821ec6b0e53db4803b0d6d0e648e6642f8577fabc7ae9650db88dba03930f88ebc3d302d0be15e1eaaec558803f32e9c884d13be2a6583ffa10f60a276bbd214900a4c10074399239990db40db7039285c6997e61e72aeba289e0802d7620b850a264673028b80a320a37028e84c1593720d9e436821b4919ec0cfb067f81a4819f40d7b068b95d6c1ff407feaebf0dee070f81c95f19c289d094417c91ac353db82e135d210ba0575449cd0514427423d3a262e574e49b683eed77dad74a732351cb07ddaefb583748f4e4453d48982e123279ae748ba6030f01880144e84a2027e0f77d0e588dae036b05b4e5f755ca6b9bc289d13ef5c0eae64cf9f0be49557528d4f8fa144e84c004fb81288144ed55d44d715c850ad15c821ffc861409cd04db4144e89f72b900128aaaec3c9eb3cd56c477ee51ce08028a2742e123ffc129c094f0254039dc0eb2077c03c283c390f14078d040f81300ada285f02b7615c09190e067904fb816807c6c04c46600d5cfab6b8a27878f347402f188efe46bda33ec0d140b3f0513b5bdc13ed5a62144e85681f4eb4de9254c085e2a4b0128813ec3e3e26d3536885132289d13ce0a36051b81454adbc0f1e68e8013d009440efe43bca2cfeb454289d190e067902d015a610ad051cbadad0946abad3e9d4513a1288aabad5b91ddf0a264513b5a6cad6c89e7051b95a610ad04f9f2b60a321c0cf2552768e590791864cfa76144c8f1e68e8013d01dfcd6af43bca21ec4586102821939344851323ff9ad4c0f1e433a94740ad5c3bfa7d3b5a22144e89f62b4c215a07d3a8adf28e784a9a6e8c289d0cf209f72b47215a01dded1cb087e8fa7583c892a6a92d05a0078f347426be4289dad1c8526033c819e019dc0f1e68e803bf910f6f082ad0e0a2767cf8ea869edc21ec4ba2131a9cd21e02144c8ffe464381358144ed67c077f22fecacfa852576534c03aa490ffe42b684dd0777c11f1144e84582b2ba10f80e700e7603a081d100ea004840251566886d7036dc1c8e0def03884f02a8e283a392898143705fd95891193cbbdc443d8155811ecb3454553a1b680af80e3712f21159ab1815575aca64328ac953e3807ff3562881b8074661e8015b4ac8e85f087ef563c2b2015628a39d59090db40721039904f188acc1ba00e4b01621ffc854a02b6d625a21bc98c820021705094804a5075703c3ca3a693da1d2c82fec751c9317aba310925eb921bb90db40dba039281cb81cce108e483b9515c326503724c64100508f8d618423281d91144e89f705fd819350e5a86d8038055d08200a11f1abd0881e0208012141d1c8a2742e1227dc17f63e754326a1b680e58872d472f2397d0e420dae036c036dc1b7406e40380038581bde071003750128810f608f6423d2456516fe8aa7455322bd80b1204765e00b3cf50aac0521029f21788098c84ed138d558a2aef0a278513a13f0094451c226588a29082fad2ea26db09f70847051ceae7d56c656fc1ce0abab0b520ea1472e7cc355d6135f5576144ec77c027e132c544bd550077748e3075b4424aaaec2899146e13056a44b99e8200228990b82852902950295814ae07d1040781714171c3a44428b04a99aad63cfeaad63c7e1e3e8ffe44538307c97fcd4a81f6aa1349a3f41322144c8a2e028c84c15937206d04369233ec19fe0cfa068b95685cc8c100508f888c7023204798513a26b8a92c3c7e9bc21ccaab1d3c760ddcb58546dd0399dd3bc37390dd28dae06db81b581c8e0def1f11c32587ff93c7c3ee415a20f243ffc0fb8d1d00ff50a27427e4c0c8513217050c9c8ffe42b4015b8aaf4d57645ff818000ff8867505f710e8030b43ff91f8c07e645f74e97aa598ffe82e0b4f6d190e555d45cb02e5c0ea4519f2ab514f703ef552607ff43ff90a94056d28e10d7499e3c498c436d0a2a00e0c070803991516216a428991ffcd5442a93a14a01d0c0760077d81ed4649404582aa6b4e241f1eb5a5221bc98687ff218440f92856c221b8a1890db453dc038a4b5884a381de81df453dca3a708f7432723ff9114e0c1f2188a34bd0d30869a467b019f019fe0d0606c381a241b3e06b0095304c1408b48c2f44470303c155e369b120d0a2647ff21358080285c247ff34fd4a9fa852c0296817501d0e076107d3154490ad03e6e436d0387c0ad43b700f91550a28e581f21aa18c386210741ba83e5215b9dee417c0aa083e6e436d0387c0aa153faa9fe07ca68e401f2110f72be60adc51cb0f91040142e1352b5129c094f039d03abc0f12081f020881738173e54b642b4153281e0ed4e36a73217c009888def46db8397a303d472c83c8c23e7d3b07826a6d90b51163e0efe5f4eb52c1870d08f20be004c4437aa1bd90df08dae036c036e80e180e1603889472c1dfc856e029f0152410f6154a0b0054c6463d152eaa62d531087fd3252193c85f0026221bd51bde8dae06db81cc01cbc35980cbd05f00326239796b2e13127cdc86da06f754b282b651e3aa57a21ec9a2506e9e00c3ff9a3c83bfaa8a2131729ee546aa8f1b51f43d3410011ffc8d2f434d233d819fe068006830361c0d605467422d230bd105e0aaf28fd8435860f8229e8f3c3ff9183e08a72106b5224a3f44b134264034190d0c8cf6067f8363a5a442899145c05190982b26e41b3e86d1433e019f80d300d2e02644a978513217050c9cd1e3430001808170e08a721d004e55145c04d2491721a6119ec067c0683033dc0d130c2e0e8c0ec707dd5461845ba22d9210a0446044701140871cd7490db406ec038301c200e644994442f10fb10be150da0b84be44193d06bc46bda33d819f733ca1ffc854a0a7814708a83e544261fba2fbc0be4136d435e233d81a0c1119442f47b2a4c6b467c9e3c2897216a217c06ba4c92d436d01c180e1007320513a32792da6886e036b236bd0db8be1f06d701b601b7406f503960379c0e4c064c4326af818149e86700289219790cc8970e0b828e9e03b682e1c0b8c0a275ae921e99a37a53f6436d10b51087816d34437036fc0dd806fa06fd01c180e1007290399013280be006d646d7a1b717c3e133606d701b601b7406f503960379c0e4c3e060527b46e9a2ed45eea33f22ee1cfe0ef703db14f700f708ffe42b68d90da38405c2464f33c78514842d442f805b4d6ba486d6436e21b681b5c0dba039901cb00e4cfefa10f6ec32a6e4885e29bb14f4d0f6a07c668e8021ec3dc54f281f5e078e03aa83b9c0ff80ffb07ff221ee99641001144c8ffe433a94f09081851d0043d877e82e0b4ef5172c51d0043d87de8513217051ffcd3aa42e483a780eda0fa628e803ee909ac3e7142b4015b8272ad1c107e32363923992fca144c8ffe443d94c40a718539229c794e791f1e84d607ff215b5d78d47400fb2d0864bc621af11af68cf6067d834180d1440e542b44cbe820021028a3a01d1a144c8ffe426b538882002205ca3a03b1e0adcf9c61ffc856c1d78906e92f1886bc46bda1af919ec0cfb067f834180d140cfe7caf41ba4bc6235eda3ab07ae1df60f1e68e8021ec77f410050b84d36044a7012a01df6081f078f347401dfc9344611a21bd915be056e036c036f80df908ee08008a2642e0a3ff9a670840c0252012940e720eae03bd03be8100e080e03c7347400cea077e699f22fb896288568026b03bb9862288a70697a1a6119ec067c0340034180d1204352a1d0a2647ff21358962885680ada8eeea98694c40144c8ffe426b14cac1f5e0755077381ff01ff607c628f20fbf851323ff90ceb4c9a0be04c95131f53235ad28e9007c7c3ff9a3a00fba03a303b1c0fbc07b82870217c017dc178c6674235ed0ad00cfb282501a28254c4b560f43052803e4347403ec428991ffc854a297d214a01d0e076103db03e980fac07a065f221f6109a8056c033a9478c784c3c22a48b08f74513219391ffc8458026b148990cea52e9427f027fc0f6a0f7f07c30da652f18bedb1af508f742e0a1939a5a68bff030103a780eda07a65f7012c511f8c856809caa361d114e4ced467b022380d100d2f1fc68906820023ff9a586840a03a90d8192f1885f005f701af1751e0cf60747a1a001a0c056c9993040042e0a3ff9a55a852902950295814ae076003ea0203c0b8a0b8e079fada650be03abc5d47815b0746a8c1f0453d1ea820023ff9a4e0526d43b803d3d7de236995f70147610be007e465d7a1b68183e08a7037601be81bf451ea026514a2519ec068006830361c08b4cbf24617a1118a4fa8aaf021aa1a25109c10653ea70a26434a034bc95f484c820c0a1349122e04b5050b0263920503d9a11ee847c4513a3ff90888088e048332be9092a0cf6048b2361c141ee6ae144c8ffe427b51e58200228991ffc84c01f7012c510ad052514403010181d6eb60643b2af098183e08a70bc6347e80d788d7a4264033d80cf80680034c010d409a48516116d524803d12da650be0178c46bda33ec0d1412a697b53c261e110f25d254c3c645f6aa23dd144c8ffe42f882f9c2f1886bc46bd235ed19ec067c067d836980d200698034b013209626851505178f8450c8a4a974919a184808a40cc642d40906851323ff91f5e0755077381ff01ff607c603d4ada650be03a8f03f32bebca3c60c1f04539181808008a2647ff347a896aa851528fd0132009a48d2f434c21a6919ec067c067f834181b0e0cf7035812fc908b48c2f422302abc081a884e0acd064e47ff21a510d2a86964697233d80cf80cfb033f0361c0d300d7b0368830bd9e506cea144c8516095321a258c04345a17dd30360adb472e9e36939a435e235ed0d7c8cf6067d833fc1a0c068a067f4310851323ff90ceb342a19f6068a254d51b70efd077e68dba152a8a24345d86848cff03691305851323ff909ad2636144c8ffe426b4612851323ff909ad46ee0b391df2144c851d095324ca49cac2c789e3d31460adb26360b828799079b05cc82002289d0b828fff04a381290094a0739073b03ab80eb00ef6077d01e100f0c8f0f03c403c581e2e078e433c827dc2e0e16c7a31305a028a281005193cb5d2421e01b686da03585142f8a2380e0c0e370390823d908f49fe628ac8105941e0847106574c7e87ff215b4a30292a64344a19f00d3043111ddd0eee4513b4575140c04a228b79369823e283914b42091645af268e823e23279195c051244838970d0b5d326a08f8885e02d00d7496da0358514470f70d0db408f6423d3456409300706048b331f908d2288750f7077568ab221789f3f451a0802b55a447396708513b452809440a2668a5a1428142c07784513a141422fd301a9372424e144c85151a62af9cc697c1681fddc2b79eddc1001144c8a2742e0a3ff91ffe0c87033a817d8a2328947025201294094c0739073b03ab80eb0077a077b03be80f080786478781e201e2c0f17040381288144c8a2747ff213580ada501b2698a279c2d8e501c4290033b89a5e16d3599d0a2742e0a19391ffe5103430d030d8186e065403a903a9c0ee0077203c601f580fe807f84251028991ffc84d602b6cfd0832723ffca1e28655074f01d401dbc078907d303f981fec0fee4513a1288144c8ffe426b015b67d9d438ca1cc0a2647ff343ad1d2f43761ffe50e003a682899a1ba3ffa1ffe0f7b287007be87ff81da81dae8a2768432128a86e4135a61dd435113f4074003af028991ffc84d60a350f3e88e883ff9a19a50cb445f839bc1d7d30ee087c0738987f508b2693143190ec207b6a12b0ffe685323aec1dee07c002b6942f485a8c77c51fb0a2747ff22c780b38059807bba1ef12a2a14c60a77a1865299209e7030281ea970f64d24436d01be81bf40a27426505bf83c8c2899a12a8eaf03b7049dc9f6842d45f1a142607bb484f4075d2d340a1194062144c84f6021a36e387ff342490ad44cf629e01b43458f04dd01dde477c297d378f9a490ffe475301dc41f0f30ee13ed2fba144c8a2747ff23b1c0e8c0fbb03b203bf80f900fbe03dc83a380f7004a2026b1416428e6047c45132289da0c0506444f3813d0a094879443d6af6a90a0a4d24436d01bb00de007089f754d6a458f05f249892da660ad04c52442f05f246d32d04a058f4d6a8513a14900a4c1007439921b680db2504e26b522c782da70eaa144c84f40b69934843d6c289909ec04f403d6a11f1193c8ffe6818a1688168c0e9703b501e100f9c0fe603fa01fd9a06e476a1f6f4d33436d01c84144e84a2059f85be8513b3e349f3c4fa72815a128a81541e3a7d3410010b828ffe67d994061081804a40252812981d5c0f16040381df90bec391c458f0a4090b251dc29fb20ec703ef03e3ca0208b1e265cb40387ff43ff99fe8978c45f381af119ec0d870513b34290a0a095e2801a1b6a6924289d193c8ffe437d037e80e1007320527a1440099407a1432f21331197c060593990a2666c1a28d89a4886da037601be81bf4070803ca223dd08f88a27428282578149e8a1f026501e85122c8997487e8470c122e044404832114822d417050c9c8ffe42fb13f21172c0c36061b81dc09f52064646cb21b312ae28cf6067d8219a3995364008f88a2761ff33ed07b5c0765669221b680dd806f0038401d690a0a4fb85ff60a4f823e2289d0a0a3fed6aa10b1e989d05c147ff217240b940fba64c9a17d880368ae7058f4770858f11df1480532d03a343b9c1f5e075507fd81ff01f7e93740f5304a2144f0a2647ff219d41dce0faf03aa83fec0ff8078e07dfa4c150da08cfb067d035ec26da10e183970a2647ff334cd0db406ec037d037e80e10109227c0a1e390ceb3d869ec28a26432723ff919ce0674033a828b80a320a37028e83b9c1f5e075507fd81ff09372065646cfa19f00d20069803d4a10010b828b3f2691a21ec7866b4c565f922f1e685c289d9eba85050ad6cf52823e2289d149ecd86450f81328122ccf5442f84d23a7a601dd67a841e719a15348e0f38887b059f93429d1ec11f1193c895e04cba1331123e0cc70272a37fd0e008dae036c01b580dec3a592ecd05c24396239791b5c0db70723837bc9838263e9d483f1e144e85c2464f230180c080ffa43cd22fec12bc050504c7a51a4266417051ffc8c1e080e230bd178e0bae0b990ffe42b6c907a61d8ffea656b5d287ff93c543f143ff90ad90e120b84b31e1d3b8cc8cfe245ce875ee4f0f5d1c21b680dd92852799008f65d1c21b680dd84efc46d701bd41c3c4f024393236e80db8e9ae0b84be230553a2a99131c8a6f7c490e4727072f88e4da43dba77b53bd41f5e4ef39d590a2667570ffe823e2289d193c848a02430196009444ed14643819e409f843c821dd811e911ec8401675493ae91c3c87104388a36b81b6e0dba06f30391c1cbc06f81ee421935937ec9c542100277826342899144e8ffe47c7219d49cf285f004fb0f32011ec847a5d4c010050b84c9b4270722a991b5c042c037a82639131e8bdf7c1704015ee0a2a9d154c8e474392214e01b5c06d8020b238fc0e3d0f4a0cea0bee9d234ea84513a1495e72c2fec7c753a987838f34e144e852679cb0a27464f23ffc0cb80e9f03b701e200f8007d207fb83fbd7a0004a29d2b0ffe456b49ae9e0083ff915ac3c9796af047c464f33a150b440b46076b01e141f3c3c120513a2ded149c2dea144c8ffe6740a135a6c84289d9cf2894703ac03bd81df44de526eebcd38513b39a513f40ebe077b81ed89cd6ba7345270f5c90db406d9070f81c95f71c289d0944f34e080285c26730214b00a5a0ec607b78289d09450872144cce2e44f381468146c04f6027a1395c10f739460802847c420a022fc121e0e6f98730a2747ff339290e740eaf03c60128a6fac289d9c8e04a278550401423e2289d193c8500028081408090c065807ab2f32009443ccc447b240bd11ce0475046b81b68082c8e3e03908f7e50a4c0b7616ff0a2742e0a19399c328ca703a901dc00ee4078c03e2017100ca0291e46cb233d80d104dde451323ff910bc04d685fd0a27670521d000ebc0ebf03be012889c18087b07ff22b59e86c1b581c8ee99a144cb7391ffd0a2647ff21358144ecdf3439d03abc0eb2078926fd937d9149c0a47029285e6deb9421e89bf0849c9bb90ffe456b422f87ff23bbd15acf25e9bdc4def445f83b7a6d2530ea6efc289d9bd68ede9bc90a2766f3222fc09443a7266914da40513ae9cd149c3d72436d01b65d2cc289d981a852579af0401423e33745104c082702210221810f60a27473d227da610c1005144e85c2498b937150a58052d025110871835ec0341f6a87a0a6d7b07910adc085e0200a289d0b8484a22606a25380950081f03c0300d0864e077644fb04d110dec86d806df01bf211d4289d09440a27443d9303513ec0776611b226b819dc06787841047c44870243c1cde075807731364d163c0a27425103ff985f80ad626ca8f25c3ae506bd841a1d72144e84a226c54d8387ff22b5974bc3ff910bc3a550a4cbaf18513a26b875b4f88c97e65c6a144e8c9e51284d33a6bda251c0e740759077d934f485a88b3f1dfd0ffe66bc22b5a1fbd35a90a50076226b5a2cfe6b7c401d860e8732490d33488513a27d810f6357e9a4735a564f3173a0200a11f10b848ffe66a3a1054118e0464023301d609a7a0764459f811e11b9c8dcf46d701b600e320e47071782b589a7e3ce80324a19291d9e86300f880188415fc853903b4a9ecc2ead34ec85a8cd34269e8166025508fb65eec23ff915ac62b21ffc856d7feb040042e0a1290094a04a6077d0201e698c2cfe16a41b6474b30c92144e89f62e150a27464f21b590db28dae036d038380e6410072ca90ffe42b6c3f79aa74d21843d82cfdb4cc17090db206e806f70381c0e4a12c56689b0c9511ce097a02f50472d244623be0b8486d906f701c94258ac32542eaa25e8818410984bbc3ff90be005f602f893411167e1e5299e0887b0b69a3b1c0e8c0f8f03ef03ee80f7006d94bc621b680d788d7b5f37233d819f60568068301a2a65f533a10ad00f3699d30ffe44538307c872e30be1e4d33720802be6e617c01b680dd006f406f701c94799888f644c730c964cac28991ffc84d603cc85e310d788d7a46bda33d80cf80cfb0340034180d200698034501a589992079199914cc108010f1f47ff213200eb40c1f09530f84659f41008080a043522330a2647ff2217809ac12a699330a2647ff2da6510bc04d687d90ffe61fba17d83aad32a9117e075e2655a1b680e65321a0db3314e0802847c662f21b680e644c8f439621cb51b5c06d8036b01c0098b84c5344fd01d0264c419996f1d26b045b43db80f884c740f734bf30f290fff216a216511adcb605599b4c6e264601ee6643532291edd321a99108740990d4c8544fd1302a629d31ed20ee872646dd01b7098f84c7498a7047c6572091683e24c53864f219310c9a8c7a263aa1f1166c531bd144c8ffe43e08135826e83cfa59b0327a08f8890f073783af80ec40ede03b901d91144c8ffe6631217c262fc32790c98bed90c9b04d687fd072503974c5a846381195ba14170920ee064c5d26064d8200a11f1118e23da2da721221d8f0fb21f74c77c14508fba87ff23b1d0ada477c02c90ece8b69a1b652eaa06da03990401c81b8335f595107b51ad2c43787ff21d040ea00e8e42b6c3fe898bc3f78513a128810f64c27475381dc885a8c2f81e150f00c7c443ff247eb21ba50b200db707efa1c421874100508f8cc1a4221022181cf48a2744d7025780a0a3db12e3504b20c01898e8200a11f1982888c702328dd1447b4289d9822c08d7ab94c0f61943d5c898b8f00e01ed0d3a16a4e670513d0e9a16a41b590db88dae06dd36de8513a141412bce536098891487ae510560deb0fbb42b70fc78513a26b81e3ecbf2468321a1919ec0cff034a0363809912d22850e170a116e88b6444701119dda52fb079bcf09a589c8e311bfe870046d701b600dac0dd606e7ba6b8200a17090a58052d07cf03e9c0f94c2120f91073e03d20100111ee847c4513a3d380f500f1f65d08d4c8761807a94bc621af11af6c1eb467b033ec1a0c068c034512ea409944baf436d036fc0dd80dfa039482459092a090644470116908483bd344170106008984bb04503014208640247a4e9e9736080286d90374037b82e34981a799906f9437d237d91b5c06da06db81b640ddb0e0a08f88a2744838245c141e4b8d4803b0c240e6087314399236b80db006da06e701bd40dca06d921920a14de66410010802bb0c03d4a5e310d788d7b435f233d819f60cff06c381b40509c8cfe022201118081a884725ba92da10994a5f157be86fa8200a37dd0df88dfb46d701b601b6e06d606eb0373c1c1e0720038e36968200a19391ffc89974266a257c0c0a04164617a1b590c1c0dae032b21bd41c9e0cbe6e7105707cdd073e79831373259f234190d0cbc26067b033fc0d2806bc06c701320969285a075534b47652f0ffe8513b2cc90cf23c01257c92a4c1f760fb707473fbba59d2f08878c8cb1378ef4b3842d03aa58513b2c4c966486791e0083ede598cf25c7dfc10011ffcca5a2549906641f760e8e03eca3efd50c4a84223db01b68799888f644538307c1c7c0721022d222d975de082f10b48ef4d0f5a842604270ef90fc7cf00df38c1001144c8ffe44538307c08b488b644470111877a68426042712be919ec0d3f06c3830bd155e0c0f0fa9ae8d10d608514067f81a69a62d2b8c47bc10050b84852c029681048173c07c842a9238790e20871146d7036dc1b740de60374839780df03ccc5ee42eb704c741449addc1a200d280d2f23b48906820022899144e85c14293026b8957686884344a1a291a2c8cf6033e033ec0cfc0d06034801a6019f40d7b069705e3026da0f1f479781e710990079442d00efdd114e3e7860c0b2a5d084c0bc724370f1f47ff32a3d190e05f60bc62f09878c886bc46bd235ed19ec067c067d8361c0d3006960368023dd144c864e47ff213200f288b3f1e4632a610a1a050e048321959111c0c0f022d22678617c229c0800845a480fa111a0cd432790cb407fe652b8fbe879b8100111ee8a2647ff21e681e4e0f2f03ce239e80b4047b60797329a894dc079465368efdd120cb98b4286811480b6a0c1f022d2111877a68425042707f41125e8d5f433f068e82a5498c83ca2efdd111c53fe1ffc8d064343233d819fe0694035e036380990136d03ca2efdd114e0c1f0bb72303c617c3e780fb087c842d03bf78513a3ffc75ea0fff03d2a10011ffc8fff248381f710b42059d02cc81fe9755887e843f6a17c478443c26035e235e91af6bc64467b019f019f60d3f06cb036980d200698034b01b400f3084c81b9fa1bd50dec8dae036c01be40dfc06fc038001328943e49d54213025dd09cc0635026d0323d0c428e32144c8a274327214500a1a050e084ba1959169e0c461c518cc6823e2289d127c04a0122d047c45132289d1ffc8fff24e581fe90cea05f60bc621f710d788d7a46bda1af919ec067c067d833fc1a0c0d3f034c01a280d2c06d0067f04a980f4abc6443cc21320135c49d2023d223d993c449d5428682858212e87b0448b811c8122ca164144f86ec8200212d4084c098e4206a1bd5105c082f06d701169876a8452048b9097880fa574408a4425e1b9c86e946d7036dc1c8e0def7bd31233185f0a27427e126ac144e8fff1d7ab6438200a1709081c0420026322f784bfc10050b8484164270831587c0e131a281c289a08028aa7455321084f0fc10050e22bc5646dd010800df0263e83c8be8528a308a689cb0a2742930e9dd0e60873143992399d1b5c06d8036d036e81b9c06f506f381b640e4a06ee023d223d974d804015072a4145ef04a109b6dc28991ffc87fc547d019d40beca1fa8afd0ffa930c861a03b881f541fec13740f5104004513a17051ffc8fff2496a14a40a540a56052b81d800f9c0f9f43e881f500808080f02e282e381e7ec95a42f8017d81f5e867923db0e90d19ec0682068301ac892820f96544f1257874b4855604538116974a2223e254c8689433e01ab9cca4289d0c9c8ffe64a0219e492820f9664240a2780a988d47435221a9532d88cf6033e033ec183c0d9e06b301b140cac9115465f819842ba42b9e399c2899144e8ffe47d7a19d49266b2d361d5016486cf68f9642908e66a39f42899144eb279427a0d6057482de461ffcc9076485924859236876a03b681dc01dcec77c02fb052fa16a43ff90f5287a4245f017d855670b520b82864e47ff24cd8922285c805ff818000ff885f626f30ffe4a20b23180fe80ffb6484c6258513a19e648150ea8919aa4021ffe0fee03fc03b5c26e81e96080088f747ff9233508c004610231023180ed40ed743b681dc0100c0406047d023f88ef80ece64768d4d59090a25e144e85f009b6b1ed80d788d7a46bdaa25c19ec067c067d81ac80d5c06a924672297c15dc86210326a1cb11cbc8e5f46d7036dc1b74075a436b0391c1bde06ea04d72893a3f3c4ec87ff922ed917c9336246323f988ef83fba1ffe48c24a20b20fa45fc3ffc909a11c663be07f887ff81e950f491df2080085c143273214d0be0483e242331ed8905cc88045ff818000c02060203f4aa2840f4c8a5f24488438491348cf60344117b51a0e8684433e033ec1aae06a5055b21535088c4e161a0c0d4706ab042140a9a8ab65cdf02a18088c438e11ee8a26433d233dd19f48cf6033e033ec1aac0d87034c01a28737c13954483228b808a4134a11ee85c1432731849186c0c37030e03f591e9ea8a8052f921890cf48cf7467d233d80cf80cfb068301ac80d6a068a02ba24a98169c398b4843a2a5c0b0a892e160d0a27642e043150d108cf6035948588513a341d0cf80d660577223381e6c88f644d7284287ff9213490940fee03fc047183d2c3f980fe811c60f4942d4545ab1ed9517c41de1ffe05f0241f11ed890760fee03fc04dcc3d2c3f980fe813730f49482e6419120cd19fc8cff035f04db50fe920ae21c320c61fcd20ae9056c7fa03fa136d87a3a3f7c0fdc4dce0b82864e453f91fd021c247fa240f218040f4cb9945d23a1ab927084a9a144e85c1432723ff926da8c37030e01f911e9ea8a8060f8229c901c8a3f04d711f923f1428996ba4b6d0036d011e911ec8e3e0390811b875de058550b481ad50d6c8f66433e033ec142c0695034c90dc835e235ed19ec0cfb068301a2a2bec33dd19f48cfe433e033ec19fe06ae035481af88fce399403d303d3c9b6c17050c9c86010aa906b55ade47bc8200a11f10b848c9e42c2a2c1908dc0b67023d237390dd086e94375236b80db40db706dd01b801bac06f1072381cc00e420def072f816f90c9a864c45af016b8122c865e449ba18f0115c85d542150178426341ad10d6a8cf6033e034180d131ece549428be1ad135db88628f1f8200223dd144c8a274204821f810fe0441074f03a7c0ea4040503aaa4db50cf206bc46bd233d80cf80d06034801a780d5c0458022ca1169152e0516051b0d9106ba4b6d014470d6140db4047a447b21c501c7c07211f37211b840b2477e0747aebbc732820f350b4825d80c6004ea1cfd0ffe4308b3ee8513a3ff915ce477043a003a7c87ee85f603aaa5f240cf239a98e67475d44fd01d781dec07c103e2476882fb43fe82643f8da1ff24db50d788d7b435f233d819f60cff068301a2819fd13ca1ffcc61e233f90c1c8e6ec74c42fb017d00be417c91ccd11cc40b828ffb03fe03b9c0f1c6a068e7017c90513ae6686d328521239e91cf88bfc47400b639191e16a41705172f18f28e72289e144e85c142e5118d9135f1c0e8e68289e144ec6b42392213f073351cc60cf50eb2144eb7221c988e6550db40708071b81cc88d2c327c22ff0dca9135f1a62144e8ffe638ea1ff10bec09f62046b699a36b8289d1ffc89f61ccd11c408e1287c642fb0d9ed85a885212381c3f98513a3ff98c788ffb42fb0d9ed0a431c0e144ec6db1b4ca14848e0645fe8c532a4a145f10f513e9a0dce46e7a1ba11b5c06d8036d01b780dc00dd606ef838581c5e0735038a0cd7d8c568401423e21709193c8b5702df216e016de091644578197911ac2ab049900d534161e0586020b21755097c10ba1ffc85f609b6a3b9e2f3c289d0b828ffe44fb026bc8d5a85f002fb017d00be407c607fd817311af48d7b433e033ec0d300696182b228991ffc8dce4374a36b81b6e06d60723837bc131cc32503d4a12d40f688c1f86250ffe478783c588d3cc6aa03c7217d8144e89f604d7b6998513a13f06ac4b99a056f0dc88726209af1ccaaa17c6da006da6e810a27634883c198bfc4653427e0e4c48c58e6561b9c86ea46d7036e81c8f1a121ffcc68c42fb01e392f931a26144ec683427e0a928517c43d44375236e81cbedafe144e878e44fb04e1db3dc21788cb6c67b62e190078513a27d88cea16d3421e118b036cc2d5c2da686d6436ca36b80db40e3f02df216e016de047c464f21bb00de007321d25a24590cbc88d621eea15782da686d646d7037381c5cd06e144ec649478783c581e0cc653433c813f1cd4c289d1ffc878e42fb016447b9a0eff62ff233b80cf1176a144e89f68c8d43f98c53464047ff319040f8cc3f98c4b4637144f0a27631c918cd8c6e0ffe47fdb0fee312c289d8c6c867973530ffe43fe30fea312c289d8c5c86790677019e22ea517f8735318a60db40ffe4308b72087ff318900fc0c5c70fcd05f685a90ffe630fa17d87126c3fd8c250ee78c250a2745ff01db80f1007c007fb917790cf204fc22fe117f81f8ec3ae49b6a1af11af686be467b033ec19fe0d060345033fa2f6c315c326c28b8260a8d9f4368a19f00cfc0698069710dc82ab02d5e2e1517a887a8c3fe49b6a1af11af686be467b033ec19fe0d060345033f88bd80fc74870be5785ab90fac3cd4217887fc936d435e235ed0d7c8cf6067d833fc1a0c068a067f457d87ff23fe90bec11c61e9d0c9e62eb117511ded1716193c8f6e8b8b0ffe62e89173e183c3ff98b9089fa03af01f040f880f8e42fb0471879f5171064f417d80b230b52860e865e5aa78732823e21709193c8ffe626b217c08b488ba605d3819680ea80caf2246217d80ffc97c90c0421cb10e5c8e5f46d701b681b7406d6038e81c840dd416d302df2d65823d4100508f8c597421f01108110e0738073b01d040e8807500753915fa257d163917fc0e9f03b701e200f8007d207fb915fa232410050b84c57a4294014b00a5a0e8703b083be80f6c0f6f07cf03e980fac457c03e4313ec9b6c4a9a273c15b8263815428a88454722bb2f0707dbc289d893e074603dc83e3c1d8e07de07dd01ee00efc09f622878eb6d1f7e86bc46bd235ed19ec067c067d834180d5c068a035484a980aa845490200b15350db406d90374037b80e2c0718023d22b9887e80416442b851cc4c741c840b7c8b67083407a1842f0f1903d0c3bf97d3a087b752d0ffe42fb05f248a5c8947039d03abc1dee0efb03c481e3026da86bc46bda1af919ec0cfb067f834180d140cfe08628eefa271114610e800ef607b701f040f88136d435e235e91af686be467b019f019f60cff068301a600d5c068a0354833fa278d143c0eaa3abc077381f180f1c0ffb03fe113edd6dce4c473523995436d01c840e6405be5d4021cb10e5a8e5f46d701b601b740715071781ba815cc43f422723ccc835e235ed0d7c8cf6067d833fc1a0c068a067f44e988628f3e847ba193982cc05542274a1da114fe39941d6f12a60870822d959f80451760308f6446b43b5823e23279168c0b4703fb216f90e408721436c01b681c5e0c5787eb047c464f30fdc89768b4603a601da80f08078507bd81f381f3c0fe607f381fd00fea05be471fa1c851b5c06da036b0387c897a43fe1f6f056e19a43d1d8200a11f189588442044381ce01cec074103a201d401d4e43fe0747229b80adc45a6892a89fa03af03bd80ef80f6e07b781f040f8407c403e29127c87fc1ee60adc05c0471fa1c851b5c06da036b0391c1c3e334874d5040142e13117888c8448c2242a14b00a5a421c0f9105c2464f21878187e0fbe5d3ca15ba1e9d11f48902878903c6447ba23f111ed88e03eea88e01f7a128e44750efd4477475783bdc1df708be88e28f8f42b70e95422b286da7b79446f88d93a557dc107b842b70e95619d4289d13ec446507639079110bc147387e7056e7c4505c2464f23018180e0fbb42b73dc082a51115917fc076e03c401f000fa40ff787fd040042e0b1125081804a4025281de81e1e0f16078323bb91ffc88a77ba7040042e0b10d90a540a5603da81f440fa80ffe479fa307c732886ad4357233d80cf80d8706cf9965842f3af1a21390b518860442e43c601f5a21141e241f4d108a8852442a221123abe1ff41d861ff43bdc0f6d10860c34077107c383fd8238c1ea285a88a276201213f08834b7220b698f9861f9c17050c9cc41345ff818000caa076d29e50a2762072dc882da633ba87e7440920f2223dd144cc1370c9d08f743272438519ee867c034c10599f42d0fe487f643fa21fe908ca0f241da10b223b9e650a3fee65061ff20f8c85910f790e9e03a936949d3d11568236180b823e2b74c6d32b6d01c98811e95edc245a0f71079208f88dce46e7a1ba11b5c06d8036d037581bbe072121ef849e02df42359ff6cffb448b411f1144e8c9e4657016b0747885b8048b21425ef347d3593e4f6f4717c2dfd0a8c2dda08f8872e472fa60190db40dba039081ba8be8417090dac86dc4fe2236b81b740e1e03930cc78154e8aa64537817b82eac37390dd28dae06db8391c0e20f7060802847c436b037599b4c18c9ac4c3ff9181f0c3e8374b6c921c3068a09533f018513a19e48612430759510a2742a510d3887228ffb433cc39986c3a363919ec0cff033d01a200d0d0c2e144e89f77de50d8746c7233d819fe068803432a8d8513b0e290ff886790513a27dc811cec32144ec38143e3219e60f3507918066efde6d92145183750dce74d70ffe426010d6c7dc0437b42b6437a9d7a431a82ab02899144e8ffe61aea3b9d1d6e89f705fd813507b928d87467b01a501a5e34d014312a17c6b0a288e1f38a1b681c6e0e3e039501cc81cdc431f1f5c8ebaa18d2269e193c2899144e8ffe4292019e478068ee702b4015b80fcc84d620d7b08343d4c321c23a204c0219b04c5c144ec33961a1a27d8780643286c0d2fd18681064e60d58ffe8513a27d87ab8c30c204710c9a0d7cf4183dd4f571144e8a467fd1056802b710c608634c328219603f180eca07e41e3f87a2a04710ca469a10c9e7cc2289e70f6289e8374c20d7c7d35af131f0dee039285c697c46d6be0b4ae93a144c8ffe460f8229c142c4372144e89f6830f0a2742930401d0e6486da036cbda7850b10588453c1818a28be5782d311cf8200af4d823e50be217b45144254cf9e2144e85246b370a2742920401d0e6087324733a36b80db40dba714512a6056b3fb887ff22b587d0a1451795f06d95bc7c021823e30b9085d48dce4374241f91b5c06da03980401c7c443a9158a108f6423d2816458a0be225bc7b73586eb2375d0ddc8dae036c036e81b9c0e1e037281c341cce08f6423d2401c7c443d0758a10a2747ff3092d19cc052402930401d0cf20cee033c01cc10e6287324733a36b80db006da06dd037380dea0de7036c81c940ddc0ad602e0a1939852e8c36061b8329c0ca8077003c601f580b88065007fda19191b2c86cc4366a33d819f6067e034401a100d8a06a6051323ff909ac12a618d28fee10fbc885e1f11823d9131c90517bc70400447bb0a1508c0046102310231809020eaf03b081db4100c0406047d023f82da6d4d612be04b05bfb0a2642e0a19391ffcc27045ff818000caa078907d301ff10c2a86c5467d81b3009ac401b07dd2cd205494253963f30a2647ff2135884d28ef703db05b4dd35d099e0f24cd207dfc217884a2425921191096926882a4a129c8f5710adc07e643d72f2fc3f043bf9d35c10050b84852c029681f290fb0c2120da187c89b8d8db2428a23c20210681e81aba428991ffcbfe4098b908b084188eaf077b81e2409ac42316119adc6c6d92145121068eef83bb2289d0a0a130e022609978513aea842f36f9ba845ebe8521c341ba1f1a83bf978023c971ddf04014513217091ffc852c029681d840f6c0fa6026b067cc7d0a421a03e430871842306ea0f94887b84250a2648708f7307d8cc1cb1f462d88c093aec060adcf0f26e3636c90a2881e8177bafb56144c8a2742e0a19391ffcc12360f7a2ffc0c00065503b681358185cc01b06c3a36391f748cf6067f815b80cf40688034303f19254c3e78442f027d8811b061e23a2417d20bf906920f3c1af127ec8cf60228971ba0f221ee110f7061a1ffcc1cb1b190fa34080085c147ff222d908a208a61d809073919ec0d87030c260790c1806d242e6233fc6dac0d1783770400433d01a220ddc1001144c8ffe433a01474260aa84b06cf21b4919ec0cff06830345c116c845104530f930206c28996d9241af428e84c151b3c86d2467b033fc1a0c0d177323064e47ff2fa6d254c8688468bad65419ec0cff06c381b48bf8c2178098041860be49066082c8c19b0a39a15ba01acf004a39c1099de9cefdde19c2899144e8ffe42ab106390cea051d1f6a902017c7adc967b928d87467b01a20254c3ed51f1f0dc95b4cc289d0f7089f603c8a26b9a69c3ff9183e13461d8e887b82c7054a02003057d10bc043004331058c081a867a467ba33e919fc8cf6033e033ec19fe0d87034c01b400d7c08f743272eed509fc09ff7db136436d3308f74513a120413ed00ca080088f74513a17051ffcbdcd209da118008c20462046301204100c0406047d023f813ec34de0cf982a790a9c854002e621af11af68cf6067d81a880d640d870368014d9260a0619430c277859b7423dd144c864e6098a13f813fe4133428ebe7d83cf2485df6c504ac7d823623207204a9833e7037a144c851d0982a36790da08cf6067d833ea07f44744817a885e20680289981f889e7051b028dc81f64113206985b4d7d363a72043d87d982e0a3ff90a943dcd1f60903f919ec06bc06cf1034c6c4640dc206f21a9532d88cfb03628186581cc9a600cc385cc86830351e06f503d92da6887b1d3903b1d71261d96144ec0d3206d827d881b840e80b69a1b652eaa06da19af821ec0fb4bd9723b9371b1ffa81f9974e45b4e0d10868a467b033ec1a8e0d7b7d8d0a9e5f82054e9f1c16d38513214742f9216d3436cae9c80db43e6a7cdd16d3443d8e9c9f3bc17050c9c8ffe45ff818000caa076d200d830b91f748d8746c72e95419ec0cff07e3219e80d1006867caf0a2744fb10084144ec093475d83dfc816285561f3bad82470f6d81a144c8ffe43dd2cd0878ae86da037401cb811ec847a604e9028c81448675813d409a813d409f03dc2d825e87d025c80b01f1a16ae356f4bab05c08513213d0205e1eaa1eee94ef02350c1d43de500c081188fba5b048d819144e89ae0f334032051323ff980a6406e42ab0db240980407e433a9020166ad00fa144eb5866d33406f1b4cb01d17c444076487e84a987daaf9aa1e8cbd770f530fbf5d2c0f9790f4292a67dab3356807f406b03ecad82601ac28991ffcb3421e2ba1b680dd0072e047b2f3ec80b0405f433a8fbf9e7d901601f7e87a14a660f3a008da1f6a20ee064d43262eba918ad0106144c85c2451b028dc0980403d59ab100fc0fb2b3421e2ba41dc0db43aea437401cb80b9a064c431e0d641d35c155828e6dc966d3294735e15100d57d368a2744d70fb5478fcf25c3d14fa6d6d9251460800c00811ef0400447ba1528803640082002051a86e364025436d0f15c3d141ba011ec847a446b9881823e21b592904925146d701265523417050c9c8ffe45ff818000eda0c2e46c3a1b151b1c956a467b033ec19fe0866034401a940d0c1af4153d0460023081188118cfb7e6e3611c603d12cd0878ae86da037401cb874d68dd64377236b81b740e3f0733979d851323ff90cea6386144e84f91f11023d97b3a11ea112effae08d440ca144e8b5e050784948513a26b828e6bc2a0f2b0a2642e0a19391ffc8c36061b81870194e065403b801e300fac05c40328013587f3889e7051b028dc15ac3fab1fdc019181ff685c2464f2fef12da686d6436ca1b711b5c06da06dd01cb00e640726083b819357c8819327d88fee66da035856db73ef40fbd0ffe46cb2365d0d988cf6033e033ec0cf4068806c301a100d8a399121bd0a27442f0fe981ff6be61747b0ffe5fc8a438510cc067a4ab5033d80c3286c21fa906089fa7a21782f923f90433d233d81b2c064807fdafb9c7f103f890fbd10e103ef2fbdc513c28991ffc8c1f028684d29f790a27847ba289d21c284300433019e919ee8cfa4ab8827d819ec067c067d819201a0c0d47035901ae40d5c068a035483fed254c3f5203f2215507d8a045a42220fd91091c048d02bb03cd91fac89ae6a21047c47ff8438d16ac04951faa015310ae80a7f07eb23f7d72620b5715250245911acb412152c39941e9f0a2742ab0f985b92c1001144c8ffe4be48fbc47df4bf2d428e814580a3012a6424f012744c48068843452192019ec0cfb07fda34181a8e0d87067d02a790a9c8619452f0fc440fc8853102ac0438d085011661ffcbf1b433d233e919ec0cfb06830351c0d840d870345022dd116c854e5f8e02b1c0c1030ba726423de0800beeb07fdafc0519f606a5054f229787e223e130fc904005f26a29981fac8c57023682d5c72623722057fa5b4c1c5e948374d70400445baf97c45b410010d08068a045b21144081aacfc7c990a2743ef221ec7de88c871f30b6068513a3fed7cc2ec321ffc856802b6015b40fc8be590fbd0a2647ff219d4635819221ffc856802b68e66c3ef43bdc0f70ba660f75056e79a708060203023e811fcd4d60cf806987db10c7a59b1079e49a70229c2694100111ee8a2647ff2307c21fa11c3045381169111c044604832ef4d0a1a04262f7f3dde0b8308a71e9f0f4f48f72229c8e743ff90cf48cfe467b033fc1a8e0d87035f271c823e2289d7d5c3dc3450f81440122cb54445bb2d70818fef722144e85c2464f23ff90c220a3e050701418749c865e45bb84ee518f60672472f218410bdaa1161dfc856e0f01064e47ff2db247d1e8cf606830361c73228619468bad654181e47ee0d100d9e7c913cbe254d05c15b6d0db4c0a9c88b742a0046f0683419e919f48cfe4ced233d819f60cff06c399f583cf24d38114e08b649af84d29c31840083dc2e5fc3dd41c940e5ccd8219ec0d0621273e6e436d01b65f3041c200e4211595f338b7f8513a26b87c78f8fa08f88a27464f2e675231886712d0b09ae1e6d3a59747108376e1f0ffe42b60f4e474b0134c7caf33421f11baf2895339918200a1b641bdc0e1f03928d8d8082cbe231ee284c69edb840d847ba3ff9120c8ad62105064e47ff2e6456c4a4d3218ac06296b990ffe456b0229c238622da144e89ae1e3f1102087e8470c73221e560db89421278b3aa1144f146a1ddf04f9144f0aa745532f8b9084405e274bb04015f1501315085a105a0b84be230553a2a99098a8a7605ef85d592f685c299afa1b680db2d51a0dac86d9436e236b80db40dba039601cc80e4c10770326acc643264f6dc983413507a7c28990a2a04f4027b01341253025de080285c24259012c5e23412f82eac1709193c864c4326a19946632065e5d02a17090b9a05e104bf84c486db8e6682e121b591b5e86dc46d701b601b7406f506ff838180e4c3dea02eaa25ec6e76263a7bca170a661c263e0edc0771200f08d6092904b20b8e898f8200a11e94a72085712ff18080ffd054e5b69999782d0075582d00ee78773a1671ee7419390c948649598ea31198bcc307c09a292f5434c247e4982cf6d076741559edcc3ff90ad419f37b6f3dc21ffd0a2745fd827dc326410b45534391c2eacf6fc513c15a5b054cc79d31cf6f8bc3427dd4304389921b217021c3ef432668410776b8b0ffe456bb97b87ff215a80a82153a1ffcbdb002b53ce89b95899787ff215a8c5643ff90aac0ad71b4a389387ff215b40ad81f66144e84f91b032401d0e608e6746d7036e81b9c06ee74d708d702350bde91b5c070a070f2f989eca2f4dd10f6b2a27b223d905e6007699e600e968513af60529983ce85654216401e0e07cd07ef01fb00fe00f7a02510f571135c3cba7afebcc00f9b3d7d5e600f078513af5d10a4a3d755ebba16407a3cf3a17ab4f3265950f50e144e84a27ad7047c464f21bb00e42109242d102d185bd4f5a579803dea7acebcc00fe13d5f43b501fb10b203a374a778f4e479823ede7a803d441ea7a289d13ecf2ce0b82864e47ff236590d988cf6067d81af01b3c06c51b59061887ff2b2a079d086cc467d81b140c32bd3903b281f8129c21f6679a6f4e20f428eb70a778f4783b703f790b203a374a7783eed7982b73a1ffd2ca80c563ce895250f49d08e808e6020b259b0122c8dd646eba36b80db00dce037281c345f2823da193c847a494ca37390dd08b6f06d701b680cbc8dd66a7b047c464f216880b480fcf42e0229b81c7e872046d701b601c8e0e260a4e97869e86a27e9e834f25de64c2d5c0b808e3f46d70391dd354bf00200c289d7a003cf91e72a1f001feef3ee144c8ffe44d3813501e9cf396144ebcf3429281498148c09ae1e0e01e69e154289d79ca8e9f03b701e200fa404a21e74a321c792e3d3a78023fea0c948c46031225e5823e2289d193cbcd742d102d1879b63c1c45bda1491e2e4289d149c0a471e2e0b7a8513af34d148e3c3521250a2742e12f0a9788a852405fb02fe99a1c289d094409f608f50f3e79830dce4374a36b81b6e06d6072381c41d3341ea1e5ac16418ae462b0a64c1a210d148d17467b033ec19fe0d8706bd81b48c0fc3d3879641e8a7806d81a144e89f603d23c2a851323ff90cea04f61e5484a99db241a210d148d17467b033ec19fe069206c3833e81af606d207ff24c140c30861942e0a50b128727d8679188bfe03a803b780f1207c107d303f981fec0fc642b73c5b9e3f81f600fec075603ba03c781ff40f8e03ff01f990adc3a7219a43c33851323ff90cea3c221e1304a9878c8bc29020023ff9114e0c1f022d220bc77a6884e02130ef9009a284c8434a21a5919ec0cfb06c3835ec2f18186211ee88b6484281140120cbb01084105e3092e4e8e4390ce9c878ae86da070fbba183993c368200a17091c3c87104388a36b81b6e0dba036b0391c0dd206f8020b211e910ae25ed131d359a082d3a8f5d390401d0e60873246d701b681c3c072574c70551470f2387d1b5c06da03980401dd25c375975361bb2144e87f603ab01dd01e3c0ffa07c701ff878181f9a74e4f02228a28cfe4a27110286832470d19ec06bc2f19068a5e0110fd864f21df00f0a078d458d047c464f21688168c078507f381fd40fc285be42b7038fd0e428dae036d01b581c8ef0120944056e1d39027d878063a4b59a101b681c3ee99a753e289e23c85e32144e86791dd90efdd0e840ebf07b781f080f8a04a2765f0a2742e12efb5174c0ba703aa03b980fca856e02513b6f8513aef710adc076603c001d200f940fc702513b33834c21a690cf80cff035401ac00aa87d4e21fa4a9a144e85c2464f2ef41180c060403a883b7c0944ed1e0800840d49e904358200a289d0b84bbc24296014b40e8a0ec603e521288749686da070f821ec2a8c289d09443ba01d980100508f88a2742e12327976648748420801215dc946078ced4229808a2438e08f88a27464f21688168c074c076b01e141f3c0fe703fa81f850adc04fc05bd238fd76381c860e4ae99a0802847c4513a1050082a08c702320243c1dbe0ee603b3215b809f8144c08f104fc0a1b8513010f60bfb1d4ba11e911ec8aa6436d038f80e42073208aca2dfd0b5c12f142c4819790e588e5e57958337c1b5c0db7037201c080e180def023b2152517be04c644df04f085fd8550827e060210e58872e46d701b680dac072119a40170116bc601a080085c147ff2ecd4763e08b7445b2ed04114c04511d8084e68769e860c0c0f21731280c06c54206a33ec1a4c4a2208008ffe430c267680d8a840d467d820d8badc13f010f6079a4513a26b82fb2dcb61b3c8d9f4368233d80cf80cfb068f01a480d200cfa06bd84e69cc4434196c0ad80e09f8ec3a144e84fc67073b2c144f0a275d9421df00f00856e027e021eca11c289d09f80a275d8823dd90adc07925d8f026b9b994ec6045b438390e108dae036d01b586690ea5e11ee908502280ec04273413a7092e242084834e66d0adc087b1d7a0d74950be35851b680a2380db4047a447b238dc1c7c072140ab0400447ba35ed0d7c8cfb067f81a2819fc09064841040d8513a3ffc135c1e62144e89ae0f2b3a73751f04005d3e05c1823e23279195c05ae1acb05be8200a17090dd006f406f701c940e5c1e6e423d217550c9a85e102632215c13bc25fe144e8ffe47ff8eb29128e0ef603c321e201e2e0eff43c7217d80efc856e059f821ec13eceab6144e8fff1d560eaf02f18136d078f03fe81f1c07fa43ff01f991f7e89f6755f0a2747ff23ffc1df60f6e07cfa1f480faa07c947d7a17d813ec0f8f42b7021ec753eea3e1ffe3aa95d520f9f87ff85e3026da07fa459f8fbf87ff23ebd0bece6ba135c1dda0a4805260803a1cc10e648dae036d03879d18426b83c94387d9a2c2d5c14dc05c04553a4be8390c2dbc0b70d7720adcea16144e8fff077b01e190f100f17077fa15b80cf233421d25ae9c80db40e1f74c70c9e4326a19310c504bb60a540a5674b90a7715f50b5705370afa8513a327919de06760cbd3a59436ca49450db406ec03990ce148acce9a0513ce99c513c29b8293a794213de94e609f2d5d20b84ba5912f6810050b848aa74553229bc0a7033670bab39a85cd112a69d2207c99cd68401834425cdd19ec5cb66690856e036ca1b69d25c23dd091c048d0aeb047c43763695831f13ac837601c840e6435e322b33994445385c70356ce909d1ac1ab5cca4289d135c3c9a1ffc8faf42fb0d819b3dc32790e4207322b3706da070fba3087ff255f830cc1161d17c28990c9c851e493411ba9b1b171a87ff218447350885e1cef8e8101f5eba1c14470a17c6b0a2862436d01c501c6e072102b80dbe90be0d72a0a943a184982ae6846cfc3ff91e7e88a7060f8e6510d5a86ae4358233d80cf80cff03608361c0d2a069a030c2132009a284c10bf1063c0bab0a2647ff219d4098039a5467b034181b0e39f81cd1023dd73ec241a111c39a308b50f3f4513219391ffc8c1f1cca21434185e86ae46af2357d0d608c0f033e033ec0cfc0cff06cf81a440daa069a032b249112c743ff9163c39d407c7a16800b30059c07d7a1f311f2c85f62f8f08f742a502cf8165c178e47d7a1f31737a39b946cf2367d0da48cf6033e033fc1aac06ae068b8e6f8120c88a602da85658447369782d303118736292cf0ae9064e432b218c80b68291a45832357919f61ada1ffc8c0f02d30559859f8f8f821c021dc20b413350c0a30be6e445b4e73488d06467b01ab5ccfc22d9114e3cfe0d12867c03570e65079fce4e847bcd6908c64128827b4cd5a1c7e872146d701b681bac06e86e6b0ffe44538307c2b34100111ee88b6445ba1118111c510a11ee9085088788b784c3210010b8288b757df8b35c6acc883605c304ae87ff81de80f6a38930f7d04004513217051ffcb96a4294814a80f6a0a9e46a3a33d81b3c13051925019391ffcb8bd2501040042e0a3ffc71788947025201294094c0e76075701d600ef40ef6077d01e100f0c8788078b8201c171e16c705132289d1ffcb904026b05f2472508679727d040142e121b641bdc07250bf8241dc0988897a04bd810590baa841c020e831588a84289d1ffc86110251384286cf21b4919ec0cff06830345c116e88b64447131886eb21bb10ddc8dae036d036e80e5807250733b6bf85132289d1ffc878e433a8128872389007439921b680db237e00eeb047c45132289d2e149641427a01dd50ef085050b69a1b590db28dae036d037dc1c1c06ec037d0293d143e0eee426502459122e5a56144e894604fb028991ffcb8e446730339c0cea0a2e051b84c150f1c8d9e46cfa33d80cf80d47034f01b28153c854e452f81e05166e37220ba0029fc1e0c86390ec90273c3bc4e3800f1c843c0b83964185132289d1ffc86791c6485c141ddc91f207ff2d579181e1239452f81e05166e372214312d61450be2842036d038dc0e42dcaa0c9c8ffe4ba02dc880f028a5f054f2351d19ec0d9e0b83848e53bbc65b2144c8ffe47ff8e24c1dae07be1c57214c0153c8d47467b03678260a26196f2538a8451323ff919ce0674028e38a0851323ff91ffe36cf530cb6bd830296fe86e701bb9b9ac10010b82864e432b2db241b3c86d0467b033ec1a8e0d7b054f2dc782a7423dd144c8a27432723ff90980378e44fd027ec09fc09fe03a083aec1d7c0ef703db03dec0f800f87023f0194808b004d61c3d226b83c8c289d1ffcb8604607014c0094409f61c372217821c2b8500966867a8200228996f248a9e428e8351d0d4a8cf6067d819e80d0808b7445b211189c1c289d0b828ffe4251027d87094885e0870a19e919fc8cf6067f8361c0d7c05cc4c51228991ffc8ce6033a81f190b40dc96144c8ffe43088dfa070688ce6033a81f190b4035d2436d01bb00e100714071b81c846df486dc46dd01c9820ee0570278b05c147ff2dfe8701c85a01ae921b680dd80708071b81c840e6436fa436b21b716e440dae06dd03ddd0e580726052f841dc153c864c4326a351d0d4a8630198c833d819f607aa434e81af00d8a09cf4a0385cc82e0a1f196f3e0a9e42a72297c0a6217990324a1929179c05cc435e233d81a1c0d1e069b8363c08d004ad24450a27433c8401d0f8c873043992399d6f3e0dae036d036e8153c8dce036c81bb814be16d31b9a8f778513228dc0f22b7df4803a1cc90db406d90b69961e82e0a17096f8685a01ae921b680dd80708071b81c846df486d6436e2dc881b5c0dba07bba1cb00e4c0a5f083b82a790c9a8d47467b01af00b988bc62759047c45132289d193c87c6427a01ea90a0a095e1bd325b4d0dac86d946d701b681bee0dff070701bb00df407320527a287c0a2004ca048b219790998846a25f7367b42ce016601eee87bc4a740d7883cf417051ffc8d474352a1a9919ec0cfb033f01af00d8a06cd02e62482430c414c091e4d9ed205e9310200f0400447badc6d117e0460023081188118c0738075781d780ec2076a03b701dc4100c0406047d023f8144c8a2747ff2128813ec0458026b0dd6910bc16d3436b21b651b5c06da071381cc8200e3761433a84c151dce8d9e5b79833d81d9c8d476e010ffe43088daf4153c8a5f076721671b8fc28990b828ffe5a9aa16700b400598076723b9d0ed08a5f033a8dcf80a9885421ba4017313a0e816a1ffc8c0e1451128986e7a1b600e000eb650e50a27871bb72a84af098f85132daf50a34dbee0bd413c2181cc56e09a83cfa1ffc8611168b860a82ce36088803aca00398411f1144e8c9e428001404527c25780a0a955a0db437ea0802847c423d223d93fccd75e6ba4a88e1ac2b6ff836ca4c41b79c1c500ae0cd7e0a6205cc4543840d8200228991ffc84d61b64843846e1c36bd1b76a2a790a9c85310214040d851321474260a8d9e4369233d819fe0d0606a38345c116e854e44470111889ac297c54f4a17c0db40e370390b6fa9b5785c18200a11f12da636d016e9811e93fcccda60dac86dc46d7036e80e5807266d7f0ffe5b6e24a990d10868a467b033ec1a8e0d8706bda71c851323ff90cea35fa1af79f11839601c99b3e4d88c45b4a239aba41001153c854e441b92fd87ff2a12d0c0c682a08008a9e4cc4054e82d02842820021705153c854e4298014c5b4e43ff934148c0f032723ff919f4a8ad4ced233ec182e6cae166e10776bb305c1432723ff91a8e86a54cb6233d819f606bc06cf01b140c328c0e060798ef86a3a1a950d4c8cf6067d819f80d780d9e036281b340c92b69d42e0a19391ffc85e4031886ce830acd4c02e641505b4c42b390b6c195a5ba6cc2e0a804156169c156a3fcc105a4bd2245a080088f7451323ff91ffe0408020481028087c087e043f812081cde073a03a003a1c1d2e074d474f83a9808040405047d8d6b9b3d441ddaedcb74d97742899098036141b188d9c10a3a130546cf233d81a0c116a6c8a3663458f0d9ac167e1d1a0a94173a02d006ebd200e8732436d0587839e4d9010a94173a05132289d6c8e9007433c81cc10e648e67552501d551b5c06da06dd01d290b220dce0377023d94a72356f073f21d2509e815880abf155f96e98d90d984c289d135c1cf2511c3585142135749b17210d50d008681467b033ec0d780d9e0362843a073dc170967468bfa02f10aa79b160ffe87ff221786c30d8b61ffc9119468321a1919ec0cff035e036781b1c607e181e356c0cad0ffe468321a110d0c934c467b033ec19fe06bc035283638d2644c151b3c8cf60683111987ff2127008b48d064343233d819fe06bc06cf03638c104ca247ff4d81c513cd5bc47b413f19aacb74d859433d81b3c4c161a0c86844343233d819f60cff035e034981b1c51020b828ffe5af981865247286c545db128482e0a17600bb21498153d05c15af5a17940bcc45c20b828ffe430c265b00d8a854e467d817a08d8cce145bfc17051ffc90c902e6218610a84465e6b48245a0c98b5d60c9b064c5ae8064d846b336982e12327918f4063e662b06d90b69a86282e1232790c54062802eaa18f032f44f142da62862436d0b3b88c644f142e8028632087072c472f236b81b6e0e476b6704d40f43067c19ef0a27464f2a17c149e8509032f21cc16b061cca1bde10771ad6a5fc16626263a09a839ee144e8c9e4396236b80e080730032f21425a4ac50b47ff45aac64f41350777c1cb11cbe8dae06dd01b581bac06ea41792a4a200f06dc497085d58314864d86db8def824c8b7687ff21a216ab08cf6060716c6864f21bb10ddc86da06dd045591cceb3621ffc860e51250a2744d7079c86eb21bb11b5c06da6ae70eba07ab847183d6c401d0e6087324733a36b80db40dba06e701b640ddc357011ed06f5039601c9541cc939823e411f1300408d6122d0ffe434324f8d19fe0c1706c70618820027d8528a215160979335f436d01ba00e5ccd8a080085c1425201294b92ca1086a7011ea0b828ffe434421a2919ec0cfb06c3835ecc11440c8527c1b680db25b4e08f885ac02df216e0122c88d6168da94383740387d9b3411f1193c86ec039081cc8122c92d20b7d047c494ca45650b700b5f122d047c4239046bceeec28991ffcb0b36a5110074b81873282e0a19391ffc8649432522ebc2eb486690c2b0a275a8ea33980cf210074773a1cc9549406da03b427c618ae4d3786a3434ef1dcf34e25a8a8d3a8260a34d03e790a275a87a297c1d9cb3ba14213056823e228990b828ffe5a6807cf15ba62842033a04c1508f48d9e46cfa1b4119ec067c067d81a880d6406b9035a835ec3ae085cc431081500211c09164239023981d749d970ed10a264513a3ff90cea33ba3e7905c146cf21b4119ec0cfb06a3835ec332e1532144e8ec745fd8cee9a67c1705170c05d6026004c5c67c6b4191a1d0d3081d8eb4d016e98cc2d17f6d33e6774289e5ba62842023d210055ef493ab06d70a2ad0dea0857131d0ffe460f8229c4d3428990b828c9e47ff23ffc0a94349445178d27114bc053202ec017680a600ece430ca1d951b0e86c445ab833d80cf80d9e035d0369c0b520cc60839a11b40cd008f646e72373d1b5c06d80398038bc305a197a144c8a275a4103b9d09e80eba59dd1c9882890a4f82e0ad11c69040ee74d99a652c2e5618ac0325219251d6e8baf088aa361d19ec0d1f06978229c8fc43ff968e285560607018650d8a8458067d81a940a988ffe4308829fc0ae08768438a2adf8c9c41d9568c20ece5a3421b110cf80d66091021898577417050c9c8ffe4838018610c32860e66db05c245ab8d1450db406d9037401c940e5c11564c010c9f00baa90770314019310c78964e0e4205be45b38d13023dc3ade1b0e8cf606a781ab40aa8cfa614bc05320298048a81d9c87654773a2d5c18ae046d047b22bfd2208373e08f8885e19bba1b1519f606a5043d85b4d1d8e86d6436ca2a790a9c8dae036d029780a64053006e7038b81c7e06ec076721d9516ae05be453f81da10b700916446b02bed161e11e2144c8ffe4673819d4145c0a37028e84c151dce8d9e46cfa1b4519ec067c033f01a000d040d0606a381ac80d3c06ae06bb81aa867fa885e043d84178763c7b450a9433e802a62116067e486da08ab2188415dc0c571d9d0ffe430881c5067da85560ae10fff02aa029fc16dc10681d6f05320767276a5670406303b550a2642e123ff9672a33b3436d01ba01bdc072503970ce8c0baa8ec759e4a19d4145c0a370982a3b9d1b3e90770326219f00c600c7e034f1daa99de2cf1566fa1f181dcf0ffe59dba1ac91acc8cf6033e01af01b3c06c4303f0a2759dca26b83ad4a0e438ba3b9e3e300ee759b10cca876743ff90dd8072103990cd7c22b28b7f476721694670a07654607014d00aea86b2498a8d668200a17090db20dee070f81c940baa949545fb02a99151c0bdf020b21088263421786724087b1d8f16d3436ca49450db406ec03990cd7c22b28ece59c2814c80ecab3342479047c599b8c9e843db35582e1211b43b5288f6463f28b08299014c01d9c876545ab8315c8a3c3ff90c3086194838030380eca856e0763a69500c1c41ce175e065645772a2206cf4245908e2105a151c105a669008f6423d223597d6c23d911ac605e663c193608f88c9e437601c840e64115945bfa16b00b5accd66690047c4a26050dc668a88f6423d21b680dd8072108aca2dfd09220499122d04014437821d820b41c940e5ccc9a0baa847c464f2391d0e4a8dae036d038fc0dd8073208aca2dfd16bc05ae08ad091685132289d1ffc86750982a3b9d1b3c84fc067b01ac80aea8aee42d2818848b641709663c1f924326a2a99154e85ee02f005d589d705c282e0a19250c948c6725a705c2464f231f818f605d54627865e8200a170912f6097a10c585d582e1212c40964b7f6616413170200a11f165dc0ee703e303fec0f1c0faf197facb418ac428991ffcb2fa165409a11126c11f165ecb2b44ad7047c8513acbcc656811f2300486da03840293d293c1e72144c8ffe433a8c68165a032e543bd01ee165a21ef208008a2642e0acb51094804a5025301ce41d5c0f0f078b0201c0efc8f0642c885c290a345906656cc9ee1f1e85910f99059164f70401423e23279517c2a4a0fa68c9f11b9c86e846d701b681bac06f1038c81cd80e28072108c62245911cc05b80ad3816f9126e85ac194c065e823e2cacc6502245a08028a27464f260090db406f2038a01c840e640e6e08c62ca185d388a3e1945aa2f83e9a08e602dc0c9f1126e85be46e7216b01b5c065e438c8ca4830ee8456022e0105908d8ca3a0b8486400339217b02c7417090baa8a7a320f0a274282b27e830ca1861181e97ce16aec7aa0fbc85911fbf0fba42c887ee86eb236b81b9cc15a1e5c85910f291064080331b618f3b2658200217050c9c8ffe4294814a80f6a07d107c7a153132d88d474352a1a9919ec0cfb033f036780d8a06cd2d03040042e0a19391ffcb1f75924a14a40a5407b503e8815311a8e86a54353233d819f6067e06cf01b140d9a064a4324ac93032d8967e0c330a2647ff2135079fc28991ffcb219473f83dfc648484d40f3d0a2743c8ac8b50aac0b5718fe8100508f8891646eb21bb11b5c06da06e701b6411ec847a42360105908e82cc00f790401423e21ee96434091646eb21bb11b5c06da06e701b6411ec847a4236010592082047403d52b77c3de4b7f174e411f1144e8c9e4236823d91b9c86e846d701b681bac0730048b2c7a916ae05ac174e219790a0a066803cc828991ffcb201426a0f1f82e0a83fd36668b863e79180252e6a1b680a1097a60f6294c90fdd047c4513a11b411ec8dce4374236b80db40dd6048b2c7a916ae31d55d390a2752f4a28392e6c11f1144c8a27428d028bc09e831c018ea03e3c1d8e25ec43d6a1b680dd80708048b2287c149e85050f29047c4513ac7211eae902f436d01bb00e100916450f8293d0a0a3c9a080088f7507fa1180118c076d047d0c2dcf9e411f1144e87aa4817a1b680dd80708048b2287c5bf6293e0b82864e45cb030d8186e065403a901dc00fbc8646436621b3519f6067e034201b140d4c0a2647ff213582ae29f420c3105c143272c33863108b9605cb830d8186e065403a901f791faca9000323236590d9a8cf6033f019e80d4c0a2647ff213584b1e55c6080085c1589e0c5f1094804a5025301ce40ef40f0f04038a408b85428991ffc84d662f10632245f040042e0a19391ffcb14c18ad0b2a062bc8529029501f441f1e8f9643e6215312afc0d4743532186519ec067e06cf01b340c948649465f970b9662aa1f83e207c66181e97960802847c58a6a36b81b9c08f6423d2239808e80916437621b680db240a6628011f208f88e7f03da83dfc0f70a8fd07bbac4f560ea047a46e7236b81bac06f1187509168a77acc5823e22899144e851a027a0bbe462448e7f03da8a3f40f54902f436d01bb00de40708071b8245961d40a1f1662a293d141c25e9572da1559660410010b82b11a4294814a81f1e8f9642c914f38200a11f1144e8c9e47ff2c3590db406ec037901c201c6e073208c622459092a30ea165408931375e0472050f81d1808f48a4f46e72373d141c0dae036c019794bd286d60381036ec0b722e5b449ba2af80aba089e187684890082c8847173687a18200a4bb111ae4022080285c24473016e008f4a56e46e7236b80e180715038c8395c0ae40b1742f70c36510ac1522144e893748832eb48200a1b640dd008f6423d297b15950847420530400447ba2899102c08170230023180900048103b681dc0100c0406047d023f81d8e8ece42c90c2d90a340a2f027a0751139303aea144c8ffe4e2ea135075bc100111ee8a2647ff2152860448816040b8118408c4048103b681dc01dce8675181684c5c60de0a2647ff2116009ac18ac184b2bf290adc308f18498eba83b42b1403e20192608f8a8be1525011d5845411f160e2a8be15250c1d408f48dce46e7a1ba10dd28dae036c01b681b6e06e006eb01bf80e2a0719072b81c001c6c0708039081c405da8245a0802847c4473011d0b3bc1da158a05326144c8ffe45738bf945fd8856e026b01d95599a3063436d01ba182b411f10dc206ec0384038dc0e420732048b2ba71140c3043075d2c15475bc11b447b428990b828ffe47ff8307c114e0a16030c2361d19ec0d2f034e87e3d09d08bcf031a83198164c6cce193c8472023d237391b9e86e946d701b601b6e06fe038a81c641c8e0e570380038bc0e202ed40573011b45c162ed70cbd047c45132289d3e3084f4036d03ae90dd80708048b2287ce4d411f1144c8a2747ff2beed1ff68675098b8bf915fca04d617f6215b85fa284f407b3211b42050102f447b21b681b9c8dcf4374a36fc0dc206ec0384038dc0e42073206d701b601b6e0916436b01bf80e040715038c8391c1cae0dbb0380038bc0e200472174e2287c5da80ae61733225e825f8261e231886da036c81ba01c3e08f657d6847a856f996397f0028991ffc84d65fa3047c45132289d09e80f664817a1b680dd80708071b84631122c856e050f8b974527c3ff9523c86cc467d81b140c308c1f1e9f040148c625d540db406e6037401c381c3e08f6423d2be50f5ac10013ec2945104b793dd97c5046310db406d9037301ba01c2e070e070f823d908f4afad5f450ffe42b607e68200a11f108d81802020b2245908580dd642a8a36b815ec5e120802847c57ccabe50082c8471048b24691137e5c6a5f28040142e1210590858b1b20802840e0210852540aa285494473011d440b2975628e50401423e215a00adc0adf1793023d908f4af794473011d0122c86ec436d01b6442c8105a4b0e11f2144c8ffe48e88ba5c5df22f494a4f01e440f38867503ccaf6b823e212643b12600a08f8af53048b237591bae86ec46d701b600db4071a071f81c7808da079656268b96c0b7c8b764334040bc5d460ffe4d99a5478c51411b4144e95b9450701b590db28dae036d01c685cb697a60802847c4513abcec149e8e0e4384236b80db406d606eb0245908e22139082d047c424c024591bac8dd74376236b80db006da038d038fc0e0a071e1795816f908dabcaa405e327a193c8b664657040bc289411f1193c8dce46e7a1ba10dd28dae036c01b681b6e06d60370037580de206f9037f01c540e320e47072b81cc01b760dbe037e01c001c5e0e36039401c200e420def038802459092a2ed40573047445dee25b252e6a199809942de3177c81cf1759c28995dd03ffa144c8a2747ff22818147c2eec172d897a50a10073c1773aeb3851323ff95d2e2ee4439c81de80f1c8675599d08f7451323ff95d668482074f01d551d1e8675023681cf15c16173f52f4a19a00b4ab90a193c88e602dc016f95d7c85ac032f27d590b8488ae508b215180c800641058ba175509b4057902bd015e00aa485de09c90a27464f215c84adcae5b05b322c5d149e8cae02a28287c64342b9823a22e9f0513a327909942e971750096c9149ea5cd450f819985bc607991736228990f3884f40f212e5d144f2e97174e2b7f174d496c90b589736144e8a06051f2e93851323ff91f5e8675569f08f742e0a19391ffcae8245ff818001f8c87a64617243f4114e0d8e448324a9819fe088e29e90a265736228dc5cfa25bd0fcd0c9e47ff211b45c16065e52f4ab9990cd005b902d28211c08e22e42049ba1e89113c0c1f29fd0a2756fd22818147c2dfc173117b68200a289d082c846c5ca50a264513a3ff90cea2e5a172d828392f4c7f6864f4327908da2e0b032f297a50cd005b902d2ae4d829d02bf90a0a04e00227084687ff2b8cd5c8407a257002307c114e04720a7f224dd108e22ba0b848ffe57082303c0c328d874362233d80cf80da70663218842eb48afe45e3291f847ba28990c9cae085713019591b3c86d2467b033fc1a7e0d17085e051e847ba28991ffc8c0f030ca361d0d8886c6467b019f00cfc068806ab8369c0d4209064663214790c42048c057f229782ae419391ffc865646cf27478c44c32790cca0cce0afd0a2647ff21e89183e10fd030c24a9824bc1b1a144c87ae450b07a2944205d58513a14143c8c11f1144c8a27464f23ff94b648a4f52e6a32f8143e09360ad38199009b42de447bba1f190f7887ba43d5219d40b20b77e5bbc271e0802a74f4266220f822645e64a64c28990b848ffe51c601e71589a067512f2a17580baa905120950400447ba11f1144c864e47ff2241c122e2cd04673819d00cea0a2e028e01474262e2ced568803b9c0f8c0ffb03fe01e380eaa0faf032b236791b3e86d04368a1b4919ec067c067d819f819fe0d0606b701a6019f40d2e068b824195ac80fbf56ce81fc55b3e8496046f822d932c8116a114c05b55a1b0401423e2289d1ffe0580145f0a928574a0594168d8293d5afe08f6423d211a4092208d610c5211d0544c04164b3621b590adc0dae0385038781c7e290b42c485be8200210051b9c8dcf52f1a36b80db0056e12cea1b580df20ddf037e01ca0114c045a445b21110088c04c80206a211c084c041644cf811a44e86125208028a2742a506b8d5aa825d412ed84f40149ea5e3047b211e908d208d6020b211d16544289d1ffe2d1442c00a2f854942ba50593a2b9c5a360a4f4235023d91b9c8dcf437421ba51b5c06d8036d036dc0dac06fe03890377c0e000e160713038bc1cac073506e301c501bde05c256932b4b91774844e080285c2462fa175556282884420b217a94b141005144e8c9e44e3a139509b484b1027601440082ca9620cbd047c42480249c0924b4120b8485dc05df898f9654223580b5a2cb111ed2cfb02350a14847b423dd0c9c865646cfa1b490cf80cff03468345cc84423d91b9e86e8436c01b681bbe07210b3e84948870933e823e2289d193c8e4743922a2f81b5c06d806e7038381c7e071e101988f692ea286b87ff81fe9144e846a0283023d91b9c8dcf437421ba91b5c06d8036d036e80dfc0e47039801c000e100e5f14170a4f8314865e82e0aa26d3ec29451025c0261912ae1732144e850659772cca0f1d0ffe46b7262a46b7c10010b8284a4025283ab93c6c3c181f6c87bc07ef81da107fc3dfc269c079e43dc2229c97aca25150a82c0316252b280595088d602d6823d928ea8dce46e7a36b80db0071506ef838581c5e0ae630592ca403f8a3ed90b243f3a59420fbf458f8fd782c89492963b811f1144eac974248823d90dd086da03842c78823e2289d0b848c9e47ff2184458f4856e16368293d1c1c8e0f438421c251b5c06d8036d036e80df2071d037e01ca00dd00e46047b216f9123e0b7646572c698513a976c58da293e11ac05ad047b237390dd08dae036d01c740e42222041c92c672cdb0aa642a8a2eec29f4132828f0b13608f88dce46e7a1ba14bc68dae036c01b680adc06f9038e81bf00e500721111008391124c05ad026509d3d626c1ff10fdc85900fd30ee74767216403b441e590f3885901e5d0a2747ff81fe00e9a0ed703c301ef81f3e07fa43f6a16440b2007dc43f42235811ec8dce46e7a1ba11b5c06d8036d01be40e2a0730037e038bc0e50070805730293d0a142c0503f124c58144c8ffe47ff89864144e8c9e560e214400cbc85b10317057e847ba11f1144c8fff03d8213d00c6a07a54265043f4120c84701606a24984e9e1e620afc86210647226d81b2c8cf6069b01a74bae429b80b602bee08028a264513a3ffc0b0028be15250ac4908e8047515bf0ae94149eabd107f701fe00e9a0ed703c301ef81f3e07fa43d8213d057ce041655c187d35463c17091ffe0469047b2373d0dd286d806db836ec0e20261c15dba15a0262c127703f121f710a7008960a4a82a9d2a3e211a193cabbc4234823d91b9e86e8436c01b681bbe072115e02af0916be065e43382b7682df216295bb43279569cab140338065e864f2a3d853ea865e45afaa19864f23ffc08d208f646e7236b80e0807a54289219a00ce02b4e42a50ae9c164c8ae757410d6e54198d6f83842a3d10db40469037408f687ff8ae0d105c0469047b237391b5c0704038a81c640e6c057203d2a1709193c925c4289219a00ce00671058b215140baa85d60c560ad4d3f708c46031a0c8e864f2a3d8544c065e5522a9f58713a1c511b5c06da036b037580dd0205911ed166c55b3832790cbca9f545af811a411ec8dce46e7a36b80db006fe06ef81368b2fc3279195c28f64234823d91b9c86e84374a36b80db40db706f301c540e3220e446f784c8d0a8a0a9f04bf898e832723ff90cac92332e41125a1e7f047c4513232791ffcab2a46570a3d908d208f646e72373d0dd08dae036c01b680df206fc03940132851b4a5e35072215a0124c05ad05af09d3c51fa28fa14800aacd09a811dc54810a410297c1e52193c8fff032f2a7d508d208f646e7a1ba10dd286d8036d036dc1bbe0e2f039a81c501bde2b1403fd21f71554005920fd125e345af93278513a32791ffc8611023d237391b9e86e84374a36b80db006da06db81c540e32071d072b8377c1c2c0e2f039a81c200e28072106f781c40149e850a1557a978d0ad02ad615748197953ea8b5f023481251112c044815718570864f232b80ce220e442c6216b42b941005193c865e54faa2d7c08d20494441f820f855ae058d4c168572854f898f8200a1709193c8ffe4308818c00ce0065e465f02d7c0b7c8b67058701620557e8469024a222580890083f02b82154952205c7a543e2ab0147e8a3e852000a2647ff2aacd09a80c1f0327297d87ff43d190f4285920f5308d630590fff07f701fe00e9a0ed703c301ef81f3e07fa554b81f71144c8ffe47ff8a3383d2c10050b848c9e432f2a7d50b62049454a1820f89414152854be2a93147b29f5864f220b808d22a8c02c7219c42dd44a9822d41001144c8a2742e121939193c8ffe47ff815140baa85d61532a19a00a20067103d2a1ec10b1884d4027a015c915ce0b2646b721ae119ec0cff033d01a201b3c13ba436701035212e8656431a012e4191c8c473eb30c9e432f216e80b18857242d8a9438513232791ffc8fff0318019c00cbc8cbe1522a11a4549e049442d901f890ad226194c1d0401441f0472c130e84ee190d07304fc6a36b808e80dce08f5040142e12a8b408f48dce46e7a36b80db006d6038201c540e32071d0717810590a8c05ba058ba15c911ac05b114a1817550c84144a08028474023a810591b5e86d8038285128200a1cd10e6a8dae036c01b581b9e411616be2a03150c811e91b9e9787542d0401423a01629448c10050b848dce46e7a1ba54bc68dae036c036dc0adc06d6070b01c40082c85461488017550a7c05ea0aa505c2446b023d91b9e86e9436c036dc1c5e073506f78a50c0baa85ea05ef098e8200a32791ffe28cd023d237391b9e86e84374a36b80db006da06db81b580dbc06e0038201c480e32071d03980377c0e000e160713038bc0e6a0dc6038a01c840e200416432f232f8535629bf45af8a5890b7c854a02a302d9c518a8ae7046b02c9909288d6e46b7a111019ec0cfb0356836794ddc3ffc0ff00f9f14cc87fa8513219391ffca5e342b40a468535ea999432a01d480ee004d6509d0ee703e301d544d0ca13a0b82864e47ff23ffc17fe060007f72978d52c4856802a5015180c2aa8c54362a2b9c19f60d6f164d04004513217051ffc8fff14c3a1290094a077a03c32a5890a9405461462a2b9c09ac0b264ba60d6e8513217050b848ffe47ff8a5bd0f7c8b5f12f1aa5890ad0054a02a30a4400adc28c542eaa1ee915ce0bc6026b02c991adc91941adf05c247ff8a50452c407dc42c901fa111ac05b114a181755151e05ba0b1d040142e123ff90c220b5f12f1aa548092888d61462a2a3c10ac05d5422e8477851ee15c208f885c2448f8a520518a8a8f02eaa18b4199e8bbf09cb2943031702bfd199e856014f711de03160aff87ff815280a8c28c54573823580b620b26424a235b91ade8cf6067d836780d8a064e432b21449144c8ffe47ff8a4a40f4a84d4524505c24be7aa44015be05d54457825f821743ffc0f4aa61820d905390bab05c14327230d8186e323a080085c1432723ff90a540a5603da81f440fa817810ac905c248ef01549177405dc2f07290848ef02fe82a9417090baa853e05fb055287cb216487c7c1e050b241dfa1ff68fd642c907de83e323ddd0b241ee20ff88fba42c907e983049345864f219c1478c10051c1c90490e1104014513a3279519a047a46e721ba11b5c06da036b01c540e320708039081059149e867102c6216390ae48546146d216b42df428991ffc8fff07f701fe00e9a0ed703c301ef81f3e07a543ee21350a354100508e80416436b236b81b9c59b60fd085920fb90401436b01c540e32041642b9011d02c6c391d0e4a872646d701b681b740dce037601b7105e4a2a0514828a11457851a9453479a06e741d25163e1d2a0b8293ed1ffd0401420b27dbd42d43f59163e3f7e1e8e8b1f1e8d0f77458f87bc88d9861983f722c7c3f4c1b68820c3e3d1f2c8b1f0f9904004a288103512ac261a1d8e8ece458f8768942a2827924e847a82da258b820b216f9220a1b5a0dac86dc46d7036e80dea072c50ab0cf60d6505fa1442236dd43fc10051b6c0def020b212f84c741ba4b36c17050b9215981f75047c4513a3279195c259b43380337c149e87084384a1b681b7406e80723023d9092216fa08f88a2752ed8293d4bc608f64248845650db40dee0392a8488527a38390e108dae036d0391d424c1b590db88dae06dd01bd40e4ca0e608d4a10e4b1a263a0dd286ea46db836e941dc23dd0d08068a4ba1064e54238ffe86f701cb941cc33e932e8676a1b6e0def131d08f646e721ba50dd48dae06db836e81c8e0def072f8170920ee1d9603262263917bc175619ec0cfb035e036780d8a435e193ca8294314819790ce082ca138e930009b50a264513a3ffc08d408f646e72373d0dd086e946d701b600db40db7036b01b780dc006f9037f01c540e32071d072381cc01b7c0ddf037e01c001c2c0e2f0394039580e6a0708038a01c841bde0a4f428509e310a340a2f13fc29fe8099417210f3125e342b427f783c726bd85132327909e827cd024a216f941c8867113ef09fad099417211e6d05c153ca09f410b92076d03d8a83fc4fb80fba53dc813283f261721089b04ca0b9087918200a170915bc0896096b822bc16ec841642eaa11d012f40a8f085d27c6426505c847934289d193c8b5f02d6819790a2004da25c10c9e424a216f941c8867113d309ec841fe27b913dd2112415be1e522e4811360802840e041f04b7509b489d7130f05450b1b0400447ba170908c008c60f9e23ae90bac176642eaa2fd839303b1e080285c2456f015b8112c0abf05bb260e0082c97834316811d00ae405d54547816350c840eba4499040042e0a1290094a0739075701de81e1e5906080085c147ff89df5094804a5025301ce41d5c077a03c323c3c1e2c08070b85078e87ff23ffc4d7aa74807f701fe01dae07be07cf8987015ac0c9e47ff23ffc4c922758032f232f84bca922a13af216c40b64066403d2a1fa10fc484e543120303809545d8a1ffe0494422209b240fc488970f310a2747ff819a00a201b3343d821e950c6804b928b705c2464f23ff90c2204cd44cba1998a3b428991ffca5e342b4013593a0c13284d1c3c7e080085c1539b214a40a540a56074301d800f6a07d103ea268382e0a19394e3a8c36030e819500ea40770032805ea90c94860506cb2365d0d988cf6033e033ec0cf40688069f01a101e6ca65802822624938da70b8d26061987bf89c380928a0e4538a01ee9112e1e462f32064a43108333d09ca89960f230b5e026509a383c8c100111ee85c1432729bb90c000601074f01db4251ca0ff06c3a36391f748cf6067f815b80cf40688035681a181f8c890649530229808b48566445b21119308c1705193ca6e645af819790cd01b3345c3261082e0a12510b7ca0e4422202d9c197c173712f2a2e1824541b334ba5233d81a9e06ad136489b481d1e05544d9f0abf0667a1884cab423dd1ffc8765048321838114c2b3a1ffc8fff0607018650d88867c0c560355c0d74064a42ae218902d54100108028c9e47ff23ffc1dce07c607fd81ff00ff4875507d78978d0ad0268612cea89350aac079c52f889a38092885be5072298090888044a033882dd9197c063012c22105908e825f306070211c0a8c06184ced010350b1a86c4429a815c90cf80ae7250f047c42e123ff90c220b5f04930992d28ec265e144c8ffe426a07a9864f2998c0f92a67745af816b40cbc8f96433405e850c0a264b1e4d08f7424a2839108880cbe0b9b824194cd486050667a18840c9492a64ccd0ffe430ca2ad9246c1b120d988cfb034225ce82b702d781f1e8494507221531157e0cbe0bc1a65b10c42647a080084015325812510888044a020b2211c254c040d445ba10600832591608f8892621290a2647ff23ffc1fdc07f8076b81ef81f3e261902e0a32791ffc8fff1313a36590d988cf6067d81af00d8a0619430c298a5170c0c0e0d99a1f890f308668044b819790b6412521ffe10c90f4b064a4324a18952c2428991b2c86cc467b033ec0d1006a00953051e851323ff91ffe04d40f4b079847ff23ffc4c26056c0fc5089702d804948427040d8f9e09610f8cc23dd0c9c8ffe52f9818611b0e8cf60344036780da8090652ca86568513a19391ffc8708039088391149e85be465f0142816ce25f3030c2962c2496361e0c9c99131ffd08f646e7236b80df2132a17f449e6144c84f40817a24c864f21c840e64115a0b7d195c3e23066416cd0c9e46e721ba120fc8dae036d019c40e605aaa08f887084384a1b681b7406e8072317d0823e21240124e51d6458640a2120c92a60453045a823e2289d4b8686da0374011e9093004990527a52cc2df411f1144e870803908293d126c16fa11ee8ffe43d4a43f4183e0906495301861114e088e0a7a8d8e823e2289d22cc25a1436d01ba03004047a424c0293d1c1e8709436c036e81c6c0e4605b305be8513a32790e1007322e73224d42b707e6823e279b9412406da047b2124507242899143c963a193c865e439829590398c43849c8416d83374100510ae11da1ffc8618433724c046c3c1b581bac15b9122d0a2742e1232791ffe06300be487f3c4a7c85d2060301810196e0e9f07f7a81e04aaa07b250e403fe90b40067912a92560823e211e91b9c8dae06eb01c540e32091642b9016e02c6436b80db00e3f038f132583cd295710db40dfa2dfb06e80397023d9192c846a027085f9026649534144ea5514282879a8817a1b681bf416fd0f35064e47ff22cfc0b30059c02d003eed1fbc87ea47fd268a10c640656460785ec87a74289d47dc852002910909d29bc23d949ca11ea08f88a27464f23ffc40f0250445a302d1c1d2e078503f928c840cf207f650e403d7d4a428c6703f6211d408f49d9d0b190a2642e0a19391ffc85cc4f88a1af1146c0cf60959234181b0e102f430ca18610db406050334837e80cac8c0f0797a1f8512bc056e026723edd088810e1116f04014513a17091ffe24f444a7812a41e1c86790803a3c790e62a1c8036c01de51c0c13c208f8a49a12722401d0e6087324733a36b80db40dba06e701b640ddc08f64adca0099250047c82e0a3ff91ffe24ae03fd287200f60a4d002e621af119ec0d870817a18650db40605037d037e80f30895e38bd040142e121939193c8fff05e30319c0c6207ed432b211d4197c047a46e72373d1b5c06d8036b01c080e2a0719072381cc00e0009e642eaa197919bc058c42c7215c9085a0c5e0236931a8513a327919de0676032f21cc10e648dae036d037380dea06d903928927c23d4818c820c3ffc0f3084014bf8241dcc0d417051ffe2482124681d340ff485a102cd016780fb887ed43f428da0a74c289d0b828679059f816600b38075503f8a3efd1faea2d829d305c147ff2321c4390245d42f202f3818ce06184cb60361d0d8886c5467b019f019f60d4f035e035fc0d9824644803a2cfc0b300731439923d790db006da0703242b87ff81d340fda859902cb01f7146861fa208f88a2642e0a1939193c8ffe47ff817313e2286bc451b033d81a0c0d87030ca18610c0a0669032b232f8181e243403f121e610f60961e44af01b680dd806f206fd01cc8099c865e42220225c19bc0916422d211c8113c24de200e8b3f0398a1cc90db006da0703090ac2c3c1e42485288e7258b09e644bd165e8513a1709193c8fff05d3818780c40065a075301fe540f0067903ff287201ecea413459f83ef9345090e134f7240d463381fc108ea047a494d84f1823e217050c9c8ffe42e621af119ec0d870817a18650c3086da0302819a40dd80dfa032b2303c1e6e87e544af08e31099c8dff43802225c1b5c06d8048b21b581b9e56e60b8285c24327232791ffc8fff11c322e9c0c3c0620032d03a980ff2a38911caa8f0c0b9886bc467b0361c0c3286184302819a40cac8c0f079ba1f950adc23c903ff260210e5c9806436d02d780e421702144ea1c807b3a40bd12bc050538c308f7423e2289d0b828ffe42f202f3c0c308d87467b01a201a5e23a20c0401ff943900c6707b3a1fc108ea047a46e7236b81bac07020278a1428143e091643d42245c134c8455120d0401423e21cb11cbe8dae06dd01b581bac06ea047b211e940b2238f0fe10fbe4da5260210e5a86d80380238d831c087e47b3c3cdd144e895e028289c6859f8168041fe3efa1ffe2314519088df50e740f0e459f81680361c3bfa0b828ffe47ff881e04664074d11ae81fe90b42059a02cf01f710fda87e851b4017310d788cf606c381861183e1e96080085c142f202f3841ba196c02a721531081a8a5f021212f582e0a3ff91ffe21c803d828d050bc80bce06338186132d807ed46c3a1b110d8a859902cb033d80cf80cfb03ee21fa11a9e06bc06bf81b300a9c9ab7344f0a2742e0a1939193c8ffe47ff817310d788cf606c3818610cd20656465f08c8c3cc4289d0c9c8c9e459f816600b40224d507f887200f5a8fb6431901959197c0794428288940b0f417051ffe0e9703f922cfc0b30059c02d003edd0fd88fcf43fb2319ca74c11f1193c8fff118221688168c078503f9216f90e4286da039708c18205e3d7e439020bd0fed0401432723ffc457c873a0787210444584077950e407ef01e3c8656465f08bc408f486e946db837bc9a2411f10b828c9e47ff28b4c1dfca2d802e627d810d788580067b0361c0c308c1609a221bd51b5c06e4039801cd808ec865e424c01264339417051ffc85e4106e855a830c411f10a9422c31165218e01e0e88e6048b28b106eb47d8140c4078042b71423832f21cc11b5c5e22457e289e144e9344481421418987417091ffe20fe113581fe940f021c803d828a6808f48dce437421ba51b5c06da06db837580e040e47039801c201bde228e5152a2f1908bc11f1144e85c2514102459143e04f144f32293d1376097b2e2f047c47ff811c808ea07ed4633840bd0db406ec038401cc84504245a08f8847a46e721ba11b5c06da06eb01cc00e102270048b289d0144e85c14327232791ffc85cc435e233d81b0e0506030c2293d0cd205103fd905c142f202f3832d88256144e8fff050f8293d0a0a1e620b82864e47ff287180b9886bc46bd233d80cf80d870365018650c3086691125889354390224c4513a1939193ca0ff032b232f80f2885050817a1b680e10073225ab20ff1f7f1bfd0f5b0a27432723279441c047a46e72373d0dd08dae036c01b681bac06fe038101c740e600736038001c200e422215063ba1600443c0656465f01979445a04da10e50790823e2289d444e0510048b216e4ff8c11f1144e8c9e4483888800cbc851025a10c9e4657132d8513a1939193c8ffe432b232f8181e065e509121f790e40873d3ec0a06203f3215b808d4463243cca20950e403ff9183e1ea60c9c8ffe432b232f8181e21ef10fe237590dd88dae036d01bd40e4a87660802847c50fba11c811ce815a08f88a2743d721e4108d4056e0282852f448b411f10db286da0376085a40f5c846a02b7046b048b423d91b9c8dcf4374a36b80db00db7036b01bf81c8e070006f78873c080285c2508a0175523968bf604c7225ec10ae13240f210a274273013684390079c4282825782714289909e87d3a0802847c42e121939193c8bc6107f885e918dc0638031a019591f7e87f1465f0867511cc047410c507e3411ec865e46e72373d0dd08b6f06d701b600db406d606eb0391c1b760721020b224590baa85be44b3029d8124c211a080285c2464f211e91b9c86e946d7036dc0dac0719072381cc01bde05d5432f22fe8422c098f44b304168200a11f1193c88e6023a085903f1a0416432f21b590db28b6f06d701b681c7e06ec4253064e507f885501f7e87b450b1023d908f48475023901fc50c6c0656465f085a50db4216420830c9e437601c200e6421280cbd040150a1047c8200a17091b9c86e946d7036dc0dac0e4706f78175517f4098f44c722598804417090c9c8c67031881959197c2112508fa8528423a11ea0802847c509c084fc1ebc88e70239010590840046908d7971a8200a816508e806ec420b21b6808405c6a08f88c9e436b21b651b5c06da0707038fc0dd80732032f284a01ebc8b6f047304f1c2df411f1144e84720288024590920293e0a2004f1426f0a4f82e1223d91b9c86e946d7036dc1c8e0def108a05d585b7815182c742fe80964263e08028a27464f21eb51f6c8475023d237391b5c0702038601c640e60065e45b7814400b1c89e64216854882a51bfd8643881cc0c9ca0781058a7ef00cac8cbe1061082e941aca0c75078082e023d4100508f8885702388245909220490107221b681bdc0725083b898e8513a32790e10072103990293d22ce16fa080085c142f202f3832d8054c420d054e87ff81f71419c8bc6031c0822c412420bb0fdb05c147ff817310d788cf606c3847b83d2c10053ede064c42fd0822c814c37590dd88dae036d01cb0417279ba11eca05908f520b811ed05fa0c990dce4375236b81b740e47072f841dc326410050b828ffe504222f180bc80bce0f372186132d806da03760822c412408f6423d28270082c88e703d6a39f8cf0411f1105c0469048b211c80f5a8e7e2ad50fff03a6867803ee417091b9c86ea46d7036e81c8e0e5f3cd705c2436b21b711b5c0dba039601c98f35c17050c9c8ffe42e621af11af48cf6033e0361c0d9406184334863a82e0a33f933b48cff02f2139787ff87e493f8806da037601c201c6e0e3e039081cc81cdc1feb047b211e940aa074d409504723efd05c1432723ff93f780638032b21731181e12cd0d790401423e211d0fc047df820b4100508f88a27464f27f190adc1fe6020b211c408e82033122d04004200a11f14010202e101e01059105c04690206a245933b48498024c9ff1823e2289d193c8fff0238811d011ce091643d821244092005be4527a19c45bb410010802847c4513a17050c9c8c9e47ff87ef00cac8cbe032f2804c0b9885e4031c06768081a882e020b211c408e8091643f6a12440920116a0b7d04004200a11f10d7c8cff067f01035105c04164238811a848b4100508f88847020b211a4122c8472047301260093205c147ff27fc40c308d87467b01af00b988bc60ff927ef00c6c3d7a3f74193a0c9c8c9e460b019a40ce411030cad06ea4feca36e80bf20e5f0c99047c4513a327911ec847a4236011a4122c8498024c8293d0b7c8cce16cd05c246e721ba91b5c0dba07238397c0baa8bf70c990451159f05c147ff236790da08cf6067d8361c1af6157a0c31047c4a261eb482e121b590db88dae06dd01cb00e4c13ae0c990c6f06371f60832b232f8fbec1001144c85c14327232791ffc85cc435e235e91af68cf6033e033ec1a0c0d3f06c381ab80d1406a90368018650c3092a6032b21988181e0c16022881479197c0554045b214280cbc884e033922d9c2b2c2b7c821c1cb83cdc85f90c990a26450b09a68200a11f10e6087324733a36b80db40dba06e701b640ddc08f6423d2105911cc0469122d0a2742e12327917f61f6f03262325d0cec065e439921b680e4a171a42f085d58200a1cb11cbc8e5f46d7036dc1b7406d60723837bc0dd404164bf82108047b45144261417050c9c8ffe42e627d490d7886692e3f0a26446f0285c9dec11f11bac1278221904510acd05c142e6218e5248c35ea0c687c4608f886d6436ca36b80db40dce0376023d908f488d6047309168200221980a9c8a9e4563820dc22cc100111ee8fff02300118408c408c6024003abc0ed40ed743b701dc4100c0406047d023f83c3c0ec7459f85ce8144e9f0e433c8401d1dce87304399236b80db40dce023d27c603e229f150c5606498513213d0205e3aea0c680c67075d211d43b4473943274319c0c646cce0b828ffe4f33018611b0e86c44362a363919ec067c067d833fc0d280d2f034e81ab40d680d76035e01b000d920d9e036a0369c0d0206cc034301731178c1eb1032727b580ed09eda032b232f83db80ee74f7203ae93ae21da3144d0c9e463f875993cdc8a7e036d076850e644be6144c9ed30c93064e464f87b3c3daa3b9e0a881616144c98a4451b013d8086a1d98116d047c45132289d0b829dae453f017a03d74066e4285014301d748c7f0ed0a79b90b7006da037601c200e4207323cff064e45b3819b43b4209d61d750474082d08f648aca12448c6417050c600bce0f55879dc3cfa7a0a0c9c856e03b2a7a8118dc066a031b018c4159e88a702649db0823e2289d0c9c8c9e47ff21959197c0c0f0f412319c0c700b074773a3ae916ce1e6e436d01c201c6e07210399016f90cbc85a502880293d140c09270663277145b343ffc16dc1d98159f0a4f4b3e8916863382c1d1dce8b670f37245745bfc32790cd006310773a79b90db4073208aca4b488c6417090e4a072e02eaa19311774325a0baa8dae1c8f05c1432723ff93c8e85e40334817310d788d7b467b033ec0d640d870368018650cac86050607877840eca8ece42b702d5c14dc05c0471fa1c811b5c06d803890389890e43ff93c4806194f1f017051ffc94254327265d47ff417050b84864e47ff2303c197e076542b70543c0b9886bc467b01ac81b2c1de1032303b391dce8b570537050dc22b28aa74a4a81b6817ee4a060b828ffe46c3a33d80d7850960858105a144e85c147ff215283a880ee7433c877540b9886bc46bd235ed19ec067c067d81a881a8e06b206c381ad40da00619430c25f203bd40ffe4f00a303c24663ade0c9c8c9e43b2a47f80cac8cbe0ef083b390a6c0b5702a6211b411ec8dce4374236b80db407300390829fc0cbc85be45b78768832722cbc166e07684767277840cac8669066b8584832721984197e15da0c1c6cea0b848dee039281cb83b2c107702eaa31f83264289d178c09f707ff276200c328d874362a33d819f60d4f035681ad00d8006a503061dc38ede8188464b416803b36854002a62297c3b5e3b3a08f8872c43972397d1b5c06da06dd037580e4206ea02df211e90b5a4b463ab031da3b5605e94eb3075c475d418c0ed4c13a075d4315c08da0c96447b2397d1b741baa13ac851509d30c7f023a8163908f4871946d70dce82aa015000acc88a71d6f06380b0b05c24bf8241dc0bc2193618fe0c57064b244a91cbc85fc0259036dc1bde263e22ba16fa0c9c8ffe4ea98543c32d8061846c3a33d80d3a0d4f035681ad01b3c06564eb701da1165e0a264eb603ae90a180c6e04eb212e475bc3ffc16ac74220a8406360b0b064e42a0015313acc866a086f856482e1216140ed08c7f023a811e91b9c86ea46d7036e81c8e0e5f02eaa315864b417050c9c8bcf066b0134075bc19391ffc8c0f0330832fc1ffc950f0cb6018610d88867c06a3035980aec0536397105c1432723ff939c69d074e9e870c0cae4289909e804f6027a862b00c9c8ffe4e8e232fc3a400656460b818611b0e86c4467b019f01a3e0d4f0356835d80d7806c006b301b20189c85400ce801550e59c3ff91b3c8cf606c398a282e0a19391ffc864642f202f380c62196c030c215311b0e86c4467b019f01b3c0d4606b301959181e066102bb05368513217050c9c8ffe42e621af11af68cf6067d81a081a0c06a206a381ac81b0e0d9603680186136888a360e74019190cd206564607819840aec088f029b01169158e15320c9c8ffe465f97818d99a327cded4289d0b828ffe430ca361d0d8886c5467b019f019f60d1f06a781ab41aec06bc0360036781acc06a5036601731178c1cc944f3819250c685d76144e85c24e5fa1488200e8732436d01c940baa84b220310a264e1c213d009ec0eba4e5c21160e5bc15002a64728914be055402a0019391ffc9ca94623019100cac8c1702f4a12e9114e159a0b828fff0323256300bc8063105b705648513a3b390b381c6c4817a14400db407080527a14143ad417050c9c8ffe47ff82e180bac04580e33818651b0e86c4467b019f01b3c0d66035d035fc1b4e1c7d42ed014c80a600ece42d4871b1198c06680cad05c2494483b390b38046d0e36223d90cd00dce4374a5d681b5c0db705dba391c1bde04aa25050c9e42ce011b4205e9c4711ed0a27430281d690a0a095e0b0f21b680df40dfa026504cc8327270e036668668064f86f69315806494325218c818cc062403b423ae91d9c8595064f2116008ea046d0817a11e90db40dce46e7a1bb00de00708038a01c840e640dae036c019790e2a0e160717994182e0a19391ffc8b860cae2327c197c1c1e4607832fc0cc2064a46cba1b310d9a867c067d819f81a8c0d66036281a980aec0618429b017942a641705193c8ffe4308818652f4206c44362a3b390cf80cfb06a301a940d98064945e7018d018ce054c475d21da10a6c859502ab0116008ea102f436d01c500e64065e45b7815c094cc11f1144c8a2742e0a32791ffc9baf4280014040a04074003be03dbc0f8207c203e283e39149e8675070721c211b5c06da03810391c1bdc1bd80df022e18de7c193936668c9f0ded268a132ae17060b82995a1ffd0a2642e1213d037660f5642eaa4b1512f608e713bf05c2432722f180baa9bb3090b065712e5a8cf6034406ef1197e064a4366a19f80d4c12a60870863d0c5b417051ffc86194362a33ec0d98064945e7043849404289909e80f56493d92c58200223dd144c85c147ff26d2910fc087f0220011041d3c040203aaa19d436fa8b860dc4018651b0e86c44362a33d80cf80cfb06a30355c0d4a06cc0dc8a1454dbf417050c9c995c4324a19290cc00bce062302adc90c4289937048a36028a8116936fe341a0c9c995c465f9956867b048b873dc28991ffc9b6b09a6018651b0e86c5467b033ec0d5a06cc0db8228d822d41939366686494334819a8567428990b828ffe4daf817310d788cf606830361c08b48618451b1b4482e0a3ff90bb0060605d7828990c9c8ffe4c56059440c8c864a451b013d008b499234683218380cd40cf603568ace851323ff9361c8fa603ec219d4da1c5cb4bc043ff931581b3c43060150032d819da33c11b2a4d9c9a7d86078656853f86cd833b443861ffc860e0d9910e18ca599558327219e919f49a0a467b033ec345a06d00cad0ffe4d8e21838364405c1494021539330e64c214fe19964513264b934a804f432ab040042e0a3ff932d819da030c22a790a9c8d8742a0833d8081a86bc053385cc8513217050c9c8ffe4d71a2ffc0c000b8702e301944194c07fc4617219d41b0e86c44362a33d80cf80cfb033d01b240d9006a50366026d8d79c6bc020044384153c9aed0a9d12a60ab5220dc45bc1001144c8541053f8103514cc0c4e03232192909e831de144c85c1432723ff931f21a10433a868a134f69abb46cf21b4119ec0cfb03610361c1b1e0d9606bd81861358a05cc4ca5a17600c0c0baf027a019190cd21651324705c1432722e18357405e502f201919197e0c4e4ce806088d5b9aab8513213d4242c438608008ffe42a00183032d8061842a62361d08340cf60c88a353c86fc10010b82864e47ff26a1432d819da030c251741b0e86c44362a33d80cf80cfb068f81a501a5e06b1035e035980d9805cc42ec01818175e054c432b219190990084e0633033583416040d48970106015dc3d1a0c9c8ffe4d3e017050b9886be467f833f8870c5434870c1818bc0c17051ffc99870d2a0692c34d405cc435e233d81a8e0d8706c7836580a9c86184cc0229fcd16c17050c9c8ffe4d30065b00c30854e436221b15179c65ca0b82864e47ff217940bc80c1702a7219590d4c8cbf033f01b3432343ff91b3c86d0467b033ec1a8e0d8706bd863dc30c417050c9c8ffe4d1f015391a8e86a64cb6233d80cfc06bc0366868702e6410010b829a3645438179432d819da09bd0a9e8200217050b9886bc435f233d819fe0d47067f19dd851321939193e172d427a192e8d02199682e0a19391ffc9a1802a62297c14cc053202aa0173132228c1702f201959188c191a080085c1454b02138081a84190ccba18905dbc3f5d33d685320cf9867f454f416042b8c3ff90cf48cfa467b033ec1b0e67fa1ffc90e14433033e92ad40cfb0a1206198870a219819f48cfe4ced255a819f60cff036801af8c0f4351d0d4a996c467b033ec0d780d9e0362981e82e0a66e533b605cc435e21af919ec0cff06a3833f833be10e10a9d0400487082a7914cc4bf60a80675e1ffc867a4cbc8cfa8cea015392a1e65b21ffc99cb0433055a8c5143ff9181e0a5f02a6264dccb6410011ffc930546130367d0da086d14cb6019f019f6067e02a621ab819f406aa052f829980aa8642a0b828ffe4cd724c151b3c86d0467b033ec1b0e0d7b0a128c2e82e0a3ff90c328d874362a33d819f6067a06a781af00d4a05cc4ccda15000a988a5f0533015502a1e644608009280491ca2a1c9bd415002e641001144c85c147ff219d40c329280491ca361d19ec067a035e015000b988a6725fb05c147ff218180bb00baf054f26478cb6428990c9c86564bc0219a409ea0c4e0c8d0cf6067d8361c0da065961af68cfb03681781833e033ec0d9006cc032325d80c8a43ff91a8e86a5467b033ec1b3c06c5098286188417840d881e24b8d0db408d6036c81ba02ea65ee61ffc92072f5705cc4bc005c7c35e42ebc3158192a0b82864e432b25cb519ec06bc0bad017310c9491b920e105c147ff236790da08cf6067d8361c1b2c0d7b08fb0619823e2289d0b580a0e02df251d5149e8a1f0c1c091688d6847a82e0a19391ffc85e5060b81531267e195a0b9891bb1a8f05c143272648c0b988d7a46bda19f019f606ca0368031dcc8ac17051ffc860605d784928323419391a8e86a6467b019f81b3c06cd032b219a4323447a0323432fc627418300c1c63ea08008ffe430c2361d19ec067a0356810350848159a125e241a080285c2447b237391b9e8dae036c01b581c8e0dbb020b217550968211a3112195a08b0146a314305c1454f24df02a741001153c98ed441b84cac35e41731182e195a080085c147ff22a790a9c905b041b81731116e85e503432491430c462d910cc18db467b01a20254c635a1ffc8d4706c385cb420b65eae0b82864e47ff21af0318a0a9e4352a1a9919f6067e036281b340c3086494325219a40bc85d6a080085c147ff248a8106e05cc445ba1a110d0c8cfb067f81a941b1c054e42f2861882e0a19391ffc95710ab5019290c328618465f82ebcbc043ff91b2c86cc467b033ec0d780d9e0362981f87ff2481c0c1818620b38185003d4062283136878a301318954c0121b680e42118c4bf78b7f823e2245929040dd64376236b80db40dce023d223d908d8620608da61ca0b828ffe46cf21b4119ec0cfb06c3835ec8c841005144c8ffe48ee23bbc0cea1041020b21e7508e861d61ffc861130e918731e8f18590b7d14e12993047c447b237391b9e86e846d701b600db40dd6038a81cc01c5e0708038a01c84122c985e423e224d81e9c569e144e8ffe43088293d30b08b570ae10c9e42df216e40b700ae602bf219942fde197a0b5a08d6047b237391b9e86e846d701b600db4071503980377c1c2c0e2f038a01c840b7c85c04c1e03d38c1c41709193c861e061f857e864f23ff90c22182c457322dbc2cfa065e424a215c10abc062e15ff040142e1215f915f685e00c1181251107e055e14f70506144f05cc460b86188982818610b82864e47ff21838a80c263912be0857082d047c4c01024591bac86ee46d7036e81c7e0e6702e022dfd2f7a327a16ae053c15f7179b231905c24bfe0c9e823e21cb12ff4463612f61756080286d90374011e911ec847120c3061e061f0c96823e21cb91cbe86da06dd01c840dd40b7f424c847a8bd98656883b898f87ff22d9c0b700fde453f83d3928828c1f0453835e920ca2b3e08f88a2746fba1bf11b5c06d806eb0373c1c1e09164a57047a823e2289d141e17cf0266a1bf10db00dcf03900412c47b411f1123e0926047b2170122ba1ba213ec289e13ee289e144c8ffe452f85ee10a9886740352a4638bdac43d1245651560b580af7032f2337c64b458fc23d429fc2f5859460a0a1e721ffc965146078619820023ff9183e14f1497aa299882bc4d002a645e0030c428990b82864e47ff230d8186e0ffb4324219d4912c28991ffc86750a8f061982e0251345bfc1b681bdc4d120b828ffe46cb21b3119ec0cfb035e01b140c3286184607142587cb22cd87c7c17051ffc8be702f885cc837a9344836c0735853702d5c2b0c38fc2e04289d0a125d3a0c1c195a0b82864e4bba819591b3c86d0467b033ec1b2c0d7b0abd064982e0a19391ffc8c170334817312ebc1926144c864e47ff234bc1b3c0656460f0143826941005131e898e441f1008832724b307ff4289909ea1926236c1af213dc3aea09b013a21a4c261a0b82864e435e03678ba7c44146eb4519d0b7049461b8e917c46db816b08d8447942e642d7c667c1bd44c3c33d82e4a3bba0c9c8ffe46c3836580c9486494310819a4199e86050c2d111b08030a27464f21c200e641704149f04f8144f065e42888a4f832723ff90d108d17467b033fc1b0e0d960369047f430c419392de83ffa0c9c8ffe466b019b00c9291b90c3117230c9d04ca2e430d2f06cf16308b8b05c286cf248ac30c417a82eac2ee84e3433d81a0c22da0b848dee0392927e893e098f84af14b1832721a211a2e8cf6067f836580da4064a4324a31180c64195a2dc217010b81228991ffc84d41ddd05080cbd06da2c3d16c72c83085e08e885bc0b7e4141412bc13321ddc96f909531369832723ff90d109637467b0361c1b2c0619465f864a8200a11f11ffc85680b4205a3c082c86d9436d01bb00e6409164803858e823585b2208f88a2744838245c2d9485220803a1cc10e648dae036d037380db216d04200a10e810dc105a0802846a0477a59bc082c94900eeb0a2749c396c582b48eff89c38a2786c38619851323ff91ddc84d40b20a21782d6e8598059f816701e0c877e43c0a55f88f741005193c96a942b405a102d1e0416436ca5a3524a286da033881cc825a4456608028a27421d021ec10dc077e420b21b590db28dae036d037dc1c1c0e3f037d01cc8099416950527a59f49aec23dd144e850a051f058642c02241a1ffc886f2d05047c4513a1b590db28dae036d0383822b28927149f0ffe443b015b43bf418650c948649433491e8823e2289d193c8927028484be42df424591bac86ec46d701b681b9c06d92ca50469082d0a264473965a823508f68200a32790b301467020b211a411ec947546e7241f916be0dae05b7930f896e84948200a1b640dd014ca082d0778423a013d01e0c846e047395ab8527a283832f44ea820b419391ffc8a7f02a62351d0d4a8cf6067d836780d8a0656430706188325226e91b2e867c0d390eee498b962f8200a1179117c8429020f041687ff22cfc0ad41dfa0c9c8689468ba19f019fe069803690588432b423dd08f895f10b0d856bd1b0e8cf6034402419122e0916437621b682c3c1dd6144c8ffe460f10f58513a141412bc4062144c96061ffd0a26432723ff908a4049d04cfa34bd0d308cf6033e01a081a0c0d8706cf811690c32906c032b2303c447c143408aa0c1f04cfa47d030c419391ffc8688468ba33d819fe0d8703690186520d80605032b2303c0eea8eff444b84cd8200a5731163c15de4803a1cc10e648dae036d037380db2047a447b211c411cc04164783211b00b201e062b5e8d87467b034bc2b5a159945132289d0a140a160527a1de125381c22144c864e47ff2147928a61342144c8ffe486d818611b0e86c5467b033ec1a5e06cc091aa14280a2a050e0325254780c420781423692768200a11e911ec8471205315af46c3a33d81a5e0c1f045384d1883f8ffe849b15a78513a14143bac1de12992863508da84e9823e2289d193c84980288811e91b9c86e846d701b680e600721032f216b02df4229c80fc19390caa0e9e03b684a390fd286c54ab5233ec10cc0a6603528a9e82e0a2bb90c8c853223710ffe4abf018610c32906c0abca365919ec06bc06cf10d78362a547919f6063225c905e40b9905c14327219250c94866902f204a88175e549a08008d96436621b3519ec0cfb033f14d582002361d0d8a8d8e467b033ec19fe067a034401a940d0c5346144c85c1432723ff91ffe0618430ca54c1193e0c170336019a40c928d9646cba1b310d9a8cf6033e033ec0cfc0d1f069b01a740d780d0f034e035980d7406840353025d80b98845a429902ebc0bb20c0e028c0153116ac0aef42ba2233d0b0404dc427504d982e0a19392a488cf606cb019250c948c670623018900cac910e0b9905c1432723ff90d780d9e2a0305de0bab064e46c3a1b1519ec0cfb06cf01b30236e195a109e22da1b0e86c5467b033ec0cf406a529c5060c1ffd12a6116d05c147ff219e919fc8cf6067f8351c1b0e06be02a6218650bb017320cac9070284b08a708b508f747ff2497121fa0618448324a981b1c8445067f81a1822d4525c79fc4de43d3429fca4bc15a87ff41705298c064943252319c0c4805cc435e21af919ec0cff06a3833f821c24e0a1b2c86cc4366a33d819f6067e033d01af01b3c06c50353043849c7c19e80d10068403530103521c212a602a7210a045b4365923c61b3211ae23be144c84f4031a864986cb21b3519ec067e033d01af00d4c10e126e5059226a3047c4513a46310db406e8023d2126409300b7f4527a39191b741c262396098f4a4d04cc824c0a4f823e2289d193c86fa06fd01c200e420732026501331149e8936028882df90ccc197a0a0a289e0b848aa74a4a817702eac15b03e4c45b84c34153123e01a960b84855145eb0aa783ed216407db411f10e608e6746d7036e81b9c0dde03770245908940469024a216f047b41b606e7c11f10dac86d946d701b681b9c0e3f0376023d9278e1702132e84cd45df860a847b246b48acc4e18513c1005167e08f6423d22dfd0842047642c4855188e40ffe837e21b6037b411f1193c86d94928a1b6816de06ec03990456525a4245a0800886727a7064946cb233d81a6c069d026c09cf834a034bc86ec3078140e195a0800885f0219040d89cb139a883b92f186e721ba10dd48dae036d036e81c8e073003908397c9d9c4d78206c4db48e3417051ffc939a04c324d310c3084c242ec817982e6438791c3e871046d701b681b6e0e47039801c841cbc4ece0ada3e3e0d10868a467b033ec0d240d7b09cd0986830605cc83681305877f22feca0fc36e80e4c41de080285c244a70253c1dfc84c6459f01bd51bdc8def46d701b681b6e07300390845651cbc4f1a1a0c8685467b019f81b3c06a10982851e82f3061882e0a3ff90cf48cfa467f233d819f60cff03490361c0da006be04c324c140b9885d90c330400435e21af919ec0cff0683033f8116e8446081b067a467d233f919ec0cfb067f8361c0da006be0982919082e0a3ff91a0c934c467b030388e3c1035130c8836116f05c2436e24f151b740bf702fc81c982eac10c4206c19e919ec1a0208f886d6436ca36b80db40dce03760456511ec8491122d12f116ff06d6436ca49451b5c06da039601cc825e245661a6c069d026c09ce89d48400864f2197916cc8c7b062b82cdc64b41709167c05c045bfa4bc50bf20bf70bab0c560bab05a0046b88f6833d04a5c206c1a210d148cf6067d81a4819f404c242002170512dc10da02e624a20206c17051ffc8be6263706be0b990cff0d7d05c1432723ff917fe0600185f0a66153d05c147ff24db4260a0a9e42a7218650bb04dba135c1dd6135c1e52150c10360cf81a2608a2103608008a9e42a724dc914cc0a8620a905d802f285cc8533040d87ff243f422040c2e491e90c588e324cd89b6c1705153c854e4299015082e6417051ffc85f402f905cc8200217051ffc84a4025283bb9183e08a70268a22d9265034be113e241a080085c147ff21290094a0f06453f8307c114e054e4268a47cc6a3c3b380e9211c61e8d0ffe460f879e87ff234190d0c8cf6067f836781b1c4c460aaa2b1a080285c244a70253c4c3c4c152410351e114c22da0b828ffe43d0247190be805f202e621af11af686be467b033ec19fe0d060345033f8862c2d7c992c26b8793c33d81a0c22de24561a2219ec341a0928844826410b760b7d0967082d05ad05bb815c858b43ff90c220494444b0570897d115982fa85cc820b212d0272c229848342b587ff415a47ff433d80cf80d9e036204c1430cc1b6839941cc032f411a811ec930a486c0dcf8200a1709129c04a909c50531081b0a26432723ff919ce432a19ec1b52192c84ec138f04d40f410541081b09bb13bf0cc709cb06da1c3f0b6f0cbd08f6423d211a8968c3ff90ad40a7f09748618864f219350c988664066f865e8513a293d09bc277e1b0e8cf606a781ab40aa8159a0d98192611ec91ad20870dba0e4d04e244e3a12c862fc10051b5e0700020b220f8083c138a0c5a0609199f0a4f4288065e831205cc85af865e8239091682830a4f86b3a33ec356448ac30cc2edd1afc8d7f467b019f01b3c06c423cf040142e123ff90c2206d90374037b80e020e4e020b212c411ae098f48e58261d11de85fe427682ee8272411f1144e8c9e42d102d181f3c0f5f45bda27bc22ba40be167e059c0fb508f7451321278093a241a0c9c8ffe465f831180c32856d0fb506da205f0dce46d70702883f047a894784008200217050c9c8d2f035e0173121920602091084d282e0a19391ffc8bff0300061683120aee8256098686ab81ae80b541572130c8cfb1a4d11cb0bab07250bab0ffe48cb861984c7a472c17f4175612f404b2130f0bf60bab05b8122d056d1ffd0a2743baa1414135c095e0272a37fd0e008dae036c037580e600e0f08491219847ba28991b3c86d2467b033fc1a7e0d1704832143428f414790cfc1a8608009102081b040042e0a3ff90a540a56060f8229c0c3090600acd06d6436ca36b80db40e3f039910788904065683272195918ee8d9f433e06ca867f8d8e847ba28990c9c88ff02868115423f0195a2398363a1ffc8ad7060703ff9153c91960c33067c1aaf0ffe460f84d0832723ff9183c10c948870656869781af02192134a19ec361e0b828ffe42ed017600c9491b90c3304b1108d09be09e509b7189d084f09a10fff06b301ae816ac15d60aaa1586142c25de0db41b66200e293e0a6c153223e434be0c9c867a467d233d819f60d96090721b408f5c17051ffc8d8706cb018590bc8192619ec367a0c9c8d874362a33d819f60d9e0366019590c6219260c1c3ffa0c9286690cad0656467f86d2833e0d9f880d231984bbc1929175e17321b0e8cf61a5f0cf606c391ee867d81b141ffc8c1f02b506188324a19290c620cbf0cad0616460f065683110656867d8d7b867b033ec0d780d9e036290e882e122ef88e943ff91f5e075507fd81e380f8c07fc077383efd23901ea60bc0333e144c84d61ffd0c46198d0d8e445b233fc34341709131e8bd7130f056d238d06bc0b9910aa085d843151a0c8686467b033fc0d780d9e06c710e882e6233d835e4143832b446383664319c2e643118325433d86cb4365919ec1a760d88867c1acd0d26098507220b8106da03760916836d06e8864f21b590db28dae036d038fc0e64115c22b30a27464f237590ddc8dae06dd038381c7e0e670527a170116fe85ae22cf054e4362a33ec352c33d819f606bc036281731181c186619f61b1620ac245a08f88a27464f21bb00e100721039904565122c8b7f449b016e4149e8cce0cbd06da03840a4f823e232790dc48dc746d7036dc1bac07300391024590cbc85b916ff054e42612353919fe349e22ac86da22b30671149f05c0488805628338865e823e2289d193c85b9049b01979149e873046d70e0e836d072185bfa16b80b72197a0e420732080385c082e121c940e5c05d5464b217a8326c13951bfe870146d701b680df20dfa02650997836d0dee8200a17090b808e3f439021c851b5c06d8036d0391c1c5e072e0326a32590bd405d54296014b857d4100111ee8a264206a24190850049d116d0ffe460f8150412ee134218fe0c964200a17090e588e5e46d7036dc0dac0e4706f78175520ee097b04c7210d80872105a080088f7443f021fc22cc28990c9c8ffe48360432830cc436471342238483435ed19f61b4208f88a27464f237580de2073021cf10e5144f0dae1c7f06d81c5f0cbe0cbd05c1432723ff90cf490f8217705c1432723ff90d1090aa467b02ffc0c0040c60a1c1342144c8ffe48360186121a28a2e06cfa1b450cf8067e034c034b882c441b086bc24590cbc88e60288893782002401447bc100108604166155c15520c1018660990407e0990134a183e3ffa096c130a0db01c820db01c020b82864e4868a1800219290700cad0a2642e0a19391ffc8c2e430c22ffc0ce8195a0b82864e47ff2180084c4100111ee8a2648570103508a00430045b24214093c241a144c85c1432723ff90cf48cfa467f233d819f60cff06c381b400d7c427611ee8866084104214483428990b82864e47ff21a210d148d17467b033ec19fe0d8706bd81b4820d80656433a041c00c30860d0b9908f747ff81ef848341328266c229c45b411f1144e893f0250891686eb21bb11b5c06da039601c9420ee193611ee90740c9d0a26424e8114845b42899093c0445116f0c1f0c310dce4374236b80db4073003908401c5bfc17090bf805fa0bab0654120d08f743272120432b428991ffc867403030619851323ff919ce0c1e0c310ffe460f8229c567419f0357411e911ec84740236041686c3a33d8356c2a79116e8530111f086605338a9e8433040d826404d0822a040d86d70dd682e6210350d7c8cff19fd040142e1212f817ae04164210098f824885c085fb098e86d701b680dac06e8020b211d023d41cc8200e40f2080286d903740105911ce11ea1b8c06ec0390822f908bc847c45bfa170109340926122d0a1f122d0d87185d05de130f0401436c81ba008f488f644738235c20b411f10dea8def46d7036dc1bac06e9048b211c823d428991ffc84d4133f0a26428703ff9183c269a080285c2436c837b81bfc070103928261d131e8bd702eaa2ee809ca89c6446b8136912f4105a144e9004193d1002081b0cee033c065e867d233ec0d14241a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20354 24449 == neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20354 24449 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b76 : f 76 = true) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 44, 79, 90, 153, 169, 174, 181, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 76 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b39 b45 b76 b84 b87 b90 b103
