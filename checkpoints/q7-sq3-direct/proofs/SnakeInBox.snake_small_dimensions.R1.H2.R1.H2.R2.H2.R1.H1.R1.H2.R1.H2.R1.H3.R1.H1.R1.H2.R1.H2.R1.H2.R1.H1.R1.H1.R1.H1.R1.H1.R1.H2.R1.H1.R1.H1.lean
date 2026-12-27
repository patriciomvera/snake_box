import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 4496351235) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))) (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 110512261111943) (.fork (leaf 110512261111941) (leaf 118480929112868742923075716))))) (.fork (.fork (.fork (leaf 118482109704489460334379140) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120295719821861886777966726) (leaf 1187857)))))) (.fork (.fork (.fork (.fork (leaf 44531361898509) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 10671579283) (leaf 10671579275)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (leaf 101716168319113)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 1417261) (leaf 33538124898317)) (.fork (leaf 33538124849165) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 34637770743823) (leaf 34637770711055)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 105015105904807) (leaf 96218744414351)))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (leaf 106114751783081)) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 64325524299827)))) (.fork (.fork (leaf 64324987297813) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161703) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 101717107859607) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (leaf 132990990575935767857922200)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 47833655336967) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 1646665) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 128107668906181) (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 113813212455051) (leaf 138430640403998419151503498))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 121509793849541)) (.fork (leaf 121509793849485) (.fork (leaf 114912724033677) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190)))))) (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 44535523123217)))) (.fork (.fork (leaf 101553901350691461298487368) (leaf 123709085573325)) (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 64327135158341) (leaf 64327403610181)) (.fork (leaf 64327672045637) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151174)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 135804250415255) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 136904298930377) (.fork (leaf 142662397308512430324252824) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 123710025212121)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025212065)) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 123709890896033)))) (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581)))))) (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (leaf 108807751488355205487820872)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 110016824881924623630630988))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (leaf 140203773452463)) (.fork (leaf 131407143362735) (.fork (leaf 141303419363561) (leaf 132507192074449))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493)))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 65427854778423)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 136905775554745)) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615675)) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8255332411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (leaf 68727731888189)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (leaf 4211023)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4292973) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4473225))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4555183)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473273) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061)))) (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4538831)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4522495) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 12080734260)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543928876)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 98967321215016) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 13690953804))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))) (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 13825171534) (leaf 14698528846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xffc0ffe07ff95d5cc010ccad03f881fc81fcc8fe703fa01cc40e640752075301db81dbc07b103d901f100f8a07e607e75fe283ff03ff8bffc5ff6428701d140ec407a903d937d587b741ff81ffc0e9f076b83d7c0f840fce6fab0fd783ff03ff81ffe57572ff001fc40fe40fe647f381fd00e62073203a903a980edc0ede03d881f100f8a07e603ecb10bc3fad7d70bf0e5fd947ff83b3dbe908b1ebfa707fe07ff9706cbc7e8fb742ca5f488200229390b7287fe07ff95d5c0932049a049b038d80e38073c039f01d840ec407640767a3b581dae07700773220181dde857902cb1327c0ecc8769449702b9cbf3c5f9f03aea14300bf209cf0306229390e0c8e0e46af01ac01b9e06e206eb01c540ac05689166ba289c14be2b0463f704e4bf310a4e429c824bc59f685b20b5a9d1c87ff81418097ca944434021a050d0484cc0332833380cd0066d0338819d8114e846e422e0442abab810b8be9a5f626faaa2c78bef45f7d4777a165a64541ff8bd228579beed5757075ba165808683a5abe9e57572fb6139550a1c0e4607b303dd95a0485f9aa1b0a4e6bab81c980f5207c603e6aa5610b2c05f904e7cc1687ff81f680e980ecf03d601efa71f41ff80eb2077503dc03e581feece55b8375f48421717d34bd2a8e9f076b83d7c0f8539560bf8075403b803d9c1f1d38fa0ffc5f4443b81706c7f7429390ffc57572f98212640e38073e03b101d901dae0ee64777b79780af2363e2563974843a38063a4537060c8527216e918ee87fe2e0d978fd1fec0736073703ab81d5e0ee703db03db80f9207ca07eb03f5c0fec5e5e2f6da2b989946507207d3a3f19be0489c604e3813900f24878442861746917dc05f202e6a1bf51bfc8d5e035901c340e280712031c37b76087c29390b7287fe1173174f4bde4850002860285c0a14078443cf21e9541123b1a6ecdce85af7721ff818ac5ee10f4b0a4e42dd21ff80c70870d46af01bf4ba7e07846f6f817350be404e5ba3505020497416f852722fbaec6429390b412d3e6c7c5d21052721ff8bd82850005378299c0a180a17028501e110f3c87a5449701390bd9285a037e107fe2f62031b9bada41db1f4f0c7746278ae76a3cc29390b748c7743ff018e90c708bce2eb682efc1f4e85cd45f701e1109c85ea9429a8b30d0d7a86c046af01ad00e280e272743410f852721ff8bd3485a00df821468146e079e43c92281c127c097f4341219a00ced422218eede974c499ab283ff174f87e341ff8bd1e0eae077301ed80f9339560af25e682f3a979e0bd005e852f41214380e8a07a99cab045403a301d2672acd8f8958f79f60a78074803d44e55abab951ccbce40eb707bb4e55838d01c901c9f39560e7a0ec603b2ce55852727470b3741a65435901ac40dcc4d3a03062273e646d5d5c0932071c039f01d880ec80eef5b1f07470adfcb5360ffc0ffe2bab979450932071c039f01d880ec8076e477323bbd0af35d6a1ffc5e3f6f21b706c0fe20fe7039881cc80ea40ea6076f01ec40f6407c4bc5f07fe07fb01f240fed78ea0ffc0ffe2bab81ff1b8361fd60ffc0ffe2f1683f990e62073203a903a981dbc07b103d901f140fcd10be0b7487fe2e0d81cd81cdc0eae075783b9c0f6c0f6e03e503f58bb0085542ecd22f380c6805d42ef822718138e04e403c921e110be405cd437ea1bf91bfc8dff5b1f235780d6006b206b3141c80d8206ce037081ba81b8e0de706bf01ba00e2406f202b00b30c15ee08df463bb77590b6005a802d48325909008c9e1ebca1110275111be0b748c7743ff177540f0885f202e6a1bf91bfc8dff5b1f21ac00d640d6628390371c1bce0712037903f1915ee5dd642d4032590c3423720f3d4a4e080305ba425e976e40b9a85da02f017709598686be46bf21ac00d640de7037881ff815ee0591149812c6c7e341ff8ba7c0fc66839069950d6406f1037a02bde58dc16e50b748c7743ff01bf50dfc8dfe46ffad8f91abc06b0035903598a0e4070406f381c480de40fc645fb28b98ba7a05da02f001709bb36079e430d02bdc9494325a140ec4da0ffc5d812ec8b41c81f8cdd9342725d40852721ffaec7429390ffc5d8b03c22143009cb74c2149c87fe0272174ed0a000a17028501e790f4a892e83b75d76149d0a4e43ff03e9d994653312e908d8f89dda5d6d2eba229bc0a73754e34ca86b20358835bc0dcc06f1037a5d6ca65385baa6d9a2bdcba3a840142dd218d4a8f2d0b2037ca35781b9e05602ead01735153c0ab642c621065cdac10050b74889f05d7102540acc882e10df07fe2e9801e1109c85d4b07d3b328c0b2d74aa0ffc05942ea2818e9ba42d072ba8307fe2e9c8b30cba620fc65173082240b2339ba19fe9b479d155d211b1f5d1d835ea35f90d808d5e035901ad00e1a0dfeba3f50729cdb07fe025e81650a6620fa76e8d0d8f8ba42063a431cb7471598686c0435a0389ee8b41c355aa2387a1c4e5d160c7306396a3ca6ae2e8b41ff8a0e40fc644975d1182dd231dd0c520c4f20d405cd8200a16e9113e5cf55661a2d9c0d7a8d7e46bfa35780d640d6606b701b200dd4070d06ff01ba40c74863942b0018a40b9a8bae05d78263d0994cef3159f08df4527216e918eedc942e6a01735b9ac063a4386a1c391c3c8d5e035801ac80d7a0710038a837d8b9b08c860627173650b4205b00240214980c0a63be0b5016da18eedc40192d0c2702c8dcd282dd22e1ae37c16e50b7487fe02e6a1768b9605cb5464b818680f3c8504045f06e1119ce86744dc1370b8198e06650295034bc1a7e068a069b01a7809dc8af602e122e9e64a431dd192c871046af01c35d62c237d149c85ba463ba3218189c06394386a1c391c3c8e1f46af01ac00d640d66035e81c281b7c0df606cb030f99bec05b642d0812010a4c0a77554918ef837ea37f91abc06b2036701be40e1a0d7e0389018e90c728c27046fa31dd0ffc0c4f062b032590f4a85a0030d014080b6c879e4dc2216a4117c06744dc1212010cca09c7029501a280f2484ee424f3d7983ff01738b87205912e2aa309c186c079e4282022f837088ce7433a26e09198e066504e3814a81a5e067d0345034d809dc8af604a3215102c14100518ee863a4386a1c391c3c8d5e035801ac80d7a0dc60378037980e20071506fb02bdcb8800c964627816a25274237d149c85a002db219410b52051c09010b1f03ff170b83e18a446052b014100f4adadb03cf34b3c3c94339d0cec8cc70334033180d280695069f834985ad8040042dca2b9c0a9405554557b05d40a885ae00b850a4e47ff95d5cb4dc84bd04e796e4599460579057703ebc0fb007da07db01f741cac0e5703a601d340ed007ac03d681ef81efc07de47cf23eb90a1805f902ca16fed76c70c2a149c85ba463bb6f910e0c8e0f4384235780d640d66035e81bf40e200e1e06df8b30c0b9a863a431ca1864192c8cae15ff0a77ade396f31149c8c77513316f480c74870d470f235780d6406bd0388036f859860c96512ca297db9ec3ffc186c0799449701410370486460b7485cd437ea35780e1a87fa0b748fff04e3814b00a540a5603c636e6d1abc06c8036701b740e1a063a461396e8c0b9a8dfe4359035f80e242cc30304a293918ee8fff060383259146e061a053ba1e6544ca88be0dc22127894f42939094c060944c7a137809b804d4429aabfe82dd231dd0dfa071002e6a12980c12c2100603906a031d4237d1ffe57572d7216e08b6ec8439023f023f80e340e57439a01cd40e745af81cef08df47ff95d5c08a8047c023e81c640e9a875503ab03ad8b5f01d721ffe57572db516d851c9c074803d503df91f0e0f8f03e616be03e7416e918ee8fff02fe819200c920fb6665d368fea084237d149c8c776bab96bc1b61c850e0288014440a240a26072381d141d8e07a903d801ed00f7207ba07bba14300bf239101c0683d5d125c5b1b0ce606551b64c9aa34200a16e90e0c8e0e4707a35780d6006b2035701b480dda06fd06eb01b281c3c05cd431d299d0175c098f42652213c0824882e02b4216780b6206042f010f5e457386e080c188e0f4359038780c728c5603d02140a0b4d6c5c1ebcbaac1268863982dd21804182e924d0707a1ac81c3c063942f211248527231ddaeae5b03464703fed0a1805f90cfba38790d653e96b5fe5afd439e83a7e9f3438dc1cbd4f9aaeae5af743b681dc40ef085f95ef357572d79217e4204487f06c7d53e64cfc541987ff83ebc0fb007da03ee01f741cac074c03b401eb00f5a07be3a830fff2bab82c78b5baa596176c040642240ad6abab95f6ed6bc16e5526cab5845db5aa7846fb5d5cb59c847e039a01cd40e740e7742cb4c3eabab96b2d0b281feaaeae57a52bab96b0108a8071903aa83ad80eb885f902cb3840abab930d0aeae5aa02bd095d5cb542059403e683dd81fbe0ffb07fd137c1164e05b96bab81f59986c8ae710fe08b98179c2b580c8b85588200305b815ce23bc42a51048e137d5d5d460c29390b74d75704e396a54b50e877107c783fbc0ff2da8d0f210a4e42dd35d5c1c6e0e4e039c039d91c7ecc9f0286017e40b2c1a12624a42a6abab96a0d0ef08596b4f357572d3f216580bf40ffb733957572d3c81f381ff65628986d0a4e42dd231dd0a1805f91c20218400c220f274637a6c58d0943ffcaeae57682d2ba271809c80e7f078301e141e0e078103a001e181dfc875e038f01df41dee0e3e03be03bd80af24c959d8505ba463ba3ffcaeae5a3342fe017f40c900649073381cd40ea8075607b383e380ff00fb643fd23c1d0af25a3f02ca14150b4781f8a149c853908b8acc3ad1c03e990bf0541033e70a4e55f001e45139c5410182d0401452723ffcaeae5a134208838dc0e3a073d073f03b181d8e076503b421db40ee20eee03bc21d790af2092e0283016506e3c85f807673685c82e81daa0b220a4e6bab8139a741416e918ee8fff2bab967710c1a0610030883238191e0738039d01d641d6c07b807cb03fbc0fba8ffb43c3215e4125c050602ca02939b3d285f803eab67c914de2cc3431c267c035ec2939b3d4cebe031c2285c0a140f3f60ed87a6a0ba07e4a853231b90e1a8e1e46af01ac80d7a0e0f1661868489d7c0f2755f007e487ff967100fb007da03ee039581cae074c03a681eb00f5a07be07bf03bf9b38a1d4145731328c15dc0f9e47d728b984112850e163ca5baaeae05792bef166e508a8071a03a281d201d3e575a1d6f3728149d57572cd8a14f01c9e074903d481f08aeb41f36149cd9a5078301e140f020740038f01df41dee0e3e077b0139a76155d5cb3260f7603f8039d80f9c0e7703ae03ddc6c7c4ac70497014183688903d03eb33c2882e81f96149cd8ba2cc3239380e50074a03d503e1c1f1e07bd42fc0c1fd994ac33eb3008439038c8391c1cbc597a0e535978439a01d540f6807e903e932b1c0bf06d1211be85ba463bb635d11fe0510028881448144c07250747023b80c8a0f5742fc16439b2be8b86030081538149c86292c89b63fd14dcb5f608028a4e6ca31649d0a8c4f0a4383238391c1e8d5e035801ac80d5c06d206eb01b980aba8ab6604a81049105c056642b6015b409cc1386149c8a6e0537964b108028546030621c191c1c8e0f4384235780d6006b206b301ab80dfa0dd60373037dc9b66c09515eba2dbd08248ad777a105ba42e6a1bf51abc06f9a185040142dd217350dfa8d5e06bb81b141b5c06e4038301c240e1a1a12031d230f9b1de8a8e02aea1060105e13c60c520a9e031cb63fd57fe387e149c85ba6c79a29b8b1e08b86031482a78b1fe86e546e721ac01acc070a070fb0758200a2ad90ab88a8e1df0235780d5c06f006f30104915ee084e0b190a4e6c6f01398b1da183208c004ad09e3040142dd21c191c1e8d5e035901ab81b9e06fd0373015800b9acdb34d732151a9ac42939b1b285391db186849d6e4293909cc673611be85ba463bb6309166e059d0398023bca83287d0437ca1be91bee85f806af01ac01acc06fd035c837580e115f92149cd8bf6c5d8e979b8fa17e03a38872a6c7d05f86e3d05542c5b81646c59410e40e320e4707270397abad562b10a1c072403a301ea01ebf5d6ab14c873403aa81ed01f1e07e9aeb504004200a237911be8fff2bfc16219081a081e023f01ce4125c05062c4981cb543f822e605738f55ec0542939aff29d1c437ea37f91abc06b2037c81c48b07a853926192301a63bd6065b102875a03dc83e5ec1cc100511be8a4e463bb61290a200511051303a380f54092e02831613809cc0604060ba1c191c1c8d5e035801ab80da40d9e08922138512be088e022681049104c585f1d8d212f936773a02080088de467fa1a050d048cc70667019a0198c0cef0338819d8080c84514237211b5118e8a1e3a3886fd46af01c1a78542939b05457f94e8e21bf51bfc8d5e035901be40e0c07122c1ea14e4e57431dd0b708b6f42d01170852732b1c6c7c1d1c1ac0a14e40a620a6e0d32a6ac99d7c06b2037ca35780e213ad208028a4e42dd231dd14fe054002a081d289cc6ceed029c8b30d9c3806c048b8a1ad0180d3266b02a57ff47cb8c7fc3e04100111bc8fff03dc83d7957c0092e0283087f045cc0ae70dc10822460a6846e42ac233380828066e03388229d0904110aaf5c57f945e7074716c7cce6e0e9d57ab149d08df42dd231dd166e059d039803e1c11de5419437ca1be91bee8d5e0358035980dfa06b906eb01c203a381a120e932227c0ac88ace45478445abab82c78afb485940fe15757261a016e518ecd7572be4a2dfc0b800640073301d540f6805bd031f01fe51e0c85969d1757572be32165073bd5d5caf8685940f9d5757264ab5d5c589257572bd415e84af700b27052723d5ebd5c29390aa857b4428757ab852735ec50f535eaeaeae57aa02ca577787e3a24b80a0d05d209ccd606aeae57a5993f575705e715e910b283ddeaeae4c9f2bd02165073b55e74149c84e6aefb040042dcb5d5c0a7a053e07a78201c0b7807cd47bfa16580f78892e028302ab90d2086914349234991a4e8cc70332833380cd0066a0677819f40ce20676068306d0837087fbe18eed6182bab95dd81eec07d6673387e5863ba747117ce06fd46ff331f01abc06b2037081ba80df2070606bf01ba2abe43ffcaeae0b2f072f81d400ed807b007c301fa00fda0faf47efa15e40b28363e256387470da24293918ec87fe07ff03ffc18bc57254597819040e5c0e5f074f01d401dac076c03d801f041f0c07e647e781fa01fac87ed07d7b39540cc405792b9ba2718139e078042c94c81ab95a2c78aba0d7314272158a03c055cb90bf44c810f010f9f6b14139a03c04d8f86c80547607cfa1e0109c939a208008a4e42dca1ff81ffc0fff2b3ba10140932049a049b038d80e38073c039f01d840ec407640767a3b5c0edc8edf03b803b990ee807750331015e4add0363e256395bd1085c56fe16a6a4088207a075d421a87668527214e4139e1a6543aea1ac8086a06b10373134e83b346d112044103d03aea1d9909c80a0e0da281640395c07694573d686858f1327c0ed2d6d46b6b02c9c149c8766457395b75138d5aba141e56d94272158a03aec31ddad0c55890ebb4c8b42fd4c8a859381d9915ce043402dd231ddad6089c604e3813900a580a56167d83af90eba9b444383238390e108d5e0358035980d7a0dcf037e81c400dc40dd6038101c280e2a0df702b0158d4192c8c07ac6f0a4e6b552273c139c075d45072944967d8283cad0c075d4497018311c1c86b006eb0293918ee87064707235780d600dcf038801b880e2a056002c215a24192c865102928301c51ae05a818fda4809142c0917198f076082dd21680522158c6097c85ec067fa1a050d048cc70667019a019de0d56035486b0833020c67430a9fea8527216e518ec87fe07ff03ffcac168b7f02e0017f00c800e66039a03a9c0eaa077103da03e3c0fd207f647f782ddc0fe287da672a819880af20a0f2b13a2718138e04e4029601e411e0cd6280da22b3ec0e0c8e0e438432b1d1abc06b006b302c78993e06bd06e781bf40e2006e206eb01c080e14071506fb81580164e05ba463bb58bcac6a0c965a800cab42e6c29390b7485a0051b95551986338720b748c77460381808192c85cd42d030f4aae28c77ab0d8d8f8958e1b4445e704088207a0f0643e926d14395c4eae0fc34c9f03f0a24bab06c40f50ab406fd46ff235780d6406ea037401c480ac04e1caaf54174059387d28527216e518ec87fe07ff03ffcab8885c1030681838183c0c7f073781ce40eb0075a03bb01ee41f2e07ee03fc03fd91fce87dc672a819880af255ca05078293909cc55d502002d8f86c8030cf6a3b01f51179c0785449702c980c648d4e4354a1aa9198e06680335033180d040cee0c78b3b504bfc2c789ce2d5d12733ad2aaae782c9dc2042f380bf4292a031927f6c3ea431dd138c04e403c2ae6710bf5562611bc8a4e463b21ff81ffc0fff2a84a1438143c0a1f072301c900e880746076303d3c0f5007ac47af81ec51ece07b643dc018f40cc405792a879569c368ae672149c8c7745e71544cab220f56481ea1bf51bfcb63e46af01ac8993e055a037501c180dd0071202b013870192c84e639b10a4e463ba1550993e07ae4573955e1139e102242fa81bf51bfc8d5e035901b840dd406f90383035f80dd00712166193810192c8c079fe905ba477b21390141c1fee4667019c40d0a06a40da29554d0e0c8e0e4707a1c211abc06b00359035980d7a0dcf037e81c400dc40dd60382837dc0ac055482aac21754aa6a159a0b748c7742e6ad4510b4129faaa8686fd46ff235780d6406ea038201ba00e240560060b216e918ee8bbe05fba1756543416e90ffc0fff060b22ef80b9a85ce02ea8301c17fe552903c4354ccaa36887e049708a78527231dd0dd48dd746af035980e200716064b228de743431dd133c84d0449f021f80f2ad51b43752375d1abc0d66038801c586e4e325a18ee856842b3216800ac08c964374a359871342c786c7c103d02c80f568217154309c5eb40a08680f5642fd2d028200229390b7287fe07ff03ffca8de853c029e814f80e4c0e4f074781d240eca07a903df21f080f888f8e03e4a3e58100e040402de02df80cc405792a5a22c78a9cca95844e78b68d0bf4b6765b348a4e42aa024b8141e54d91ac0a2718139e09ce03be21e290bd952b6179c0aae434821a451a4c8d274663819940cd0066a06ab019f40cec06a906830660408dc8c676a6101df109c8097f6a56d47b8811217d40dfa8dfe46af01ac80dc206ea037c81c501afc06e803890b30e6ffcd8f8958e54732a3b01df109c80a0ea9370aae434821a491a4ecc974663833380cd40cef033f01a181aac067103470341835841981264418f18497151e9164c05ec055721a410d22869246932349d992e8cc70332833380cd0066a0677819f80d0c0d56033e819c40d1c06760354834183302046e4c78a25fd18cecc8802760947aa1c07bc85b7a16e10b535052149c89cf08112f79821a0219c0f78d3310ef90400446f229390ffc0ffe07ff9506908a80455022b01c680e7a074503a401d311d3e075243aa03ab90eb2066202bc95155991884342a0f8e96aa1ba1390141c543d2a27aeb8aa264d8f8958e5438074b217b008d885b94673a19d919dca91f4663819a00cd40d3f06ab01a080d554f92163c363e2563950e00b203a5a207a6d12149c8e7f44e7824b8141e08d64673a33b9198e066a069f835580d5419812a12a2c78164c53311d2d0a4e6a0f228580e84d41f24b58e968593d331aa0d83a590bf4e02a331f3b0e141f505611be8c77459b816702da4164aa05416800b4208df67420c77846fa1c190e10d04846af0359a8e0c100111bc8a4e43ff03ff81ffe53ca421c810e810ec0719071b8391c1c9c0e56472f01cc51cce0736439c139540cc4057929f101ca5125c4e0b4573811490ce086714663833381a7e0d56035447fa9b1f040896a6c66049dba25fa164e4ac729988d8f80e3c903d0272068481c7ecc3042dca19c10ce28cc70667034fc1aac0681035406b35334e198104bf21774633429390ffc0ffe07ff93c14a36e538d03f903f990fe80732075303b780f6407c507e701f650fc0d3a742bc13f908d5a475267faa13900e20871243c1235780d640706035881831272205388ebf040147ff01f45a66689c604e3813900a58052d078fa1e0992f2481f2410122f09fea871043893202c1abc06b2020921b201bfc04a5081104ca8527231dd0ffc0fff29aba29980a70053a033101978197e0ff7073703abc1dce0f6e03e503f5c1fdc0fb747e3232590e2087114389238991abc06b00359035980d900da6036d01ac40daa0dfe036694d741f4ed34744e3813900a58079243c232da40ffc506ba6234ca3288d81ff8a692d0679f4740956fbd07fe07ff94b8c1fee0e6e075783b9c1edc07ca07eb83fb81f6e8fc6699c81e1109c94d160ffc53331f4f092e1a9a811b508dcd0cc4cd3a1a851a8c8cce0335019e00cd33ea6a23607fe299883e9da66689c6a66522e796cf092ea65d4ca31b1f1419e837429390ffc0ae722b52271c0f24d3264284d311846f21ff8a60c4b6925b3a663d1a7e86a169770331c199c07a54673819e008da846e696781e79816808b729880474a97807a5820023ffc089408c7020323319198e066c033801108229429390ffc05321661a1af50d7c8d7e46bfa35780d6006b206b301b201b4c06da035881b541bfc06cd297801e9596d341aea5dc198f96cf0d3f4350a3519198e0cce03350339c0cf006690236b4b5423743ffca58607d807db01f741cae074d03b401eb41efc0fae696322f38a4734b46080088de42320119a64c43ffc40203e7a149c84a4028c02939096a052204c7a29dd9c4c1b2a1ffe4b6710280f9e8527216e918ee8579292b14a09097a09cf2955a17240b940648032481cd40eac4cba4383235780d5c06bd166193f39272250869af30a4e42dd34a85172c0b97039d03ad8a15e855402fd5243a94fb2d9e93254a6da5384b670fa105faa3f30a4e6944217e8a5128725076381ea875848a6f050b01e59125c0b272860816e10b3c48270f8614cda5a330cfa5b381ca81eae0ece03de92d3660b52d9c11be85ba463bb4960a4cc85fd05ff019200c92073503ab06d14997487064384235781acc5086035e81b481bee50485661816e10b42048044932b44a932024ba9304237d08f8047d28b28e97a92b81df41c7c075e077b81e049f86cb4e968551620f0d04e4a19905ba463ba2f38a4608b9605cb819180e740eb603f23491c0f0c892e0272017b1bd8c2939139e523903eab4299164e09c7029603c9d3424b80c4537828586f063cfe331e8d3f4350a351945cc8cc70667019a80a593eba149c85ba463bb4769097a09cf2906a17240b9405fd05ff01cd40eac07e24cf9adef0734087064707214c014ce0d5e035801ab80da40d9e290783e99495289c703c8a26fd09801352164e13919af30a4e68f9b47e4a3f48725074703b1c0f543ac24537828580a12079643d0224b8164e50c102dc2167972d52d197bcc237d18ee8b3702ce01cc00ea32e26149cd1e51ac0a1cc00ea20f8707dfa1f419db2998f65cd829bc45cc89c7340308df463ba1440144c0725074703b1c0f540f5e47abae441173d4740337851d228ea217b01eaedc8e9cee8ef796850fa642f60f07846fa31dda37c8648032481cd40eac19f35bde01c190e108b2706af035989f9a86bd06fb932c42dc546f1a3701e06a374d1b81def51b825a14e77a85199a78200a237d149c87fe07ff03ffc0ad2519642070207808fc08fe072ba1cc90e6a0e6e439d011e4a0e4066228ce838f909c8092e2866217b2866c2939139e2e7528cc21812602c31dd6138b9de149c87fe07ff03ffca30407d803eca3ed81f6e87dd03a681da00f5a0f7e0577019883a828b2707ff944707cf4237d149c87fe07ff141c8a2c2847c023e83a990eac0eaf475b01988a2da0e9765b3a2939179c05ec1ac0a273c3a041550a2ca8bce28b381d0109c94336149c89cfa2830a4e68a101d0109c92ade08028a4e42dd21ff81ffc5137453f815040f540f8703e2a1f200f9487cc0331145010aa8514303bea1390a19a4eeb283303c59139c0b27256393bb49cfccc7897c90a4e44e7ca9f8593af79852721ef5a27089cf25f0139f95986904f22e319ba96cf0a4e43ff03ff8a2468ec703b683b790ee40ee7477701988a25251252892075e82aa02c9c9f8684e49edb4c001d9d4f561d9d07fe2842b445c1fee0f6e07eb9446e820c24ba80041ff8164e0fa768524f9d846fa293918ee86622875a2cdc0b38059d032501fa81fbc50f342aa143d8a1fc0f1e688181e05139e05fa70e90a4e683333bad179c04e670e93853481ea1bf51abc06ea037c815910ab416d2138c04e425cf878183e832d9d149c8bce0cde2273c754e8a6f561d08df463bb42e10a200a2603da81ee8a17850d507abb3d58149c8ef744e792d9d179c198f5d61234fd142c0cc72844879682aa1433d138c04e41c88217e877bd43209edb39de9ed6669e9dd635352465128304bf42939139e05fa1c0ca29bca1820b4f16df06f946fb235780d6406fd9f470b2707abb2f809eac3bde18eed0994323142b8a15e8b27a0a94fa56740a1ac837a52d9c3eac2f38a14a855405939414c34240f2744e3824b9bd8c1f55331e8d3f4350a3519198e0cce03350339c0cf006690d614fab852734105993e9b4528438e691a10c8b2707d3217b0331e8f07469fa2858198e079d4673824b8dc242f38164f3f3a149c87fe07ff01fc81fcc87f403d903f38a0e88bce283ca14ea778c3ff89de28c0e1f23afc9278351ab40c093fe60ffc0ffe02ba815d87f353e8d0d640d7e5a9d04b5276831a6d86b613aa999e16ea080088de43ff03ff81ffe1ae34d6d03338358406710697015d0114c88a7422001104080c888f08e94f0a446fa1c190e10d04846af0359816ac06bd06fb812015986671e0e0c870846af035980d7a0df716618b6f852721ff81ffc4fed44e30271c09c8052c281823fb90fe48f07433102d3c9f9a8bce02fd4fce8200a237d149c8c7743ff03ff89ffe0fe643c221e49169e500c4533014d814ec065e065f93278192c87104388a1c491abc06b0035901b380df20d870358816d50b42048042270249d08d21486082505ba43ff13e95988a363e035913bd80b9ad00145e702fbe7ce41ffa7dc53ed65b3c3ff89f860782430213fd02044060a4383235780e203e47940f06fd46ff235780d64070603890f91c60b41ff81ffc4fe245a781fc81fccc7a945e713c19149ccf2f207b0a4e42dd231dd0ffc0ffe27e5a17f40bfc0fee43f9219889f9a8bce27e72153415be86ed4a3f23578125e6aae96ce3e9a33e6b7bc9db50ffe27b9212f49f82cfc323d4a2f380bf53c1a149c8662967307fe07ff03f999f36363e049713e809f4a86b227d183e9d9f3a998f469fa1a851a8c8cc70667019a819ce06780334811b908da8400446f2117008bce21a1afc2cc3996d06b1037304e466d9c16e9179c4ccf03ff12d9c7d3c237d149c8c7743ff014e00a740a76032f032fc993c0c96438821c491abc06b2036401b900df206b102daa16840900891727bfa2f389eaacb6705f30fa7846f21ff84ce00fa7449712d9d331e8d3f4350a331c199c0ce7033c388483ff13ce00f08cf5842aa13dac334f2ade11bc87fe07ff03ffc1a7e86a14663833380ce00ce7034b019e00ae81ac204532229d08dc846d424140c583ff03e9d0bd92d9e11be8a4e463ba1ff814ec065e065f92d9c993c0c9647d3a1c410e22871242a6835780d6006b2037c8379c0e1806f102daa168415ee04806740a2c5908d418ba149c85ba47ff13c4c9e36cf2a03c12f3680b9a8dfe435901c487c8e04e6940f0a4e42dd21988958e363e02e6a15440c020bbf278fa14e460b469950d6406f1037a1b3c8527216e98f52866225638d8f80b9a86010c110a4e678722f388f5286626e3f0a4e6784a1988958e43b2149d0ffe23d4a17d096ce1f460ffc0ffe07ff810b89c7c07f207f321fd00e640ea6076f01ec80f8a0fce23f707d984b70181824a05f4a109e082e08710a4e42731281d3ea01c420dd49980958905b94663219990cd28cc70667019a819fe0d4e03560351812fc998106332319d0bba35510b8524e20e110fff03f501f610af24ecb7341046d423722118104e101a096a098e4264a129098ff2b1611be8c7765f9b2f80166e059c03b692f2c2da41641a81539dc619eb63e0e8e0f0e846fa1c351c3c8d5e035901af41bec0b6f42dc22d58cef416e90c749a5215cf06a5151906c0615ce21fc02c801561155e854a054b8100111bc8fff02a201019198c86664667a331c199c06680336019c00cf80cff034d019e00d32097f4d6102bd8114ec16e02212251d117e0484030c0581a72c07d2867fa1a05198e0cce43ef05a02a6309660b8504804cf2ccb083024c7082a6cb1b83c4a127826a410050b748a7f02a0015040e504e630f81074003c301df41dee0e3e03c04b39830681d68993e3f1e56b0a4c2169e0b6f4c4ba61ed0c526d460b2132060ad20ae710fe08b99967431dd356486f9437d235780d6006ed0388037589c382b9e22e50b1e14621327c3f0c29390ffc0fff0217138f90bf8073403aa81ed00fd207f647f781f690cc4057905273322510ce0f0644e7817e859f60b2750d90a4e4433937b89bde4e2a099a938ac49484e2d6646b38c10cc44e1927054e2f83ff14ee85272273e71643ffcdb4c15e56ccc10d0394c2f38991a87fe271294ee83590dbe852723ffc0cc405f002fa817e49c3a857936d32bfd9c3705a00ac94e1912524e18821a0fa6a70b210d039543ffc36d2acf202dd21735266a4e0a1b1f22c78086807299c134c9f0e5904341eaf0400421a01f501f3e4deb0fad05a0253f2305916dc856e0ac10c76463ba309c0c2a2ce342d0129f90ca0a8cf0ac108df4527231dd16ae065925b40480a64f87e5821a0e9782aa1328c164f379e0862085e050792aa0203429390b748c7743ff03ffc9a4c4dc7429c014e80cc40cbf032f03fdc1cdc0eaf077383db80f940fd707f703edd0f088c96438821c491abc06b2036401b900d620dfe2667a67082dd21ff81ffe4d3826d903fdc1cdc0ee707b701f281fae0fee07dba1e116c7c1a65435901ac40dcc4ccf265485ba852723ffc9b324da807db01f740f5a0efe44e7817e8dcdc29399b2a8725076381ea80f6a07ba077ba273c0bf4197246af01ab80dfa25aa9a750a4e43c0a273c0bf4ac3a0b74cd4a26c6a1f200f980b8f16acad8f8826c29390b74cd7926aba2e5c0c1a073803f681e19139e05fa12daa29390a00050c050b03fed1e7e861802c92d278527216e918ee85ca05ff02e1c1e0e89cf02fd132e932d2197247072383d0e10b80c46af01ac00d640d660533828580d5c06c606cf01b981bee25af02aea16e109908a8e0563813584af429390b74cd465b1f0699514dc06b2035881b989a748e3702e4041356ccc293908720e3e44e7ccc98200a16e96c7c1a65435901ac40d9406e6269d224dc0b90104d328d05ba481ecca98200a237d149c87fe07ff8207c082008af022c811f008fa074d43ab03abd1d6c074044e7817e96be4237d149c87fe07ff829d814de0539268aa11f008fa071903a6a1d581d5e8eb603a0217e96ccc16e90ffc0fff267e81f601f6c0fb743ee8395c0ed007ad07bf03bf937829d1606bf24e3d4b54196903590b6040aba84ca46ff384783ff133d10f540f8703e401f290f98077d42fd2d5983ff1338099de073607ebccda846fb33ad087208fe999308df463bb3389166e059c03b681e050b6885fa6ea14ccd471bccc583ff01c941d8e0f6e477ba17e9c06c16e90ffc4ccd07fb839b81dce0fee03c22b30d6c7c375745f782f982e6d3324998a875e42fd196d839a81ce81c7c85fa5ae12cc3435ea35f91abc06b20383037f899744cb743c3217e9babc16e918ee85fd182d103d59f708df46bf037d80b708b6f42d0a8f8864b21af50b5063b2149c87fe0330819883fe415754df6dc920be205f60b9b06e6429c9a6683ff03ffc0af40aef1f6f1b45991d0c774360264f10d6805a007138c96a071040683482e6a069341650787423791ffc0fff02c122bfd120c2cfe0c0930ca0868b26210ce39fe10ce1d7608681d9a08681f4a990604b44cc6228fc09b2614a0c4409ee98330c764320cc7e89f485ba87efa2839b5641c495cec86b206ff1d1ca6358e278200a31dd081c0439038d13059975474729872cc4603bc048fc98d32fc20d6806c059874c5a05a792ff898b6099708b7031dd0d7a0710064b230590e108d6606fb9aa188b70d97846fa293918ee8c16438321c211abc0d66035e81bb40e200df7262392ff825ee0c96424021498694a63be16ad30be9866305a0da48da646af01ac00df206be16619ab2821c81c681cee8e3e42fccc16860bb2b1d0b280e76075bcc1682ca0eb782ca4ac785a7cc1585d7065084971959846fa29390b748c16438323839958e8d5e0358016c816be06bd0361036780dc40dd602402f5e508880a3602eb04ea0aa6c31d90d1c06ac325f2da36b034c03455f12ff822dc0c77437681c401c5c0c96452723059958ecbc465df21498694a196a0802840e22d54bfc4833245b8376c38dc0e7b2fce0b404bc4182d0c7765fa830590e0ccbc446af01680c48431dd190d2fc6097a4be096734bef25638c16860b21c190e108d5e06b301af40dda0df7056fae5b8161e63be18ee8564460b21680cb9c2939139e4b9b42b492f650f540f8796d508df4527231dd97908b3702ce016740e60075103b692f2514de2b0e45b72408937a81be6971ee69297664bba476382d3e5d1c1c190e108d5e06b301af41bef2eee11be85a108b8848096618b6e846fb2ed908f40b4f97393519481127d4037ec100511be8c774207011f808f23519573a840890dfa8dfe46af01ac80dd40712086f4b538200a16e909381050251908df43b6823d80c085f4a11be8c7765c292da9166e059c02ce81cc00ea2076d07c392e250bea1022437ea35780dc206ea94fd0a4e5ccda183114de47e611be8c77428801448144c0725074703b1c0f540f5e4527292a5138e052c052b0e4410f128bce08113209c0dfa9b840237235780f2c845a06d74b549a8ca2f3a5b3c146453bc100111bc892e050792aa0904e046d42372117808b8040644238231c08e88cef5a452331c15fc0690155d0a1662450401446fa21dc087c2b3a146e194296808a4e44e7840891bfc86b203890283e55ec2939968489cf0593b581877fb2cfc164e1dfa0aa80ae71c202271843f822e66587363e256392cb90e208e2746af01ad00df206c016618ad90cf2c293995884b041b8f229390b74cb2042e401d79209a89cf060b2cedc8ad41daa149c903d081101df909cd2c6a169e162a0b748c77460b22ef80b9a85d5258623018192c85a002b2215b82da42cc39617456a1dff05b842b221be51abc0dcf02b0215a4827416e9138c09c7029682958619e8bce060b32be8177c4136149c85ba463ba3059177c4ae1257623afd180e0c9642d0028dc0b709bfa95990a4e42dd231dd204405cd43bca1750180e0c9642d0028dcdf84293918ee85351661a1af51afe8d5e06b301b380e2806e9256604088209c8604060382b9c164c0560064b216824bfc10050b748937024e8135075fc1c195a02408209d413f60dd48dd646af01ac00d7a06fa16619019a54f21ef5953e077d427201648904e48ca04bf32aa0941885b9424a86b0952549916033c21774199c371c434c0af68663219990cd28cc70667019a81a9c06ac06a347f982fd37fba54521390950e0c775c2021df9204485f5037ea37f91abc06b2037081ba80e0c06e8060b21580180e10de94fd4a4b42c912a11164ed9020ac885a0356b05ba5c2022ef8904e48ca04974a7da51284018527231dd08dc88be03cc329b8209a8dfe4359035f859860c07064b216800a3529a20b7284bd04bf26f61941885ce94a708df452721df9209a85f5050b01bf51bfc8d5e035901b040dba06e1037501be41afc06e8053ba2db90ac0092672f506694c83a19a80bba0d460b85058a458ba10b0553c164a524c16a02c5410050b748c77460b21c191c1c870846af01ac01acc06ba035e8365c0da40dcf037e838b80dc40dd606fb8b30c0ac0101945938e10120444827246501df912fcca1c0dec22efc94440c9642d001591159c88370a9108df4527231dd190c3357097bb200846fa29390b748c7742ea815910b4005a105af8325909008526032d230fc525419070200211b908da845e0423040682dca3ff80fe20fe7039881d480edc07b103e201f140fcc442f03fab1fb8141e059224d911ea5179c49dc03c13279079b43fd364139232891f8097e44bfa1f810bba049e24b22a4a808b411ba0b728ffe02bc015d88d1487d143f022dd94a8c3ff8204485fa037ea1bf91bfe870043e8a24b88ad40d5e0358035980d68471e03f021b200dea0de703790359c904048bc24d9826390800840147ff02bdc165c48270237211b53708045e046301e71129c0412441f8154a414c130a4b443ff8138e04e40296014b41e3e878264b501f4592f2468d640c9207c90400bce081121bf51bfc8d5e035901b380dba06ea038301c500dd0499142bb01f811ffc4964641381292060c293918ee8ffe23fc230590a6a0c070302032590fc0856005738161092fe859e24b22533409481e720ac8865045430309c0ab0993218cf0a4e47ff01424142c07a443ce2ebfd19ce8cee4663819a81a7e0d5603550663e34bc17e892771a361ffc492803f021648149c8ffe24a911ea5179c48270497115a808dc846d43e8a117008bc08be02bc0ebec0f38bbbf91c90ffe0272014b00a5a078247ff124ec8d1ac81f245e02f382044c827037ea11b908da8d5e022e011780d903afb04c7212d43d2429390b728ffe050b014240f3887a4430c0ebfd19ce8cee6413a331c0cd40d2f069f81aa80c62c6e72e8f08df452723ff80aec48fe42c912411138e04e40296014b41e3e87824302028580a120c1643ce21e910e0c8e0e430c0ebfd1abc06b0067721af41b3c066a1ebc81aa809008631448b818880c48cc7a8f528bce2480224ba38f43ff891f81e0a8d1a8bce91c90a4e42dd23ff891943cda04bf2ff4d12be096603d2218100a440c164383238391abc06b0035701af41b2e06d2037e836788bf217361ffc092e02c91209c08dc846d422e0117875f607a4646503ff891aa84e4246187828200216e51ffc48c303c12f3687fa6897e44b381774320e101a19fe86824663819a01a7e0d560354c7f9a40f84089917806fd46af01b20096a263a1ffc139103e8a2c989168489644631209c236c100108028ffe05e70663d8f52c68d469fa3519138e3e474663819a81e3e87104673819a41abc06c8244d210600948041243ce220fc8168101a0802c86344c7a221cc224100590aa0412441301060105c0419243191a35204485f5026201bf50dfc8dfe46af01ac00d6406ce06d701ba80e1206da03890293918ee8ffe2413811b93708046d422e01e7175f607a4643283c7d138e456a03f0215d890ce04f5452f814686a2c862c192d0c775f94061c8527214604d7429391ffc05361f23a1c410e248d5e035901b381bfc102223d4a271c135c3c7e08028a4e42dd23ff8107e084f0213010a090748a661f23a1c410e22871246af01ac00d6406c806d3037f8204447a944c7a271c1e3e84e2425319d2820031a35204486fd437f237fd1abc06b006b301bd41bce06f2059702bdc904e046e422f010196f86163219ce8cee4663819a81a7e0d56035547f9822d48118358a359d0d6406b4038901c02409c35f90d8086b2035a037f81c4e10221f23c68d87ff12039272320321ffc4804240187d1838821c491abc06b20364037f8204495920bf51d7e164c046e4673a33b9198e066a069f835580d54198f0cc0b5028527231dd1ffc09c7078fa3059180e0c96451b913d853bc10b8141e04004527216e50b748ffe23dc11ab48f5289c7027203c7d0f04c7c44cbf81f450af0475f429c028580c18879c4383238390862085e02c9035780d600406437e81c080cd2866a06a30b49d184e0c2f1683817090bb417368f72468d62958f91d0e20c69506af01b200e0c04c9634804ca821a479e87ff110951ffc05fa03e8b1081198c86664334a331c199c066a06a701ab01a8d1a1a8d5a4752421711e2008680ffe03e8b1e808ebf10961ffc442542002293918ec8ffe025e828580a12079c43d2216480862085e0203233190ccc8cc70667035380d583b39032121859693c1001149c85b9463b21ff81ffc197f03e8b1d580f04c75f450b014240f3887a44497016480862085e0203233190cc88666466381994199c068d06a38345c0d5819811693a30bc0c2c0c5f02f7219090bb80a3e027c2275c52f51a357c8e87104389235780d6406c80358837fa3aa4669d32ee6a660802c6b40b75092e052723ff88dc48538029811a241ffc470c23a281f450b24471e8d63059007ff11c780f04bcda1f0b2ad600fc0860c4383238398c888d5e035801ab80d7a0d970369036788e5c18f144af818122fcc29391ffc0cff43412331c0cd00d3f06ab01aa433020c6746332311c5a8007a44284079c8527231d91ffc0a16028481e710f48c6aa5d7fa14a4147c0ce746772331c0cd40d56035508188321429391ffc46fe42f60663d0f048d3f450b01424198e079c43d22339c164cebfe149c85b947ff01f450b2446b1450b014240f3887a45d7fa339d19dc8cc70335034bc1a7e0d560355066048dce05c245db992c82dcad479173e0624057b2925a346a32d87c8e87104389235780d6406c8038301ac41bfc46cf636811b4c0b251aea1ffc198f517346be87ff469482dca3ff80b2446bf4573015e00aec07d143f028b9843f81fdb15ac0156118ce85d20b8546bd8d7546bb0fc10ffe22c1a1810305410050b748ffe03e8b1ac52722110c425b05e0c26543ff80f04bcda2059bfce8527214e814dd1a3618ecbaff4673a19d519dc8cc70667019a81aac068e03550660476720a5e428a86428200a1325754c39b509f90c6756a00c6687ff243f82bc015d80fa2a2e70fc105ba4253065d43054293909cc45698d0b0ffe8ce9057802bb1160c3e8c16416a4416e91ffc09af22f681e09141c466e43572359d1abc06b4038301c008b1c8ffe02e7018310af0057603e8a1f81086a05ec8bdf05ba47ff119200fa285780cb491941170c0546030621c191c1c8e0f46af01ac00d640dcf06eb01b988cb2086785750401458f01575812a2bd74209220b80acc854d0ac105ba430621c191abc06fd02e6a18085402ef7a086a05ec2319916190b748ffe0383238391abc06b0037e836780b9a85da1df622b980aec07e051730827545c90f4a080288df42dca16e91ffc0b8602e7117bc0fc085760302065a48b88060c4383238391abc06b0035e8363c1b2e06d206cf037580e0445f944af863c519fe868146638333819bc0cef069f819c4358405c262fe8265c09c2888e02270113408a284804209212f110fc0a8f02b422d18121c048a59cb05ba5ece21760164d0212080288df4928026fd09c4848044cba11347af28956082505b9517345a3846fa29390b748ffe22d1210b88b6a139103e8a24b8141e456a03f0215d80c08196909268305d0e0c8e0e4384235780d600d66035e8365c0dfa0dd606df91709170c446e04cb9171009c289bf42270120121e4890e02450a7785272297df9cc1005149c85ba42e6a1768765c096e1d53111b8766e841244cb814c92aa416e91ffc06ae46b3a40451abc06b402bc015d80e0c070003e8a1f8145cc198f22c7216e50b9c39ae0b850ffe22cd21ab920228d5e02bc01c188b0c1f460b748ffe22bf916080fa2c58d436421b291abc06b2037e8383c861417360b7484c944b7017350dfa8d5e038303ff80c18857622b507e082dd215e032d2b3e6080285ba45c3115d40c128e0f435901b280992c42a09950ffe0603818100fc0c56d22b501f450af0fe0a1ffc443603e8a10d1254c237d149c85ba463ba3ff8138e04e40296029581e3e8782621b01f4588dc8576224a114908a5605cd4253013290d9086c94365236591abc06b00359035980d7a06d4036c81bc01bcc0e170388036780e040dbe0707837b87af2060942402301c0a480c96451b81351135c8a77426e02b18123c091f02eca30dc09d40af70597013f00c5c2c5e080286fd4380235780d6806c806b3c29e8200a29390b748c7747ff010b8897006094603913c40b9a86fd437f237f91bfe870046af01ac00d640d66035a01b380e120714117921b681afc0712036b0359c164c04a4025281304192c879c427501049146e084e227b013f00f48b8ec030f0ceec3284237d149c8524026e86a682404129889da86ae46af22f28200a237d149c8c775179235780d7a0dcf0378037980e200560064b228dc735a44c804c7a1b250d948d96435801ac81acc0d9e06df037b87af209ae453ba1201110e091e048f8104908500af705970b168200a31dd109e04dc020921351151e088706cfa1b450d6406b4070301bb00bb2864e159f0401446fa29390b748c774383238391c1e8d5e035801ac80d5c06bd06e781bf41b3c0dd6038101b280ac005cd42530f5e4131e848044278149008248a8f044381765159eb39f44d72193809b910de080288df4527216e918ee8b860301025b88614870647072383d1abc06b0035901ab80d7a06d206e781c400dc40dd60365015800992898f5d5301049084c04e04271226980a4a0524064b21201168c0548159f04014527216e920221969030621c191c1c870846af01ac01acc06bd036901bf41b3c0dd60381036fc889c85da05c30ecb80c04096e0264aea98085c04125d9ba10980a64138a080288df4527216e918ee85cd42530132947b0bd7904c7a10b80c08048044278149008248a8f0443815a10bb289ae4327014d518fc10050af023c74808865a4094a13914acb0a4e4330110751ffc4429487d04a885390ffe02bc017e0884808670f050a4e42dd2273c0a190ada080088660218040687ff10ec5179c0bde02fc074710bf207d1437ea1bf91bfc878246af01ac00d6404e4036701ba80e0c0da60374024b887b49b45052723ff887c0c3f04573015d8181e07e05173014880a0c30534667019c441c288a6466322238198e04e2467fbb3a87ff0141887d81cae0fc10569057388b9843f80a96104ea15800aac8cce0543019c477a2229e0a0c0ffe21e901f810aec05917c2d0ffe03d221404877c1b4521e901f810aec72ba0b728ffe057388b98413a85c24667019c40cf020e14453a6d08198c887e078fa331c19fe097f424f09d544d7429391ffc096604bf233fd0d028cc706670331841c207e042bb01398e57429391ffc430742800295814ae430c44e790c540fa2c33b4573015d80fc09b821173087f086a4432c4200a237d149c85b942dd231dd1ffc050403ce30da00b9a85da03150ecb8097005c261bc0850941be43714386a1c39754c24080300035780d600c96435701af40db20715030d01941168c0412424022919c4142c7882ea8549030110c290bccbbfb0e0d040150a12837c0e1abaa606af01ab81c0e3a54082506fd437f237f90e008d5e035801ac80d6806c806d301b301ace195b4200a29390a4404b504c7aea980948041244cba55482dca3ff80b9c05c2454b014080a0807a443ce212d4129e0c3604c7a1b251b2c86b006b301c081c3e05d950a122a18163c15561ffc10110cb490cb90c188e0f4359038780a0407a4428201e71186cf79a1ffc432b028107a48200a3ff8862c862a025c0263d754c04c94306210490e0c8e0f4427035780d640504036c838780f3889fe44ef0c6f933f05ba87ff015e02022196909c8814080a0807a44cad879c87ff014183c14293909cc06020c1304014527216e918ee8ffe049710acc0fa28578216a229b80a60050c03c1213900c18870647072383d1abc06b0035901ab81b9e06fd0388037580e0406e6216ba2e180a8c42ba458f0af5d812a055d420921060105c05d942b3218d40c320560456b83259180c63be0b7485cd43013bde852723ff8857207824272013980b74c2c745c30f36977bc8b1e0cb41a2982dd231dd5cec060c43832383d1abc06b2037e838780b9ac2ba458f4112a059bfd38527216e9139e10110cb48e7d567cc29391ffc055420f422718138e04e4029503c7d0f04850c214f90a8e0adc1c1947b08d5e82490ffe0573015d885361f82113f0a660994acfc099304b60825089f2145a180812dc060943832383d1abc06b20703835bc0d9404c95d53010e10c52e952080085b942dd308e1163c426402e6a1738094c421021372339d0cec8cc70334033180d280695069f834985ad805c2454b01555155e8bb6056b211200a88101a1ffc046e4236a22f808bc045c03ce2ebec186c3de60f4904014527231dd1ffc06fd46ff21c011abc06b2035a01c180e28071206b381825180e22f2464b21278094a04a4051b810490f38883f0dc22100119ce8674466381994198c0d2f0345034d8080c845d02772309c0ca0859e02c20151015ec16020b748ffe20fe2339d0ce886764663819940cd00d3f033e81a281a4c421e02e6a1bf51abc07060386818250c74a2f2461381278094826400f3905b947ff01738094c05c2454b108400c748c27061b01e710b2208be18f705558527231dd0e1a870e470f2387d1abc06b00359035980e200d9e0707836580c12898f460381370192c8a3709a90a4e42dd231dd82d005cd4253106b80c12a4080603832590c320a37031d21c390d600d9e0381026b9158c17661ffc418903c13069c368a4172052723ff883aa850a050b81e910f389b84433b2ebe50cd005e904b31f0687ff1074882e81f820b748569030621c191c1e8d5e035901ab80dfa0e1e02e6b04710800840142dd23ff8163c3fd342f490439175c0a8f0637a1049107e0c5603d22259812fc8cff43412331c0cd00cc6033b0d988203431dd0e0c8e0f46af01ac80e21044e0c32325a0b7485da05c301808368a0ffe1d970efb115cc057603f028b9860a6abe01044833381e3e86711070a229d198c8609443f0331c1c1c8cff0358025fd1b3c049e135d0a4e47ff0273c0a1841730cb48404482e807e060be867305ced055e0c020c174383235781c0e05510314825b82f34a3a82dcc2b9e0b7c3ff815cc057603f026e0a0b4c33190ccc8cc70667019c13aec1645a85c31dd1ffc06fd46ff235780d64070d0389018e50c748c4f064b2186a060c65a433982e7608088100511be8a4e42dd231dd0c1887064707235780d6006fd06eb01be00e0405cd609d0263d0994884f020922a3c105c05d942b421864192c8b474487012288574100108028ffe024f012980950094f078fa10490f38883f0dc2222f819ce8674466381994198c0cd60203211000a88105a0dfa48223242844803382331c0d28069516b60ad682dd231dd368a2e76133e817350c188e0f4359038780c72863a430c8313c64b5042812fcc0f05d9a8cff8200a29391ffc095f04b301e910a4404e60302018310e0c8e0e46af01ac00d5c0d970369036781bac06f80381026fd09c4899742269024c2094293912fc8cff4340a1a09198e0cce03340331819bc0cef0338819d809cd0386116c11d208008401446f23ff80c1887064707235780d6006ae06cf037580df00702206003c7d818605d960622255c0824883f02032110008a2846e4236a22d8091811d21ffd03061ffc0c360dc2079c82002100581260412441f810191ffc09af03020f6710954079c422e846e8200a29390b748ffe02aa1014c1e3e89ce203c018310e0c8e0e4707a35780d6006b2035701bf41b3c0dd6037c01c080dcc05cd42a3102340feac0930209216540802be2857af09560443817657af20568430c8b4782dca17a08108097e44bfa177412ce292a148fc082867fad46e031c1001093c05d94613818c91a9c8cc7066301019104e11ba149c85ba47ff032d80cc03e4743faa1c410e24bf2442f4035780d64070106ff017350a8c406304bfa12780c08fa7218ec8ffe067fa1a09198e066806ab01aa418cc8c6743100309c0c8485d9430b012a83ce4237d149c85ba47ff01330125c09af0273100ad0cc00a66065f0f91d0fea87104388a1c491c4c9ae346af01ac00d640d66066701ba81bde0da606ff01b340dd20671069701735132e05461bb7815800acc856442448b4782dd231d91ffc2e76030621c191c1c8e0f46af01ac00d6406ae06cb81b481b9e06fd06eb01be00e0406e604cb817350a8c3ff11ffb8ff65198e0d07069f83558132c3ff803faa6b8d334e19810667025f90d0a0682433401aa418cc8c6743100309c0c8485d9451701930093c267a7fbcffbe149c8ffe04af82598137e85220f490c0703023f828200210057fb284be466381a050d048cc60667019a00cec059515eba15750850041244131b3287ff01278127c05d9461b079c8338033fc0d2c3f38025f212782ecc29391ffc3e1603e8a139818ec8c7747ff0fc9c1e3ebf6943020301c0fc0bfab1fc122f38207a85f80f32837f90fea86b20d71a1c48199c0c9643560325c330206424633a31996a6a371c56a2218840d448af64334069982002237d149c85b942dd23ff8113e06601f23a1fd50e208712471326b2035c68d5e03590359835840cce035c01ba81bfc06e90338817350ac005ce02a3015990ac885c2443f012241a8c84514222a19a808900826033484068200a237d0b748c77444f8b9d80c188c964383238391abc06b006e781bf40d72070202b00173535ccb7b242a3012240c9c0445441b05d982dca16e97e483e47060b21c191c1c8e0f46af01ac00d640d9703690373c0dfa0dd6037c01c080d94099702e6a40f40b9c054602e1234fd0d428cc70667019c019fe069606a3819e035840a4e43ff0fce00bb2849e04bfa12f90bda895f062f026fd14be053002993a14846fa31dd7e6005600d732dec90912064e168f0a4e463ba15a46ede9a6c4292821f8192c864e0ad13ecf1f8eaf91d0e20871246af01ac80e0c0dfe081e860a846fa29390b7285ba463ba30590e0c8e0e4707a35780d6006b2035701af41b0c0d8f03690373c0dda06fd0388038b81b3c0dd6037301735207a05ce02a3017091a7e86a14663833380ce00cff033c06b087db83d790240214907dca09ae42b3214d4146e0560464b22d78089c1250432d258e8124e89f709790401443f0221c08a28412444701389085a084f156f0401424f02558097c841244af8f7940ac01ae6443f0269808a2888e09c13e98424f01005149c8c76463ba3ff8135e060406038fa707c4e8bce081ea17e00dfa8dfe438021fd51abc06b2035a01b380e240d671e418325912fc8c97051b826b9110e0412441f8647d199c06ac0cc0819097d468d4e5aa78331c0cfc12d218ce8c665d9c8b511096886a043328cfe8527216e9197c3e387c8f0a4e42dca16e90ffc0ffe1f2a01735207a05ce02a3017091a7e86a04350a331c0cca0cce0338033fc1a8e0d4e067f019e00d58097f425f217b53584095f1f22a12a812ac079c5f32a29987c8e87104388a38991abc06b006b301ba81b4c06e90302015800acc887e04d306ad0228c10055cec1a124383235780d5c0412441f831d918ee89af0603812d1192c8c97032121889b3b43ff80dfa8dfe46af01ac80e0c07121f2386849179c05f804bfaf20c3fac293977f231de149c85ba463ba34fd198e0cff04bfa2f380c080c071f13a32f8192c87104389238991abc06b206b301b380dd40def06ff01ba47af205cd42b001518168e1592085015760b748c77573b06849192c87064707235780d600dcf037e81c080ac005cd5bd9215180c9c1766149c8ffe02aa0f5ac1e3e89ce1ee406b087b923e035eb60822412fe8cff4340a331c199c0cc61070bd588200a16e50b748ffe1eeca1c191c1cbdd246af01ac00d5c06bd036901bf40e200dd602e6a173812ac05d802e1210491a7ea2e6066381f8119fe04be44afbde5862b0c6f846fa293918ee844d09280138909c08480429282698192c8b460ad10a4e42dca30590c14866005e70f500dec416e50b748ffe0383235780dfa05cd42e70f6b82e141279edec100119de86785dfba331c199c0cff035088224323e842412fd0a4e42dca16e97aec3daf02e1217380b9a86fd46af01c18182c860a43301bd887ff034fd0d40a2e60663819940fc08670067f8337c135e0a4e47ff0f6710cc007f542f6063c512bef1ea11be8a4e463ba30590e0c8e0e46af01ac00d5c06bd06c301bb40e200e2e06cf0f5e4090089170227014907afe09ae429a828dc192c8b5e02b9219690b12249e0802887e0443811450824883f112d0a4e451b011104d74f5b00b728ffe02e128224174e060403f0287f015ce15621ffcf58e0b728ffe02660f54c7a78bd6242500170945ccf5627ab49ac24677a19e1198e0cce067f81a858b9c3ff87aae06040fc122e60573882244ebe7fba149c85b942dd231dd1ffc0cb60330032f80cba07f5464b217b00e249e6503590319d1bfc3c9f02e6a25fd0b9c0cff4cc805c28200229390b728ffe1e7781fd57a32849e0250024f8127e05c243ce235190cd406690203220fc09cc3d2748b79d1c8200a16e9182e87064707235780d6006ae037e81c08082485cd4547830d82ecc293918ee8ffe1e7d825fd097c8bce1044a257c45cc07e042730305d5cec07064707235780d6006ae035e8365c0da406c206eb0265c137e8a5f02990149476c0325a0b7285ba467fa331c1a7e05c242e7017350dfa8d5e038306d1460b429390b7285ba462f017b035c69e65066701ab009cc19810633af27c12fe8cff4663834fc0b8485ce02e6a6f6194e4100111bc85b942dd231d91ffc05da05c30f0b5179c05e105ef02f7c177c07f543e8aa5440fc0bc890d610f23535c69e651df50333819ee0684034281a380d5809960cc08319918cebc9f04bfa33fd1a0c9e364663819a8194c0ca70663034fc1a4e0a5e42e1214580ba205d2023a2267d6e3a0aae42ac21140080c8847091d040042dca1280127e05c2469fa3519198e066a067f81a400cd2097e420321090155c857c02bf36dd852723ff81e3e89ce78f505b9433c26afd69148cce05d31ac3867fa1a093c6c8cc70334032dc1a7e0d560354b502846f2237d149c85b9463b2f138182c87064707235780d6006bd03690367824a004804240828d8088809ae424f025fd357e0cff434021a050d049e36423a2331c0cca0cce0334018f0196e0521069f835580d18068e0354829790b84aa06145f0401446fa293918ee8ffe065b029980a6c0cbe032e832590e20871143892389d1abc06b0035901ad00d9c0da6035881b0024a004e24240211340888041244d7212a40f38b53e5ab50a4e463ba3ff80c043bff42aa0f08c1e3e89ce1df33bde846f2293918ee8ffe044f81330125c04e61def2198014cc0cbe032e81fd5192c9ac80d71a1c451c4c8cce0358035980ce20d2e06bb036980d9a27d244cb81458137e84e15bb7811d112ec0917113d0ffe03e8a293909ccefea1abc381e77d0efb2197c065d192d05b94677a19e1198e0cce067f81a400d4205c250448a4c44bfc65a4765ceeda70fc9ac835850a4e463ba32f80cba0c964388235780e0c182a0e12070d77970ffe060ba1c191c1e8d5e035901ab81c0e06e61de782a787794892e777d087e0acd082e0acd0a9e07ff0ef1c0b241fd660ea18e60fea85951de284018200a2c784dfe8ab6454701049109e06290bcd05080f490ffe1a9a811b908da845e022e0ebec77281e9218ec8ffe02aa0ed4076b23b6c03faa17b00c040c174383238390e108d5e0358035980d5c06bd06f30381c0e2006c206eb036fc495207e05dc68ee49192e3b37424a02c980aa23b824316812e82f34293918ee8c965d9ba14c9db74293914de05301db82325c18ec8ffe049702c980aa23b7a03d22ebe46a9e3b390236a190908cc1c970d590401446fa18b40bcc897704fb010490b1ab9d602d68480863ba32590b580c5762df0a4e47ff0ed91142e050a03ce21e91125cec4e0c188e0f435903879d62c100511be9250027021201089a39d608250ffe0280028380a020a0703faa1e910f38a4d142850ffe058f0ec490c1887064707a35780d640e07037b0387876768500050701404140e07f543d221e710c54061a18df3b33165d095f12fd0cb703110c6685272ea9453bc331c19de6b0a1ffc092e149801f810c02ecaa149c8a270533814d56d24ec641ffc062902a8831bd0bcc861a04af81e7137088ce7433b2331c0cd00d3f0341082244bf429391ffc0a17028501e710f48baf937090c7747ff01418761086000300832590fc0871055f02a5c863ba305d0e0c8d5e070381c40192c86511d743af28237211b5116e045d023201198819c339d0cec8cc70334034fc0d0420896cf50ffe03faa92a40bd81e36062b81f8131e2855104af85e687ff031383c6e316f42d60a4c03f042c780b2c0eb74497014186a6a235e11be8c77428701444144c074503d481ec00f6807b91c8801e251deebac25d622af801ebc8601060ba383d0d640e1e02ca018a431cc3d5d7578eb0673403dde0c040c174383235780da444920b748bc602f20305d1c1e87084359035981c3c0dbf0caa212500a0c0b27031c8dfcc7bbc2b9c45cc21fc11ec818a47bbce6803f845cb0200c237d149c8c7747ff018310e0c8e0e46af01ac00d5c06bd06cb81b480da80dcf037681c400d8406c606cf036bc0dc40dd6038501c54746407d15d3ea271c09c80f1f43c1214900a4a2265424023259094a0b460222154d846fa16e91ffc3a5003c12e9b8090089260248816404c9207e04300815c90bcae95608028c7747ff0e974192c8b461ceb010492a9a84b9022201325132e0426125481f810c02138218ee8ffe032c019640b20264903f0225b82f2a263e080284b902f3210a0264c237d149c8c774507017b031e00480482aa10051ffc0b461ceb01049107e191f4667019c40cf01ac20aa6a21f8088808a74228a265c15ce088e03f02180412ec138211be8a4e463baa3dc3c6e0c965cb8a1005168c39d60328210490c04352b04bb0275874348560422681381132e844404d72b3f448b4237d6a020ace42568243c09e2187a0b748c77573b018310e0c8e0e4707a35780d6006b2035701af41b2e06d206e781bc01bcc06fd070b81ae40d840dd6038a81b980b9a85ce1cd68e7990a8c1e371cfa0c9689c8acbf8200a237d31e0048045a30e7580ad085644209211100ac08a9f04cb8e72055bc100511be8a4e463ba3ff80fa2b9b442c80e6dd190c39bf03c12283873aa04125cb8a2d1988d4237d1ffc05521ce281201168c06504613830dc6914079c4d610d4d4dc241098109e060409c108df452722918124c0490031739bc846fa29397376e5c615ee163a08028b46188d069f0c9f4293920aa31de109c104a0b728ffe03f028b980b84998f02c82b5887ff0271c09c80f1f513887828663819a01aac06a93ccf39a0428703d7c1ecee672733687b903f701fe06ff6e1020b748c775c2221550727c85c902e5017f40bfc0648032483e380fd00b870cf9adef00e0c8e0e4707a1c211abc06b00359035980d5c06bd037681b080dc40dd60365036fc1beee5e672e0120211be8a4e44970283c164c396a452f8e5c00a4812020b42311a237308df497b815c50922120211be8a4e453bae504090089171caa83c1d09c824a903f122d580ae28b6e444701678669a058403c8a53340a301e7608028a4e42c2016a416dc859e0a6681e750a30079144e3892a40fc48adf42a901049129c04ca4417010642b34237d0b420488159d08df463bae2fd0a2005110289028981d8e07a903d501ec011dc047a03228e44071f48b1e1c920e4981dee99cc0caa21250141ee38e141c092e6fbb05da132483d79722e0601077ba305d141c070846b3036fc32a884946fbb0a4e47af21804182e97d24384216c9a90410050b7489c7027201e251dee9a12480881c191c1c8d5e035801b480dfa0d9e026a21294094c041242e6a25d80c04449271828494050782c9849520f5e5c740e3a90c020c174384235981bee0b4f0b690624117da4469c718df7477bc16c46fba0ef74be92180471b00796430c06e1119ce8cee4663819a81a7e0d56035534818200ae32d129e060c47072383d0d6006b2035e0df090d940460441784ca82dd217350dfa8d5e06bb836b80e12061c0ba22253827942939339829de11be8c775c2022cdc0b38059d03b683e1c11de38b40cfc05b48200a2939712689c7027203c790f029a12480881c191c1c8e0f4384235780d6006b206b301b480dfa06b906eb01b281bee0ace45b72221c0a6404124856a12d8084c098f44d309be846fa31dd164c3581459782cdc0b38059d03b681f0849520fbf5c29b87482032231c23a411d108b811ba0802896f0264a21384ffc17b035b41ae34667019c40d0a0d0e034701ab03302e186149c85ba43020305d0e0c870846af035981b2e06d20376837dc132e3846056fa2db92668853202f289bf846f231d936580c664633a6631149e0a3f0290011d130a48642422081360febc1005342487064707235780d6006ae037683758159c88871c23041282ec05cd8302011342b8ce0f80fa00fa607ab8d605163cc33e70748b2f03d801fa1bfdc10050b74b81944e381390704c85c902e5067cd1e0e879143832383d1abc06b2035701b282722110c567e04ca9c11a1ea81f0edfee703e8ec703c4ae06c77bcc79c6ff68781478f26849164ee032141e3814476381db40ee4dfee125c380f43d503e1c0f90dfee700a8b27030621c196e9c383e32d223c74808844310982b6726ff437fe0ce68ac386ff699f34593b74983d481f081f1c0b27619f0a4e4299014d4164e37bc1bda2ded811be85ba463badf91166e059c02ce816d16f6406f946fba35781acc06fd03841d26846fa31dd619e8512032281649beec20b82094100111bcb5350237211b508b4045e022e022f8118c07965be121ac00db40e0e0d0901e2535b41b3b023a2669c08c808c703d02101909fc8c3f320f05ba46d781c2809e289e645d7861c863ba19200c9219f35661a72b438341ea40f84b3ee1dee078159f7054632cd05ba463ba1ff8172c0b97030801844184c0c8e064781ce81d6c07b803f683fdd0faa9b45167d8ddc10a00379907fda165849a231ba080088de452722c9c0b24378703c32d4d408dc846d422f01170117c0f3f428401e9908c80466204d0a4e450b03cfd0c1887064707a1c211abc06b206b301ab80dcc0df709c8816e10aba859e054301648117c061802372a484583c2c9dbb441ff81ffc0fff02b4818100ae81b0009c308df55c7a283c6e921a121b9f81e196ea00b6f42dc216846eae048044930dcf50dbab74e1b7d06bd46bf235780d6406c8037201ac533841be51bec8d5e035901ab80d9406e64ce108df438321c211abc0d66035e836fc1bee373d5b958b6f8793adcf11c54dca45274237d149c859e02d08164837f2b535048b811b5090088c6023201af90f4c86b0029101b6827f416e1124c677a57a029de0a72b3ee149c851a02d0193f82a305cd85272dc7d163c04e66a330a4e427330cf8220099f846f216e518ec8ffe07ff8db756e048c2e030a817091a7e86a14663833380d1a069d06a7019e00d580b3f4d61066040c84848506332329c52f4dbf10d049e364334032dc0d52319e0800897e44bfadbb9198e0cc60677819f81a7e367a0d61080c80968884608db0400446f23ff81ffe0670034e8353818ce852e0cc0a19700d588b3f466701210323e842108a305b95b678da4133028cb706ab21ab13c6c0cc70667025fd0d3406a110198aff8200216e518ec8c2e030c018540b848d3f4350a3519198e0cce0335019c00cf80cff034681a681a9c06780356019a412fc897f4d61066040c84b68246332329c08040421052f2251d099c114611bc8a4e463b21ff81ffc0fff0597816600b32059a03970397c0ea0076c03d803e180fcc8fcf03f403f590fd807ed02388239818fc0faf4331015e5b3ac16e518ce8d4e46a7a1aa5198e06650334034fc1a6c068202e122bfd174e25fe0800b67e02032209c2c0410010b72841505d3997982dca33181a7e35520b8506186a8305b944970d7fd184e0c2e030c03cd96c3a05c24cd38d98512cc097e467fa1a09198e06680c51a19d808bc11ba0800b62e4663819c81a6e363a1b28825f912fe89670803211a008bc04150236aa4842c041001149c86824683219a00cd406760693811b508dc8468457f0211c155c0f9f459381398619e903d46ff240e90d640d7e598705b9462301619119c058548032177808bc097e423721a090cd019da080085b94673833fc08da846e44bf211780bba05de04b3810190cc88665067301a700b0a11a208008a4e469fa3519198e066a0673833fc0cd2046d42372116808bc040644230119812fc84be47a322f383544849e028402c9c619e8539029a0699509ea86b20db10fff1af922f58334e85ec069fa331c19ce0d1e034d011b915fe845e0a8b35d507a32d7b1188e096619a735419aa78d5056bc88cc70673833fc08da89ef12fd05b94663034fc0b84b552434021a090cca0668069b019d80b02846d422f01198803413d86b84357704bfa33fd0d0086824663819940cd006a5069b019d80d5205814236ad50508bc299b0c4d05b942ed02dd86b6e8cc7069b8d6c9188c05855aa0a17799a7416e519fe0d4e04bf21775aa0c1001149c85b947ff819c86b003541461f8177412fc86804340a1a090cca0cce03340347c1a6c0671033b0160515fe846d422f02a1808d085454210015503242045147df221f8169e06040273014886b029bd8460b21c191c1c8d5e0358063bd1bac071502d009b30a98cd465867c1aa50d548668033501a0819dc097e4236a259c234416e56ac8356b02e122e9c15fe869a469b2331c0cca06a506a7b565869fa1a81198e066506a701a980c4cd5060b72b55d02e1234fd53348cc7022f154e82dca2e9c09440aff434d234d9198e06650803219d0119c11b66a8810020b728b9e52af040042dca35390d528cc70334033181a7e068202e12669c12fc897f4259202d8318a18c93348669e0b728d4e4354a331c0cd00d3f034101709334ec4da19ce8cee548fa331c0cd40d3f06ab01aa8334e19815a8b0a4e4d97214886a4a87084513b520852726cb90a4407085582035981b7e29de0b728c6645cf06318cc0a331c6ab4c5b463c4351369f70a4e428489ff9a800c968527231dd365c870646af01c40192c8525522f046d42372100111bcb2e6422f01230118e1fac080d2d4518cd0444159d08df45272a35d0b50052628ef04004527216e50b748c775a52214f00a7a053e053f0393c0eca0f4f03e08201c0f78ae76167d83259125c34bd44e38139014ac078a43be21494180e1a12480884c10260c124d038321c211abc0d6606c30373c0dfa0e2e06df81735094c34c918fdad080142c07cd54928f2e8200a15a40b5411f3083904a315ceab42504af8610c2fd298ea082508de47ff8d2b41efe8ae702aaa1a410d228692466381994199c0cef0336834d80ce2a55a180c05aa1902a305d63cc870646af01bb4161e6132080285ba463bad0e114fe054002a0817300e5007a807c303e5c081405c403dead200192c871046af01c18182e9a12078b2271c0b282e09209f0cef433c219e5198e0cce0335035380d4206ad0cc79ba385272d0f80f80b4674280029585c128502028201e851e5e8a4703140301c62e408df45272305d62de87065672a2d5c1abc0519035e8480846fa2939113e060c4383238391abc06b0035e81b500d7206bc06d7837580e14056442b3216780b420b5f0222a12010a4c0594030e01f39495284e4029601df5180e316f4527211800b08062c0a66827581e5e8a16025209e78603016a8182e8adf438323578376c237918ec8c7759dd2239c143c0a1f039203b181ede04700239018f41eacae76167d83259683e05941eed040158f32225c124e885709c53201149d0a0f1a09a13900a580ef6460381831260c13040383235781b0ccf260b748c77430621c191c1c870846af01ac01acc06ae035e836181b2e06d206e781bb40dfa0dd606fb817350b9c33e444970cf241dec99b319fa216a8640ab1e6465733a18200a29390ac007ae59c902b9c08249fee42d40333863cc86710293011a4114c888e124f078844cb81ff81ffe092e19e483bd933661ae34667019c40d0a06a405ff8134110fc044019e5015800f5c8566457386484150c10064d9e855886031aa185272cf09180c2e7542d50c8150a4c5fb2149cb1fb450b016100b50079545b721678a66c31dd0b2833b65cef056920a108df452721944673c8c0602d50305d0e0c870846af035980d7a0d860376837dc20cc12f71661812010a4c31fd42c401138493c255826acc90866d20fc7039681da80fcaacfb19b70283c125c337519c80eff844382a3c2b341005149c85ba42c2016a063cc891702930cc780f34860c4383238390e108d5e0358035980d5c0d86037e836781bee05cd45b72167837f2332f0f1b0a4e42c2016a063cc8917198f0cc7c3cd4271c09c8052c052b0cd7477fccc4c1d9c072a03ea01f5959f6335b44e3813900a580a5603bf2c7ed0b08ca426650077e4507024b99a5c237d18ee8b5f06578196416ae0ace424021110db447c1c354c6b8d199c614a149c858402d40c799122e0526198f01e6108028a4e42dd218310e0c8e0e4384235780d600d660357036180dfa0d9e06fb8173516dc859e0dfc83c5d0a3004aa04d72221c082488970234892784970283c149c858402d40c799122e331e03cc228598fdc237918ec88be0a66a11b919ce8cc706778355808e88b3e0c85040142dd2cc110938049d03bb01de149528a4e44e38c79d1d7e85300603889d0d094100511be8a4e597ba10f0087a073914ef213901c7c8525060384934270cb3ec657e32e21254824b837040a4e42d40c799122e05261973011b90a040f4e43160301d8b7c100111bc845e022e32d687fd224b8141e1b8202372100111bc85a818f32117808b80917023a233bd0cf08cc70667019c00ccc1921080d05b95963a16f81ff487854507017b14a8ccb0c1e1ca08915ac29348cc78ad600ab0a94651d305ba44e3813900a580a56030621c191c1c8d5e035801bf40e04070a02e6acab40f0a05841948329a8527216e518ecb1fb42980299c142c0584193921874183e0ffa479f23c99524a84a6054305d9837ea671460bc29390ef28f0e4292816a044e09a12428c01c2164dc1dea08028a4e42dd214c014ce327203bca301c0b501a1258f32c5bd0e0c8e0e4707a16200c580d5e035801ac80d5c0d86037e836781b6c092742e6a1435112e04aa64890a4e480882858180ec9aa299a8d6602cf037dc5b7416e9182e93040383238391abc06b006c301bf41b3c07020385017350c3a05a818f32c5bd0b1009275928010050f2884a6044b81765151e104a0b5031e658b7a2db90b10059e0493a533408028f0f444b8129808248887135d08de4527231d90b32059a059b0397c0ed807ec07cfa3f7d1f7cacfb0573816a063cc892e050781498641a3219045321149138e04e4043f01e390f009a1258fda1c191c1c8a1606af01ac01e6c8dcf06eb0a4950ac00a860acd05b94338219c5198e0cce034a834fc0d24056a4cc781561152c645e111c0c07060bac5bd0e0c858806af03618493c29390b5431fd429331e6828631fb8d4784809498217a55ac430180b54c5be0b74860c4383238391abc06b006e781bf40d720dd6038a8158063d817360a88094609dd05ba566ba8f61589e85d821f704e432db08df4ddc0120133f04bde080288df463ba207c082008ae022c023dc0e8c074903a801d6808100817023a811e01d2eadad0cb48c5f06398ae76356b04004527216e918ee8c174383238390e108d5e0358035980d5c0d8f06cb81b480dda06fd0388038b80d720daf06eb036fc1bee05cd464b21944632e85000537814c00b28075c42d40196916dc8c3f02cf016100c580e874497053341d0c8a1603a0217b0523e14b50237211b508bc0466080d0a4e4f1b8c5f90928053518b9230fc6314059403ae2283c4952062c631104e40903874083a726a5c0e8084bc148f84d59370809974743212a8278c293961d229de149c8c7743010305d0e0c8d5e0388032590a4aa35e411225fe149c853202d90305d338a63be080288df4527216e9113e05a0184e065a40c18870647072383d0e108d5e035801ac81acc06bd03690373c1bcc06fd035c81b081b5e06e206eb01c280e2a0d6f06df837dc6232311545c30c4b909300532029a829bc0b642cc34328222b8115e0458022c810200a902ce842b421581088a860102ca31358250897f82dd215440c3c858e4278a1790134c26fe11be8a4e45b72c49514ce31261850ac46947c4c48c200c100562428408614304a409e308df45272a44014ee892602402c28528301006080285ba453f81505674416e9621c874903b28b30c0b9ab0f116dd05ba588421d181d8c2cc3187a05cd8200a16e961f2849c024e839f8081205c5166182db90a902ce842b022b780adc13820b7485cd587a2b30d0eb4c3a216dc85ba58780a441875429390b74b0ec4533b0ea82dd2c3a4614a19425b1e293a08028a4e42dd2227c0928053505378b30d0ca0875002040205c1d2e8c27061b82ebc0c320438074321d710994050403a026e110bd86ea6080288df4527216e9113e2f79184a216804716860c4497812600a6a070647072383d0e108d5e035801ac81acc06bd06e781bf40dc40dd6038a835bc0dcc0df70328216d161380480440f810400810081704378c278614605cd45d70a6b9674416e9170c0b4f02b0015216744c269153c15720802acff11bf0401446fa16e90900aef0040f85cd85272c1450a000a6f05338659d0d640d6f037301bd01bfc3073583f816e9610485c818160c1ed4364be490e3a0e7e50d9040142dd229fc0a802ada080288df4208022bc08b226245f230a4e450bb052846fa293960ba286c43a301d240ea0075a023a811e00e808e974ddc01390125c2e73082a292a43704075c450b86e1074341c901c9e0e5f039c838f90e549a0d42720b9cc57c01cb641128276187c31ba080285ba581ca14f014fe0540039401d280f500f8607cb81df54b5404e4055b01ef5607eae185987281248100ae78342407c055f00f16981b21c741cfcb5365b5a2fe657928c059603430260cb3a1ac81bfc286c4200a237d10ee043c021e810f8d7cc100511be8a4e444f814c859f6843c021e8203c102c086f16c0adca8200a237d115e04595e510c7758090325955ac1c42149c8600060ba1c190e108d5e06b301af41c5c0df717fb86da9125e0498029a8b3ed341a872407278397c0e720e3e473baa7700e5489c715b19054846fa29390e8c074903a801d6808ea047803a021d711d2e84e40497092a45f5c90544299284c863babe485f2886b2070f06ee00c188706470721c211abc06b006b301bb40e200e2e06eb036fc1bee0c9657e82bd597e44293918ee8b6f432c829dd58208e4f03a490208200a237d149c84940497812600a64053517d70b3ed10ee043e03920393c1cbe0739071f239dd341a872a45672139056c605b1082a23018833410010e8c074903a801d680e80875c474ba1390141c05ec0593092a40e9c85aa060301969187e291f0c83811b508dc845e0203218b008cc3a1e18ee8e0f594d19680200a16e918ee889f0373037f8377005cd42a30af5d0c18855d421401c190e108d5e06b301c401bee0c964db5221bd101e040859870401446fa12f45ce2881f0208022b8115e0458022c823dc0e8c074903a801d6808100817023a811e032d20c77577603a5d5e2c2f21179b8bd550c1887064707a35780d640710070f03259189e18e60b748c7756562293918ee889f030621c191c1c870846af01ac01acc0dcf038801ae41b5e07020385037dc192c9b6a429a8bce8088a1ae6573a85609683a129809e21876149c85ba42860285832ce86b20373037f81c0c0e1602e6a18740a8c05d94262855d8cb3a1ac80de8989218eeae77430003139755431dd5e320c9643000305d0e0c8d5e06f326248388a1ac01bce9892149c85ba444f816804716860c429a829bc0e0c8e0e4707a1c211abc06b00359035981b9e0de6037e81ae41bac070a038a81b981bee065042da2bbc00b9a8b4f02b002b39153c044542c6217900c52148c131f05ba45d70af5d59941592149c85ba444f815505d7a075c57492271c0e829a1243832383d0e108d5e0359035980d7406d2037e81c401c5c0d6f070f037dc08702ecd51c5a29bc099484c94253174d8527216e918ee8c964603814945d8405cd4253013210b504af6113e096e14d3213890ad2227a149c85ba463ba227c0a182ea816d6810e0099484c9533a09138192cad4c46af01bf40b9a860002f20305d362c18e6149c85ba444f816804716860c429a81c191c1c8e0f46af01ac00d6406fd038a835bc1c3c0650421c018e50c3220e309930a4e42dd2227c4952074e573a8b9e10b40238b4306229bc0e0c8e0e4707a35780d6006b2037e81ae41bac071506b7810e0099484c94d3e174d863ba3259376e1c42180c05aa27130c775424860c8200a237d149cae4e4280029bc0a180509050b0a1b110ee043e03920393c1cbe0739073ba1c890e4299b04497016780b240618045f0533508dc86240673a33b9198e066a06ab01aa8330218c6080285ba4cb68b8210a780a7f02a0015040a84072803d403e181f2e040a02060171059d0196912d502ad80f7a8a4e463ba227c5c302cc30cb3aa049204006b215cf068481ade0d8e037a038780f808f16421c0271c0994a4a904af2aea50f9c8caf031d2325913be07104cf2a357831e006dd14ef0c77435ea1b011abc06b403830389c182e9a12064b230181e2cad4c03e02271c49521f3a32d22de511c58659d5b5a06b206ff0a1b1080288df42dd221dc0878043d021f01c901c9e0e5f039c8203c102c04761320a16485bda05cd56d62642844f86b980e54843816e321329138e261c341b0401446fa29390b748c774299014d459f69a0d443b810f0087a043e03920393c1cbe0739040782058138e194f16d68b7180e549ae61656225b8365c870646af01b484df416e9113e0554021c013290992adb754ee02f180bc8072d460ba92a41c1e9a911cef05ba430621c191c1c8d5e035801bf41bac05cd42ec05668cb40d6f8527217685098072d5324a271c0a541a0d452fab0482170b6651c9e0749167d8b66d436410d03de4b3e82dd410d0164e1ef2080288df56b82207c082008af022c865a45b1c843453590a5f59170a4e56be229bc10ce07404265218310e0c8e0f46af01ac80dfa06e64c2f05ba42f282f180ab8acbc182f05ba51c58659d0d6406e6037a037f808680e9742aea15184c4817365a762d6d421a2d5996b42d4d846f231d91ffe0b360abd0401446fa103810ee043e021a01ca935cc196802dd21b981bfc055c454f05cd830c0c678200a16e914fe072803dea15750dc886e646af01ac80d7a2cc334cb2cfb50d90c77438301c3447ce305e32fe19810c83a319d0b728c76430a830b969e416e518ecaa06030b084b82e142939163c2cf842800b411097a0a1602860b4bc08682d2d45938f56821a02c9c7cfcb4ac164e1e625a528b270fa92d05430c0100111bc85b9463b21ff81ffc0fff021882178117c0406466321999198e0cce034481a680d3a0d4706a701ab0330206314633a2edc0bdc8b9f02e802c1d09dc864d02428b3f82a3012982ecc2c9c3eb410d0164eb26210ce3bda1abc06bd59870877021f194f827804ae825b192b8ddc2cc3965f8a3dd33f410050b74acf11673a24dc10ce65aa08683b3a080285ba453f815000c188e0f435901b98156eaff60b40659a32d2043459c50a4e56648c778caa8642965d82c9c0e541bb816618b261202204c9426526a380c188a4e463ba1c190e108d5e06b301c401b7e0c96453ba14980cb0065924050ad70ac107064384235781acc071006df995a846fa2939125e049809012c9002a30a3b0306466a0707c100511be8a4e42dd231dd144e0535052f8ac1059488877021f01ca9329e1ae602e6a1bf51bfc8d5e035901c180e241ab5182f29100306216e90e0c8e0e46af01ac00dfa0dd602e6a2c9c592e08670efd08df42dd213294c3885d80245012202b4410052218a3c74254010b42094100511be85ba47ff8207c082008f703a301d350ea0075503ab01d681d6c0408040b811d432d22c321634a10b810ce07404265218310e0c8e0e46af01ac00dfa06b906eb01c54589e1736164e0e974306216e9113e070647072383d0e108d5e035801ac81acc06fd0388038b80d720dd6038a835bc1bee05cd562601d01589e043809950c77530e2327cd3e424b80a0c2c4802ca075c8527231dd4952074e42c202d3c16dc859e064f85334192c8e864603014600cb48741461f818b037f2a91f0743a1190236c29390b74889f04e3813900e828740428c028dc3424870647072383d0e108d5e035801ac81acc06fd038801ae40db80dd6038101c281ade0dbf02e6a42f9094c043842a3016580c3a176618ee8fff15f68af680802ac064207020780e6a2bfc50f705ba463baaff9172c0b9703230aff158f435986e74afe95cb410d03dec139010ceaf9e1ffe057902bd03ebc1f6c07dc03b401eb01efc28335415a1390086aad0e1ffe05fc039a01d541fde286d0fb50fff15eea1c741cfc076843b903bb9436c2b9c45cc20894ec50c7747ff8af590e9a8756075b23bf82a30ab6863ba3ffc57a08e57439a81ce91dfc3ffc577a2bc215e30af110af2057a07d781f7056863e7a0c1a07ed57730fff15e02b9087c303e5d5dcca1b10fd007f857390fff03d623d9c0f70a1b6080285ba47ff8ae710a80054207bf21f200f98057911c58659d502486b2037a0ae8818ee8b6f437ca35780e200c96432a858a863ba32bc192c85a933cb1ab118ef1ab8192d0fff15c70ae610af2a0a60c18ab1711bf08df42dd231dd5722ab5250d90fff07db1b608d08860c8527216e50aa82b4342bc8ad5450d8ab1e55bb8aced56c207e4457388b98411205c253b103c9d0a301a12479fa684509429caa11be8a4e42f48ad7d56c207e4457388b984ec40f27451b068490e0c870846af035980d7a0df70240216a45b7c283835b49c8a56bc059033ef2b58564d070d470f235780d6406bd06fb2b1d8573887f0152c2abe11be85ba463ba17f417fc19f3438321c211abc0d66035e81b481bee05b845b7a12280900849209c30fff07db01f7436c0a833457302bb8506a3eba0b748c7742bc8ac6450d88611158f2aca90c72870d470f235780d6406bd06fb0ac7452601f921ff69aa805070a5440fc89aa3438321c211abc0d66035e837dd58eca04c3c34237d0b708b6f424528c9846fa67cd0e0c870846af035980d7a0df702dc22dbd0914a3e211be8c7747ff03ffc166e059c07e721f610af219f816dd08df42dd231dd1ffc0fff02e302e38171e05c802ed02e1855de8b3702ce03f390fb0857905b7237dd1acc0708365d0ffe07ff8a2ad163c29fb03f883f9c0e62073203a903a980edc07b103e201f980fb2aadc427209abc3c143ff854102a5a15402ab500b2a1f461abc0706365d08df4527216e518ee8ffe04970aaa115cc057603f026e0845cc21fc03148170952600a8703c1215550a922aaf46af01af41c0e07100717032590c00065a42d701799090084b8028c81e910f388502370906c8038481c3418de8c3e44ef825b84c7c3ff849a21969154d81e090c520c6f55482a4c01abc07e043830180460bc16e90c520c6f5548235780e0c0709060ba30f9178c09df131f08df4527231dd0d7a07100717032590c00065a460ba16b81c1c84804358014640e1430fa18ee8ffe03faaa9d1495207e04300815d8182e870646af01c413bcc31dd1ffc07d142bc065a452be28f703c1228380c040c174383235780d7a0d97036901c40192c88df4527224b84fa48a36119e048086af06acc78fc293918ee8ffe051b832780a34051c078fa1e71547807d142bc0934432d2060c4383235780d5c06bd06cb81b4851ee099703c12281c542007f5430106b6835849f0e1ffc0554049701410546a85760e3d07e08200a237d1ffc089f1268865a40c18870647072383d1abc06b0035901af41b2e06d2037681c400d8c0dd606b781201132e2a0c150801fd5495227b703f021e090c0205ad026525d180870882e020ca6cc82dd231bd0bc805e2137f040144af220d8083c9b321ffc243f5405198f0cc0830bc0a0a319e32d20ffe0433810d00f0487d14808a8f78200a237d1ffe29d4421c821dc087c071a038e01c901c9e0e57472f81cd00e7205790cb48653c53b8072d54f10a781085c086713128e3e82720993471f4a778164e1caa0b2824a91cef0c7743008305d0e0c8d5e037681c4022e0419a080288df4527231dd1ffe089f14cfa11500e32073e03a301d240e9a875003aa81d680810047502bc865a450a029a114d6a28dc193e060c4383238390e108d5e0358035981b9e06b906fb8111416dc994f45a7856094d582c9c74bc31dd0b28075c52548a6703a7431dd0e9c8601060ba992c9c4c219c51ac1d021ffe299154b08faf8300a8e2846710068200234fd1a8c8cc703350339c0cd2046d4467040682dd231dd1ffe296103ed01f701cac074c076781eb00f7c297207d72180415dc0c17438321c211abc0d66035e8373c0dda07100717037dc157e28cf064b216a824a2196a52d884bd02720219c0a0c092e40ff0fff077f2a5903b408fff021a092a40b281f7a1ffe09c7113e878c82bc8a44148bc31dd0d5c86b146af01ac80e0c0712329108670ef90ba612ff1b420453a1109090404840b0105b9463b22b9c45cc21fc02ac2a5190c1c0c1e03192a4a8fedc16e540669caa080085b9424d024d80ed28ebe425f233fd0d028cc70667033bc0ce21ac2368505b94573a8de82ca03fe852601f96174e2aba0b728ae71173087f00b84a089488b052e0d612319919de8cc71a9d0618045f0160908dc8d36433286748673a33b9198e066a069f835580d5419a73ccf0c774d9721c191abc0710064b2180146bc1005149c8c77444f828dc193e051c030621c191c1c870846af01ac01acc06bd06e781ae41bac0df7146781580329e8564441b844582d484808200a16e9478e910c49c8812e4178c05e502092305d083c0e0f4cd40ab7946c855583c2839fc0e3c22e610fe0165047b23c3a182e870646af01c4146c48b9843f823bc42a501709173e2abe192c85a846771b2e4301025b80e0c924d0831235786cbc237d149c8c77464f8147016dc8b5609010c77464b216a8189c63be15ce21fc1460016503fcc1001141c05ec0557a15610a940a9702a2024b8080c9fdb0dc1064050cc8846e4236a199415fc06a60319227bc31343ffc5020a8a4145021cd00eaa28320fb50fff072f81d4050643ebe080288df42dca3ffc50f28439043b810f0087a043e038d01c700e480e4f072ba1ce40af2267c11c58659d50980e77435901cb51bfc287b42720219c4c848ae702f608b984e5485c24ce201280354c1c861c7ca6654a872869143a21cf80e8c075a50cd0fff1438aa0c8767c3ffc50d6286643ee215e4204018321ffe28320f590fff03a48a0c83df4100511be8fff14188a10508a808af022c81c640e9a8579133e08e2c32ce875c435901bd05098074e531203a5d495289c7027201d0544fa1d0218ee8601060ba1c190e108d5e06b301c401bee0c9642d50b6f87ff8a0c81cac074c0db02a0ad15cc057a057703eb9506684e4117308225129c3ffd40a41809409416e9085c281d140d22f1810cea0a21ffe1b6042bd0f9e87ff8a0510af21a654cb481ac8099206b1037309bfc08681dfa10ce0740531ea54387ff8a04836c0857a07cf210d41dfca60f4a87057908100c1787ff03ffc0fe20fe7039881cc80ea40ea603b701ec40f8807e603eca9d304a860ffe03c1213904ee487064707a35780d6406ae035e8365c0da407100373038784eec07f5450709fad085c0435137f87d1846fa293918ee8ffe13db81f450af026ff4497018084f860c9653e9228d80900840142dd216b831de8bc702f202ad909c48a8e0213041287ff03c7d132e1ae3466701a380d5804e144dfa6604111c04ba052f261490a3c1e9211be8a4e47ff028dc0a380f1f44cb8120135c68917066706d88c29416e51ffc05ec13d6a18040fc08ae7117309ca94eaa170a11be8a4e42dca31dd1ffc2797078fa1460146e0a3603ce232590900a79b03f022b9c45cc1c584e5505ba45af063bd0bc84942149c85b9463b21ff81ffc0fff0d71a6b683cca0cce0d6101a100d0a068e035201ab0370e198103f0229794ef48c97028d019090f388ca70ce8a18c10ba22ffe18ee8c96462b816b0c77c31dd0c748639464f20e282dca3ff810ce274f430622b980aec07e051730170941122755139501fd54eb80f1f449701418413a8cce0338819e0da14293918ee8a370304a18003452a140192d0a4e47ff0128009420f1f428c079c87ff01f450af06cba1ffc049e137b81e0909c8086707ff09c840c188ae602bc015d80fa287e05173082244e5407f5539681825149c85ba463ba18000bc40c96431ca28dc0a34070e4cd884ac838921ac834521826141c1abf104ea25fd35840cce067fa6d1d070c6b08dc3c100518ee8ffe0383238391c1e8d5e035801ac80d5c06fd038801b181bac06e6070f097f40fea8a0e137f21060106c041e137f81f450bd824a90593025fd0fc09e3642bb019444d98325a0af09bee149c84ae428c04ad8200a15750ab88a8e374105ba47ff09abc4cdc26bf03faa9b9c0fa285780808865a44ce093910264a1b99178c66a60aa80ffe136f09b890aec9b7e1ffc0c174300892a43f041c191c1c8e0f46af01ac00d6406ed070381c400d8c0d6f036503ff8495207e042bb0180412dc9b2a18ee8c9f0ad104014527231dd113e04c94bcaa10600870842802f321959352416e94d428b86106f818a40c72870d470f235780d640e0f037e81c404bfaa6ac4cd8870e87ff0271c44fa3c7e08028a4e463ba25b8099284180304a1800192c8a37028d095e8200a16e94d1a870d470fa35781acc06ae06cb81b480dfa0d9602e6a129809500997020929591080284c14aa905ba463ba18e90c728c9e05d7817350dfa8dfe46af01ac80e0c0712064b21954304c1735376e1bf60b748c775268818e90c728c9e02f10313930f416e9175e060c4d8b063a89c8896bc886410b81ffc243f07ff0404432d204c9421a096c03e8c100511be85ba47ff898f44c1e8877021e010f4087c0e57439d0203c102c047602bc865a447161967530e01ac81ade0dfe132185cd84e3889f439041c190b5462460b72a2e610fe02b9c0b84998f488b263f0d7c872a8d31860c845f04ee844f815513134100511be85ba47ff8227c115e045903a6a3ad808100817023a815e432d2238b0cb3a1ac81ade06f406ff098700b9aa624021c025b8264c16e918ee8a9e02c62315c0bc40c964ce30c1782530253c0a3a860c4cdf06dc82dd210b8086804c9474ba15750ab885d835ff0fff12e583ebc0fb407dc03ee839580e980ecf03d601ef836c0857a057703e791f5ca5f5021a25e582dd231dd0c748639464f02ebc192c8c4e0b9b0a4e42dd231dd1ffe09c703c6289f4146e04a602e6a1bf51bfc8d5e035901c180e24899e11be8c7747ff892a40fbca23d50ff21298129e070d4387238791abc06b0035901af40e2006dc06fb0383c44060609428ea325909140caf0b6d057911c5841010b748c774306818440c24073803ac81dd40f700f9603f683fbc4b72842e12daa4a492b1895c04b5207d54cb9235780d5c19690264a96a80802855c42aea10b4151c104a32d01b9a11bea57c0d090952d1abc06ae035e8365c0da40dcf12ca013250d948d964359035981bec0e1f05b7a16e14ae467de080288df425b01049106c041e04a709615091405b8437d21ac01bac056552700560846fa1475090086dc435801be80e1c0b6f525599f7846fa1c190e109a1146af035980d7a0df705b7a16e1091424ab0901040144e383c9d342484a503832383d1abc06b2035701b28082484b6099304014260810604a8a07d552a9a271c1e4e9a12426901c191abc06ae036901049084c26fa0802a54b46af01ab81bcc04124427010a02c641c18182e870d0cfba92a40c081f9227229bb70d5d08df42dd231dd1ffc0fff1251a18340c200c26039c01ce80eb20eb603ba81ee01f2c07ed07f78321c0fe887dd42bc892984a3607d55252a4e4510dc06ae46af035dc1b5c0db7037c81c180b709a1202450147508c0279e080288df444f81550497ea4d004c7a213c4a0c8d5e06b7036b81b6e06f90383016e13424048a028ea279d105e10e2080288df452721ab80d7a0d9703690373c0824882e020c893b1138e0f27451b0684909008e0e438421ac01acc0dd606fb8159916de8b560ac108df4527293580fc8a4e0451b068490900870845ab035981bee2dbe11be899703020305d09c2870842270359809008df734810ae710fe08b9847b219f74cb40e1e8200a237d0d9286ca435801ac80d780daf036e037d81c1e05b84d09012280a3a89e744178460846fa13290d9086ca46cb235780d640d66035e837d81c1e0e1f05b7a16e1342419f7424503c9d090089c705ab01f9115ce21fc117323d98217065a4265410d03eac3ff81ffe234111e181fc41fce0731039901d481d4c076e03d881f100fcc07d9478fa271c478e07d152218100518ee8ffe121ea327c193c245a523d01f810aec10110cb481831131e8e0e442781ac008248dd60417010642b443ff815ce21fc1173091c91abc070d031d24448200a16e91ffc06ae037e88f640fea863a4387238791c3e86b00359035980e040e0f06cb01825131e884f05e3010490b9a84190bb30ffe02652365932d28d660573015d81c3e07e0431d087f045cc91120b7487104389235780d64070606ff065d460bc1408a45c2a1c2ac48f643fac3ff8085c04ca4cb4a15e008681f461ffc23c703e8a90dc0fc08434484d0401446fa15d82022196903062263d09948e0e442781ac008248dd6037c020b8083223da0ad10c7742b482b9c43f822e6120a018250e0c8e0f46af01ac80d5c0dcf038801b280ac00c9651fb04ca863ba3ff847b207f5449706e0848100c96432a88ff80c72a18609950ffe038821c491abc06b20386868a50c748c3611b8079c863ba19540c72870d46af01ab81b9e0560063ba3ff8125c208811ec81fd547cc098f4365236590d640d6607078387c0c1286550c730401442781049105c041911332237d1c1c86b006eb01be0159e848a168f198f449504014808865a40c18898f426521c191c1c884f06af01ac008248dcf06eb020b8083205600acd05780808865a42722132a18ee8fff11dca395d0af2238b0db8860c90fe02b9c0a941556080288df444f88e250af219690cb3a263d099486b208202213c1ade06d8070b03878115c04580204011d40870a38b0306231dd113e0706470721c211abc06b006b30373c0e2006b9036e037dc192c8445028ea2dbd0b54065604f3a15800c721ae60c3905a00cfc05b8852723ffc1f5e07da03ee039580e98074d076781eb00f7c1b6043c622b980af40aee04e383e791f5ca36f428d01e650868092e0dc101410dc243ffc125c04340dc10822044a6998f03ef28d951abc8d920e1a868a18ee8d97036901c40132e0c96511ea237d0b728c7742e701709152c234d432a832bc0c72870e470f21ac00d6406f806fb2342846fa182536c40e0e438426d850d600d6602d281be01bee1e910b6d0a4e428c028dc146c227d467505ae062b98ef87ff03ffc45c407f107f381cc81d4c076e03d881f100fcc07d943ce231dd125c05041191013290d9086ca46af01ac80e200e0f44cf0c77421708bcc080288df463ba3ff80c12870647072383d1abc06b0035901ab80d7a0d860388036780d941391024023259131e87d142d70213c31de8412461f8313c105c07f5426aa26dc164c09274463011b519ce8cee4663819a81a7e0d5603550663cf33c6adc0802889f06b701b200d9c070604c7a13290c18884f02bc228a8cc7a1a8541108cce033c1ac28200a237d1ffe22da443b810f41cae857933830c77516b215e436e2684a080285ba463ba3ffc1f5e07da03ee039580e98074d076781eb00f7c07994db022b980af40aee07cf23eb9452a8d5e035701af40dfa071007170417d0b9a8c9645ab8301c0c12865a47072383d187e062c062781ac00d6407a243ef21c080d94092e021a01410164c098f42652257c109e0412441301064450c85d94cc7a309c1a7ea0884663814b41a9c18c608028d6e036401b380e0c098f426521825109e0401444f810e1105c04dc09ab048208e904005129a64a80a5a0528027d2319908cc1b481a9d096e0301089d8131e86ca43590383c304c13480c1289bf43832357836941299132c293918ee8a77436ea36fd1abc0d66038801c20192c8c070c13225d435901b28131e84de04db01825337e13521b3e0e0f026a21374304c18640c74870d46af01af40e208612149c8fff10eaa299c0a6a0a5f10fe089040fbc85b944970283c164c213c4fed884800ab085d237470fff10a183bf9444805ba463ba88d40c748639464f018a4189e65c60b748c774386a38791abc06b2035e81bf40e200e2e06fb0880c0b9a8c964314818000b50196a11be85b942dd231dd170c05ce10fa887f90e1a870e470f235780d6006b2035e81c400db8070206fb024b83704208810c881709152c055645430880c192c85a802db2122820f61766149c8c77464f81470368c16da125c1b824345069043492331c199c0cc6067786b09070c295c370404014527231dd1ffe21a24281014100e1a8e1f43d121e651abc0d66062b014680a32094f035e837181bcc071006cb01329131e905f464b2213c16ae046a0553858d852723ffc427ea1ce42800143042663bfa149c8c7747ff824b837042143077f286890e1a8e1e470fa35780d640d66035701af40dfa071006df0383c1b2c1bc1053ba863c099484c9424f086c1430886580c1304004200a16e91ffe05cd425c012e40f448412428102098422e05910bfa040682dd231dd1ffe063a431ca18a418ac0c4f03d121408432205cd46ff21ac80e240c96430d1b8587ff830d8dc2c16e90d7a06d4037e8381c0e20217102e6a85dd0c2436591acc387e149c8c77464b218640c74870e470f21ac00d64071506df019413a8629de149c8c4f031ca38790d640dbe215d0a4e42dd22e180c5220df031ca1c391c3c86b00359036bc0e2a0dbe053ba854042ae09d60292831dd1ffe0c964dc2a186813cc845a02c8846e8200a12e0131e8418020922a980c04179a149c8c7747ff814080a0807a243cca2918148e105f464b216880c3419420a0c84ce0c72862a361106b20e250fff03ef284b40b72892e0593082200b848a960557a1a4137001a4a41a49ac2433c233380d4282760c40190a424c852e052b86b0919de8cc706a721228fed8848033020a0f061701640633c35590d5886ad4663833380cd406700333019e4cb242379149c8fff066321999198e0cce033801a240cf008a7445326d0810fc044a03c6211d1090209070241083d10948079942772309c0c74870d470f235780d6406bd06df06f0420be852414ef0a4e42dd2143041be098f44b7017350dfa8dfe46af01ac80d9c06dd06bf0269d378209b614ef05e40b9b0c4e192d0671033c196482dd21b210d948d9646af01ac81acc06fd07078387c0b9a863942f10609846f23ffc097a207f458f0750515cc057a057703e791f5ca088104488275199c0671033c0229d114c99644da101128198c8ccf423a2331c0cd009070241021fc0908067c067f81a240d20069a034401a6412fc897f5052216e516ec0a9604b3082304a3c16e50b848ba605d3815590a940af6160d040042dca19980d02069204bf225fd412205c24c8fa2e9c0848155a08008a9604b381559082a101a0aac84e902be84ed8dac85b9869fa1a851a8c8cc70667019a80ce0067803349964852723ffc409c07de500a2299c0a680535103a22f3840206aaa149c8fff102803e7940c28ae6057703eb93fb61fee4dc3833380f1886ac0ff52146033020799430b0c6787ff875053df21fad07d726a8d18ee8706438427ab91abc0d6602d501af40e200df70efb0c9682bd02c9cea0c3ffc4058204907cf217e100c416e51ffe2019457302bb81f5c9fee4667019c40cf019644663219a5198e066a067f81a401a8c097f4557a1561152c0ba70b85040042dca12c4096005c24251040682dca3ffc179c201845eb817a40b848d3f4350a3519198e0cce0335019c00cf006690cb203eb915dc05943a830fff07cf215e80b2c6efa18bc200e45e7066e10af40b27377d08de47ff86d143fb28ae602bd02bb81f3c8fae4dc387f6c3fdc8cce0338819e00d581fea4453a229932c8998102250331918ce84744663818500c2c087f033e033fc128e25fe0d240aaf454b02a5cc8fc237918ec8671033c01a380d5808a74453266040c84844a06332329c08e8890714bd0d4e4dc006a88ea0a7f58fe94193026843ffc169e0fae4fd69da087ff87681149c8fff02aa07eac3f5a0fae4fe2a7d390a601f500fde8c778527231dd37701bc10fdb214c03f688d5e06e781bb40e200e2e055f83259180c41a23f668d5e03831aa38527231dd0e200c964603078e860bc79382004790866347de433f01f9e0ddc06f04149c860c438321c211abc0d66035e836fced2429390b748c7747ff829bc3ee20b6e47d7216780b44064e030621c191c1c8d5e035801af41b9e06ed037e81ae41b3c0702082fa2afc122e05840dfc853340f1887994fbd8173509541b90135d055103008adf852727d3914de0fff0fb883eb93ec485a23ec10400452723ffc3704046e4236a6e1008b8045e03cca64050a10084603d12119081647d443eb0417e16dc9dc3037ca6f611abc0dcf037682afce5641810182c870646af0373c0dda0abf301306bd46af01c18e57429390b748fff0f96212500a6a05b20de0a2d980d7a86be46bf235fd1abc06b00359035981b5c07060377037f80dd2103d081107470157e0f9e477f2139039ec0fae4e56073dc2da41736149c8c7747ff87be40fbc85f802fc874710c6c0f9e477f21bf51bfc84e40497035780d6406dd06f781be40e0c071406bf01c483e0a0a774c780417d3e148b5f032c8194064b4612d08ca11b618ee8b6e4f1b99d9833401a084bf4237d18ee9e93452723ffc3d30851a028e01e6520be9b8445ab1c24846f2293918ec8c7747ff83178125c1e7a451387a403c521ea2077f27b053d900f9e4f5403eb90b540b56064b2389d0d6806c0082fa1204146c051903c621e6535b41ae3449f011d1199c097f434201a140d1c06ac0341266040cd00a5e43548148433a28c6743260642881ea1bf51bfc8d5e035901c180e247a6211be8fff0f5d83e79207a9eb20dfb08df463ba3ffc3d500fae4f57073dc192c871046af037bc0df21e9116dd0e0e438421ac01acc06f806fb9e95852723ffc370e1b8203c621460dc2c40890dfa8dfe46af01ac81bde06f9038301c483d2a8c77464b232bc60b4237d18ee8b6e464f812282d24293918ee8fff04e3813900f188efe451b828d8204486fd46ff235780d640def037c835f80e24105f464b22d5c0b482dba149c8c7747ff879d509c879c6149c8c7747ff879981dfc9022437ea37f91abc06b2036e81c4814ee9e2920ab198118cd1e293cbd05b946a721aa5198e0668069f81a08d64c293918ee8fff0f2903e79207a86fd46ff235780d6406dd03891056820023ffc3c800fae457386e0808dc846d422e01178320288460203240b1198c844a0663819c04534181018ee9e3c08c88c968527230590e108d6606df90ae82928a4e82dca31d919fe86824663819a01a7e0d5603548170933020642430a0c67852723ffc192e1dea060b21c191c1c870846af01ac01acc06bd037e81b080e2a0dbf06fb840f420440f9e477f213903bec0a774497029393a8888df42dd22d7c124c1531082fa17350bb40b4f020023ffc1f5c8ae70dc1011b908da845a022f024593202887e04230229d3204647e149c8c7747ff828dc193e051c03c622db920be9ada05ab06b08e2d429390b748c7647ff82ef83aee0efe42720768c3b988a27051b814680f1887994d6d06b8d127c1ac20667025fd0d1c06ac0341266040c848668052f21aa4194e319a0b748fff0ed683e7937b085d602ea0770d3b826dee16dc9bee2a6305a2020023ffc125c1b820237211b53708045a022e011780f329901427aa21181b5c902c46af0245c0d7a417e149c903d437ea37f91abc06b2036e81be41afc1d4414ef0fff05af8767c164e3e7a149c87fe07ff8155037b085ce0ec3a289c146e051a03c621e6535b41ae34d61033380d080685034701a900d580bff0cc08674452f429392a628715438b21ac01acc06de070701b4014ee892e05a783ffc1f5c9ccd0dc3878c852723ffc204485fa02fa81bf51bfc8f9e46af01ac80d9c06dd037c81c240e280d7e0eae2271c0f188a37053ba149009ba105f426a21688094854ca149c8c774eab2327c0a381b4616dd08df452723ffc14ee892e0ea2a249820be848105a783eb9370405220237211b50f44845e373f0a4e45b7216880a48417e1ffe1bd342aa0749d0a001d394e8b0141877f416e91ffe1d250db026f050d7a8a0f0281014101abc07de43d121e650e0c070d031ca6c210bc4305e3a446efa365c1736149c853905371b6087ff82f38392c1d16077f224b8e8cc16e917ce0bde0b9b0fff0e54874183ef42939204489cf037ea37f91abc06b2036e81be41afc07120de082dbd0b7099d80de18a77852723ffc097a04e40e75a14d40a721bc1435ea2c981abc0dae0383073d8395c3eba180c305a0b748fff0dc1011b908b40c1645df06f610bac05d4027a9b858527231dd1ffe1bb30da2872b81f5c9b8703c62735d14be0a37051b073690b5205a80cd6105f85b7a67bd180e305a149c9cc705b7a1be90df886b0035a036780dc00a7742dd23059177c1bd842eb0137426a429390b748fff02d4872cd182c8bbe0dec217580ba81bf042d10417d0d7a859006af0714c0dba07a242910a77860b216e9177c1bd842eb1bea83020c1686af06bd82dd22ef80bc02b7e149c85ba45f382f780b9a86fd46ff235780d6406dd037c835f80e241bc105b7a16e133b01bc336150cce323f0a4e42dd23ffc14dc0a6f0533871e40fbc85f905f382f78142e0efe42e6a1e6509c806fd46ff224b81abc06b2037c835f80e240b6f42dc271641f5c9b8237090a4e47ff8317838c00efe481121424142c06fd46ff21e890f32892e0593035780d6406f906bf01c4816de85b842d28167838b21b7a1f5d05ba425e8139038ae8bbe0dd98c168dc38fae8dce8c77825085c282dd26f610bac05d4387d0fff044f82b9c370e078c42d48417d0d7a8d5e035c01b38135c887e02232229d104c06714c80a333812cc04b2323f0c7747ff824b8164c1c234383238390e108d5e0358035980d7a06d40388036bc1bee0b6f42dc270a4192c85aa384b0fff02d10417d16ac1c114dc10fae863ba3ffc182c9bec464306fc10b441c0c46af036b80df20b6f4dc8a35f90d6406d50e08a6e08dbdc3ffc08dc9b84022d06e283ccc29391ffe06bd0378037981c2e105f457b818101f5c9b820236a6e10118c079942d482c5d0a1018ba31301bea11bc9ada0d71a11d1199c045c028b011040cf4121a0b708650437d21ac038ac3ffc36f688df463ba3ffc370e078c4603832590e208e2746af01ad00d9c06f90360026b916de85b842449b4682dd22fdd0b9a870446af06fd863ba3ffc1f3c9bbe481ea1bf51bfc8d5e035901be41afc07120de082dbd0b709b91374308df4cee0c778527224bc0930417e376c8a4e4497812600a72105f435ea3578cb94293936c08a6e373707064384235781acc06bd0388037dc16de85b84dc89ba28673a33b9198e066a06ab01aa83302319e18ee85a8192d0550082504640233102c85ab016a8ced46e2d0c1887064384235781acc06bd06fb82dbd0b7085a2368d0401444f81119106c08370bb31b720c190a4e42840275827a46b6836b46b8e0f328591045f046e8673a19d5198e0cce0663033bc0ce265920c083eba299a88cf03120152808da8b0e4673a331c69bc31dd0e0c870846af035980e200df7064b216a05b7c10d07cf4265c0802889f0270a26fd0854227a111c13861ffe6d5e149c8c774da221c190e109b26362b1902368505e905eb85c28453219c1198e0694034a815782b5416e90df28df646af01ac80dfa0e1e02e6a186431d41019198e331a0b52417e09cc293a149c84e60c1908de457382299114e844a309f0cc70d210af70b150400469fa1a851a8c8cc70667019a819ce06690236a1019084008c730a50a4e43011b0986a721aa5198e0668069f81a08d7f4237d149c87064384235781acc06bd0388036fc1bee0b6f42dc267600b44105f44931b0a8c2e0e0f86af035980d7a071006df837dc192c8b6f42dc2196433b004e614ef04e6182f05ba463ba18e50c748628030d030d8cb8c30d82e6c2238453417942e6c16e512fe897e4250012c42e1429390b748c7742730653c35cc05cd43010305d0e0c870846af035980da4071006fb81385192c865916df05460306265302b3410010ccc0681035086b35334e097f44bf224fcd674100119de86784d6426afd198e0cce02f4024fc19fe066604bf2259c203416e50d0206a10cd3864c02e1416e50cf09abf4667012800d42170a11bc8495024b04748677a19e1198e0cce067f81a84334e25fe31d61c421abc071006038c96844709be83831a128d390c778603032590e2099e546af02d580df22dbe1ffe19b80fbd0ffb42f607d5852721c810a3068360c08305e336a3f7e11be8a4e42d50149425ee04e142270480822204d68200210c8ceec16a8180c135426cd0a4e4d1f81398d2841ac81c3c18e60a4c63be080285ba42d0018310e0c8e0e46af01ac00dfa06b906eb01c5434f805cd425c81049106c041e0ad10a4e42dd2227c09500baf02ec012980ca08568428e044585b7a16e116ac05aa02d00679464b41ff81ffc0fff033801a580ae8229e0d640d7e06fb1034863ba1c191c1e87084810235780d640d66073ba1c401c3c0df7031d218e516de85b8432b1a13830c868a43044659d0d640e1e031d2183111be8c77470721c21344886b006b3032780db80df7028ea12282dc4237d149c8c7744e70659d0d640e1e031d218310e0c87084d12235781acc0a36064f01af40e200df702402325916ae2dbe0b748dfe070f017350bc418e6149c8c7743832383d0e108d5e0359035980e200e1e06df837dc0c748a7745b7a16e10cb2064e192d1a02149d0e0f481021ac81c3c67de080288df452721ff810ee043d073721c81139c060c4cdf84d684e7060c846fa293918ee87fe059b83f5d1e3c85b844e70672c6fbc16e918ee8610031d0ffb82dd231dd0bfa18221abc1c36149c8c77437ca1bf11abc06b4038801b80192c8a3714ef08df43882389d1abc06b4037c81b00ce4416842404217c203424980cb2105f42d10c96846fa31dd193e048a064b22d5c82fc18082e6c2379127c099e4ce484d18caa236fd1acc07080c1919bd132d048042d085b883882357838341278127c0720426aa18311b3c86b01c1d0a3f309f078142f607d083bea17b03dec3ffc1dfc85ec1f3d078042f60f9f877b217b07ab41ac0363416e10df486b006eb0ace864b21b010d68389e0d6465d20d641b9a0b7285e805eb05c282002237918ec8fff069fa1a85198e0cce068f01a680d58198142cc016680f008aff42c0a17b017ac04140a8b0cc71a7f05b945e7817a82e14237918ec8a5e428b028b808e8864242248194808a284cd09b5192218ed0d5e0e21040042dca2f3c0bd40430043301709080c8d464335066985e305cd87078c1786030c968383060c864b217350e2486b21bfd040142dd224dc328c86ca43590383c3064183132981592080088de457386484114c88a742250101910fe11d232961006251a325a080088de421d021d8228c194464b4237d149c8c7742880144453bc16800c188ace4b698e0e826521325129c6502182e8600192d04014527216e90938075e44e7898f84b78412861b86508265261104c7c293918ee86bd4360235780d6806f9071382db9197e325a0d5286681a4d04a012ff0642432e028b852f41860318c1294209431d91a2c8d174663819941a9c0d570633232dc886c2b9c0890229a080085b9433301a040d42040644bfa12882e142a1c2e1423790b7284960297011d119de86784663833381a9c06a106332319d188c0c2e0b850cc64a5aa331c196e0d4e18cd0cce0ce304004573817b031e28cff4340a3419198e0cce0335033180ce20d2702032229908442abe0bd825fa0a48293a18ee87100717180d85b7a357837cc1005085c086e041701064105e18e2049718d48527231dd26080c1745b721c190b400d5e06c301c401c5c0c96429305fb032d41ff81fec0736077301ed80f920fd603fb03e9d319216a216dd05ba463ba1ff80b3c05a002c8861d412dc189703fe262b80b9a86fd437f237f91bfe903a46af01ac00d640d6606d701b741c5e0712036b058ac64b4100111bc87fe02e7012d40f4a988f0a668628d198e0ce730f3040042dca33181a1e0d16069f8101909d005c242330311c27cc1ac06cf431dd0b280b6f4c3da1be5189e0d5e03880c968200216e518ec8ffe0c25a233c19ce8cc70663034581a6e0d3e069f810190b84854c031282c3909f48654169d0b6f4c2e86398236a11b908cc045c204d0a4e42dd231dd0ffc0a0f0281014100ff887a543cf212e0148c185f02e6a1bf91bfc86b00359038bc0e240c964314065a861b0616c2ecc37d90d64387a18ee87014381235780d6007100387032590c5031be11bc8671033c184e82208474823a21104228c11382b94100111bc846e4236a117008bc08ce204d084f082504014527231dd142c050c02980299c130c18224376a1bb91bbc8d5e0358035980d9006f9038081c241abe06fe038881b100e300b6e45b7a1680192c865a4b02016200824844c124f0401463ba58e830108d5e035a835dc0df20b6e42d0011843018041246afa1ac50d6006b206c3838bc0e2417ec032d0c968c04a15880ac220fa089c15c608028c774357036181b2e06d20388038b8082497ec032d032590b400b6e437d21ac00d6c06bc038501c54bf9c1198236c11842a648a8f041f21138110e099709c3044e0493a16242b94100518ee930409830305d16dc963a0383238391c1e85a006af01ac00d6406ae037e81c401c5c0702038501b2808249604192d0401446fa29390b748c7743ff05c750a200511028901c940e8a0e8e03d481ec01edc87b9047701914249a1304098305d310b3c17974280028580a18079647bba24b80b2417980bd08305d2f3c87064707258e81abc06b0035701bf40e04070a0209225b80b9a861d2bf305fa07aba10d0ae44305d1c1e86b2036501321085c5722098044922f00978c22490401460ba1c191c1e8d5e035901ab80d9413ce0993040142dd258e809840c174383235780d5c06fd0209225b80950173608028a4e4892258e822e60c174383238391c1e870846af01ac00d640d660357036bc0e0406ca06df8104909948a774ba9a10b82722082f020c812501eae84f102eca16440f2c8c270282022f808dc8ce7433a2331c0cca0d2f069b016050b082bda0b749173060ba1c191abc06fd04b705cd852722db90b688a6f08b99743862385c289cb858e84c741870a49410050b748c174383238391c1e870846af01ac00d640d66035701bf40d720dd606b781b281b7e172802e6a5ca80824896e0264a10604c7c12e4272e13260b74889f0b92212a08484227c131e84ca4b1d04e4408708a8f225b0401446fa29390b7487fe09c483fd80e6c0e6e075703abc1dcc07b603e483f581fae07f60a3f057e112be163a0b4f85ad42d8c041244b70173509500a8f0b7d229bc16dc86f946af01af4b61c5b592d848401446fa29390b7487fe05e702fbc0ba80bee07d3a1ff12d480480435ea1af91abc06b006d701ba80df20e2f02b422db90b68841a024a014c80a6a0b1e032d213d408680a0f061f9447846fa5ab92da45b0e0d60375a149c8c77435ea1b011abc06b4037c81c501c4e0b6e464b214d4a98c237d0d5c96b20d6316a409010401446fa5ae8090092f7437ca35780d5c5ada08028d7e435901ac42d5c104a11be86fd46ff235780d6406f906bf14778200a237d151e16a4024021af51abc06c80375051fc26544bdd110c06fa4358037582b44100511be8a4e42dd231dd0ffc059e02d081680090086bd435f235f90d808d5e035801ac80d6806c806d701b740df207010384838bc0d6206d506ff0389c12dc0412464b21735104c065102540595416de84940299014d414de065a4b3205811085c086e041783e9d0b220c4f03ff01ff1141e058403160533413ac04f10f3d05ba43ff02fbc0ba80bee07d3a1ff1164c04340507816100c5814cd04eb013c83cf41ff8163c0b660b1ba2fbc17dc098707d3a1ff1125c0c76421a0283c2c568584022d011b919ce86744663819941a5e0d56069b02bd80c8486150b0304014216810a82b9410050b74882604b70173509501604421702618105e092e02ca02379149c87fe03fe2283c0b0814cd03cf2582014ee865a428c030fc0c580b0f03c921e950ae489c704470583c08dc846d422e0119808c81044481204748673a52b1198e046606878345809d013e6149c8a5f052382758278c1329149c85ba450b014300a6004c0030e819690bc805cd454785d98200a237d149c8c774abe84f9d163c15bd42cf016840b400480435ea1af91afc86c046af01ac00d6406b4036401c040e120e2f0358837f81c4e0c964ae3810492ba804c94264214c0083c12590cb50401452721ff8085c041804c7a24b80a000a16028601e790ff88584299b0a4e43ff04e5c09928500050b014300f3c87fc449714f18200a237d149c95af024021af51afc8d5e035901b200df206b105b7229bc9e841005149c87fe024c04bdd0df286fa46fb24f611abc06b0035901400142c0530053381ab80e200e2e035e01b080d8c0715036501e79125c13b04200a16e918ee87fe09ca01049107e1397026421298175e079243280271c192c865a458782c9c0ae48fa74447010d0117c54ce08028a4e42dd22f3828ec8b1e0a8da12600b4212f7437ca1be91bec86fc46af01ac00d6406b403570365c0da406fd0388038b80d840d9e06eb01c540d9406e00aa5855650bac148404c724e5c20941005149c85ba42e6a2efc0bc0140a42b92297c2a98044d08250ce708dd05480ad10886285704014527216e918ee87fe0280028580a600a67026301e79125c1530032d032592a6205cd42f0015c9089a04124443026fd135c265e295811ba0c3c1942281616ea080285ba43ff02efc161e05cd4593815c90baa0fa74447015a1086808be02220221808dc879242092271c107e52b211be8a4e43ff012010d7a86be46bf235fd0d808d5e035801ac81acc06b4035c01b200d9c0dae037081ba80df20709038a036981bce0e2f035881b540de20dfe03668389c29da8500050b0143014de079e43fe22db9125c059e02c202c9c299a84341f4f04014527216e918ee87fe0a5202db90b3c05a0064b22bdc297e04124a61817350bac0bee02ea026390ff8842e0417824b8141e05840a6681e7913ce84f544eb2297c0c58196a0c3008be02372339d0ce88cc70332834bc1a6c0af60b030a4e42dd22efc0a4a196a080285ba49cb826390bac05cd45df817800ae484290b1d0c76466321999198e0cce06a701ab00c6486150c850ce7433aa331c199c0cc60338841110880114608028a4e42dd231dd0a64053505b305229101c139704c7217580b9a8be605df817c80cb41491192d046013cd089f0328215200ad084454252061e8467846d8200a1049137e89974443812944d7410050b7485d602ea82639105c15a211be86ed4377235780d6006f9035f04bdc2404100511be8a4e42dd231dd0ffc14154a1385118090086bd435f235f90d808d5e035801ac80d6806c806d701be41c5e0dfe0713816d116de85a0024a014c80a6a0c96432d230fc177e05cd45f78175817dc05d407d3a26390ff884340593020bc141e04f5097e879e8527216e9093005a1097ba2218207406f9437d237d90df88d5e035801ac80d680710071701b081bac06ca0370050ad14be140a45df817350baa15a2080293a8048b220bc4c74100511be8a4e45378299c16de86f9437d235780d6006bd036103758090085a1044302459083a15a2080288df4a028120125ee86f946af01ab80de00de6273905d40ca10a4e463ba29dd0cb4051c192d04014527216e918ee86bd435f235f90d808d5e035801ac80d6806c8037c838bc0d620dfe0713816d116de841242d0014c814de1397064b226390cb485d605df85cd8200a237d279813d8097b812010d7a86be46bf235780d6006b2036401bb80d624f42080286f946fb235780d6406ae037681b280992898f49cb810602094100511be8a4e42dd2285814de0a6705b7a40e80df286fa46fb235780d6006b2035701af40dda06f006f301af00d8406c60365012010b4213a045c304eac09909397020922218879c1005275013a50825040144430107048b41005101c095e42220118848b410050b7485cd49ca0104915ee055202b9210a458b41005084c04280ae5040142540221887a4100510dc44220d7a8d7e46af01ac80d9006b122190401446fa293918ee889f092684c1025ee1306083304d5022e60c1743832383d1abc06b2035701af41ade06ca037304d980b688b6f459b829bc090084c942040205c0870854d055b2158456fc237d18ee936105b722cdc94641005149c8532053781325131e8418027124a31089a075108250a4e429909bf8200a237d149c85ba463ba257c25fc8b3702ce839781d3e0751076b81f080c8805b445b722b7d0ae28b1e024a014d414de0549042b01794111c1334060ba17e8265084340fa1040142dd21c191c1c8d5e035801ab80dfa0dd6020921735151e15920800840142fc817d4204484c203f821bf51bfe87004507835781acc06b406d701c240dac0d670209212d4104c0f4744eb0187009e40f37445f011b919ce8cc706630335c080c8466084b06ed492586ee837ca37dd1abc0d66037e81c20923c45cc97b422f80c30046e4319233b90cd41aaa22d8293a080288df460ba1c191c1c8e0f4384235780d6006b206b301bb40dfa07100717048090d7206dc06eb01c080e140d6f036501b981c3c0dbf06fb81020102e0475094d83a5d257a92d309038b6e863ba2d980b400c964527216e9113e096e0292817350cb492c54286010e085f4227c161e0438056fa42f90ac204c0089385d98527216e918ee889f05b7a16d10928053205378168008700c96421a016440994865a424f017900b9a84a604a782ebc0e828e86431d01450117c050403ae211b90c300674427721994345429390b748c77459382dbd0b68853202d0032590cb485e402e6a15180a9a2ada148e29de25140b272503040142dd215000a82118e456fa49411bbe86b41b4f0401446fa293918ee923e423c024bc248c116d46af01ab81b0c06ed037e81c401c5c1022060ba38391c1e8708435801ac81acc0702038501b281bee0b6e42d0032590a4c065a49292158424b204124226015c90858249e0b749256062b85cd8527212a0131e912e0bb30b0f15bf0bc715bf0a4e42270149027141b491b4c8d5e035801c180dfc1022182f04014527216e9093a044e02920138522dc1b4a080285ba4918a1c410e248d5e035901c181bfc0c174811212741cfc474a080288df4527216e918ee889f08fb048151abc0d97036901bf41c5c1202481101020102e0475060ba38391c1e8708435801ac81acc06b906eb035bc0d940df7090382db90b400c964292826fd0cb48997421c0132118ae04a60b9b089f021c10ad837501c182320305e11be8a4e435e81bf409009022024c01684182e8b6e4384235986fbc237d149c8e7e23b90401446f2237d149c85ba47ff82398122e049508b2217e80bf205f508dc210440938049d038e839f81d8e076842048471022da8d5e035e81201093005a105b7237dd1acc0708182d08df452721c410e228e2746af01ac00d6806f906d301b00137e84804299116b85af830590e0c8e0e46af01ac00da406e206eb0138115bc05480ac9116a08d9046491bac86b007070c16846fa31dd1ffc0511051301ea81eae8f77481121bf90d600da608922138512be04b5044701e810a3c0a060232010d008da8ce74663833d81a2c0d3e0247213e90c4806220b4d119022eb116e0e21117f08b9a100511be8a4e42dd215000a82074a056fa45c40dda848046af012600b4206f916dd040142dd22d7c182c870646af01bf420448a7f02a0856487ff83df822de408a22e02b7e22dc1af60b54325a0dfa8d5e03830c16824c016845b741005103c1022437f21ac00ddc441a11be8c174383238391c1e870846af01ac00d640d66035701af40da40dcf037681bf40e200e2e035c81b701bac07020385035bc0d940dbf06fb84480228a847e088c11078200a237d149c85ba463ba3ffc224a85100288828981d1c07aa03d6a1914137e84b604b7010490b9a84a8054781765225a850c224f040145272132914ee882e05b3056885272285830ec2c9c883c237d18ee8511051309bf8200a29390b748937024e01274131e8530137f0401446fa3ffc10ee043c021f0395d20cc857045af815642b2c197032141005131e84c9420c010d820944415169e419a080288df42dd23ffc21f20480487d229fc0a820f7e42d0856485a790728200a237d08200475085410ea8264220bc48b410050b7484b604b7010490b9a8886054785688200a237d20be8480440f81cf80e920e9743aa81d680810081721bb05a0192d0a4e42dca16e9113e0438021a042b4217c85000284814300a600e8743ae2147808c8046d4673a331c19ec0d16069f81239111c04e244af825b809f485cd4623817382e1429390b748c77444f813250994896e02e6a12980bb0094f0222815a10b400c96428e8149453bc29390b74889f053782d9884a4100511bc88df4527216e9113e05a502468419820e4105f42402207c1d2e8408040b8423514de0b66021c013250994896e02e6a12980bb004450ad10a4e463ba2db90b400c96432881494149c85ba444f810e008681079053ba13250994896e02e6a1298129e14761ffc05000236a339d0b080cc7069f05a68527231dd09300b6e42d08168820b68abf064b214c015be8b0f0cb50401446fa10f0087c15c6131e89bf42690997846fa3ffc1cae074d090108df4527231dd091405a2053ba149464b4237d1ebc072d03a704808302076a830207c083020eff882481df40ebc103d0efd05ba42fd017d41d9c07bd0b9b040043ff03b980f92101a2040103a0811060c82dd217d017be17360dfa8dfe46af01ac80df20d7e038910198200223791ffc076e03d881f100fcc409a080088de47ff83b3c0f5807be023a210190cf08cce0ccd05ba42f81007838321c211abc0d66035e81c401bee08df463ba2dbd0b7085a002d08325916ae12020b7486ae46b3a35780d680706038001831182c8bbe02fa85cd820022379198c0cef020323d3c0f8211d2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20512 24607 == neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 107 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 107 ||| pos 118) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20512 24607 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 107 ||| pos 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b76 : f 76 = false) (b87 : f 87 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b118 : f 118 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 85, 152, 175, 212, 215, 236] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 106 ||| neg 107 ||| pos 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b42 b76 b87 b106 b107 b118
