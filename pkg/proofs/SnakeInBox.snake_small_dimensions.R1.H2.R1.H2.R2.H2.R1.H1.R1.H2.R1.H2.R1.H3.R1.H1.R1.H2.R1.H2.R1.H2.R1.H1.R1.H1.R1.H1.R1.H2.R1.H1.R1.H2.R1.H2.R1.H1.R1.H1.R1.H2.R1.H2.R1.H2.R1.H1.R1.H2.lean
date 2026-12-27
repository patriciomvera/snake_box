import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 4496334851))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 110512261111943) (leaf 110512261111941)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 118482109776551452888604806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 25840603766799))) (.fork (.fork (leaf 113810124955783) (leaf 120294539230241169366663302)) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 1187857))))) (.fork (.fork (.fork (leaf 44531361898509) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 47830836371463) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)) (.fork (leaf 86322065875085) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 123708011454623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 99517145063557) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628003266567) (.fork (leaf 100616656707719) (leaf 127005875314855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104984289447)) (.fork (leaf 128104984289445) (.fork (leaf 128105521160357) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898317) (leaf 33538124849165))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 25841409253391)))) (.fork (.fork (leaf 34637770743823) (leaf 34637770711055)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 1450033) (leaf 35737416622097))) (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 64325524299827) (leaf 64324987297813)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 8657575999) (leaf 8657575997))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 112713432342661)))) (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)) (.fork (leaf 127007083520135) (leaf 127007486173319))) (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 57730333810761))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125705) (leaf 128107668906181)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 120410416455883)))))) (.fork (.fork (.fork (.fork (leaf 113813212455051) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (leaf 121509793849541))) (.fork (.fork (leaf 121509793849485) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 131406606491851) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 132506252353743)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 132506252353737)) (.fork (leaf 64327135158341) (.fork (leaf 64327672045637) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 65426781003799) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 136904298930377) (leaf 142661511833270045606740120)))) (.fork (.fork (leaf 142662397308512430458568856) (leaf 142662397276985583665217688)) (.fork (leaf 142662397308512430458470552) (.fork (leaf 1794139) (leaf 67626206978075))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911)))) (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144474900589715786290544798)) (.fork (leaf 144476007398866557538582686) (leaf 144476007394360208863641758))) (.fork (.fork (leaf 123710025212121) (leaf 123710025179297)) (.fork (leaf 123709890961569) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 7181459523)) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205487591464) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 147498100627510491568734376))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 68726792429613) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)))) (.fork (.fork (leaf 110016824881924623630434348) (leaf 1957999)) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 140203907735783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 140203907735759)) (.fork (leaf 140203773452495) (leaf 149311710744885116767158446))) (.fork (.fork (leaf 141303419363561) (leaf 132507192074417)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028021)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))))) (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775456441)) (.fork (leaf 136905775325369) (leaf 136905641238745))) (.fork (.fork (leaf 136905641107641) (leaf 136904835801273)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607285) (leaf 70926889607277)))))) (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732084845)) (.fork (leaf 68727732019293) (leaf 68727731888189))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825007)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (leaf 70927023808577))) (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4243717))) (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4309255) (leaf 4292877))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (leaf 4243741))) (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 4260177)) (.fork (leaf 4292945) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4325719) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4276583)) (.fork (leaf 4227433) (leaf 4276585))) (.fork (.fork (leaf 4309353) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4292975) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4555177))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 4440541)) (.fork (leaf 4407775) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (leaf 4473319)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4407791)))))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (leaf 1138707))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))) (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (leaf 1138755))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (leaf 1925139))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 483363))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (leaf 1925155))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261241024556) (leaf 11543470124)) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828)))))) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774)))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (leaf 1597499))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (leaf 1597547))) (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))))) (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (.fork (leaf 136353267253326) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))))) (.fork (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23718bb98f5c613162d718be58d5c615f2257184968e5c61b06297186be822e262e316c310b8c368c7ce308251738c5fe46ce30ab91338c31e43ec53a718b618a9c610ca32718609889c63e8a0da29e38c5b3458e316c31a38c35ac48e30b6b1c38c5dac50e31f6b1838c5cac40e308ab1fd8c2aac5f6309ab1bd8c38ec4f6308071dd8c32ec57630dfb19d8c5d34476308cd1ed8c7c345b631f251ad8c368c4b630c131cd8c2bb43d5929b186008c6c619e221b19e988fac671622eb19f108dac6171226b186b58eac616d62ab18bb58cac62e5622b184558f2c615562cb1840d8d2c62fb624b186558ecc271630c011458c38ec61630d3b1058c5cac7e630aab1798c2cac6e630bdb1398c286c76630b991598c2664666331d11198c5f0416813d3186008b4c619e235318702894c6134a393184528a4c6119a3131871d884c612763e31869d8b8c62e5636318455898c615563a3185958a8c61ad6323185ed888c63cd63c3186758b0c613d63431850d890c61712383184468a0c66fa2303186cc880c663a23fd185a08bf46132225c09be8c30044fa32bd11de8cf74416812bd186008cf46132223d1851087d227ba30c0116e8c2a046ba3176912e8c2e4473a30ab10fa44a7463d5a16cc98e8c300443a31ea11f68c2e8417a92ed186008db461bc22bc09368c35ac75a3176b1568c5cac65a30aab1168c206c79a30cab17e04b346180234d18678893462d8638d18fa88a34643c230d19f108834653c23f5194608bd46442237519f0889d46197a3b51843d8ad4614f633518b9588d4615563d5186358b5461ad635518fad895463e76395185bd8a54615f631518ffd885462f563e51850d8b94615b6365195c8899462e9a3a5184668a946141a32518f86889463e4a3c5184d28b1461712345186d1891461826385185cc8a1463d0230518bc0881462fc23f9193c88be46132a3791872a85b524f2316cd1dc8c2fb43d592b9186008ce4619e223918b668f6462d862d918fa88d6465e2225918fa68e646141a29918f868c6461712219186d18fa463d022e918bc08da461aa2269185ea8ea4669222a91848a8ca4617da229199888f24618262c91859282e62692316f51248c3054712316951448c2e6461230c051048c2c947e230c8306094bc461802371184d289c4617323b1184cc8ac462f823311860088c4619e23d118fa88b4466c2235118fca89446171239118bc08a4461aa231118bf0884462d2a0bd49f08cc2045c2329210f9d4d846180226118fa88e8462daa2a1186ea8c84610c20d509108c300478230cf11608c5b34682316c31208cab847023090d1408c5b5460230dd51008c21847fc31fed17f0cef846fc33de1065e49f862dc20b9e9df0c5b3457c3087b19f0c5cac47c31f3b0f564f7863ea22de198408d786117625e184558e78614d60d5094f0c2f6c63c321a10bed487861c763ee1859d8bb862e5636e18b5589b863e763ae18b3d89a8255c30cf11970cd58445c30a5d1e70cc20459c31f3b1a70c22ec49c30cbb1c70c5cac51c308ab1870c2aac41c30e3b1fb0c29ac5ec308db1bb0c5f6c4ec3176b1db0cf88456c33d6105c44cd8617a62361852985f2a7ac30c0116b0c5e0454c13561860089586197a3961843d8a5862e5631618635885863eb63e6185ed8b9863e7636619d50899862f023a6194308a9862d9a32618fa8889861aa23c6185ea8b1863fda09149a30c364c16e5246186098e1862fda1eac9430c5b3460c31f511030c35447f430bd517d0c30543d5937a18be2821924f4316cd1dd0c7ab457430d0306fa4ce862d9a23a186ea8f6862daa2da184a88d68617da091492d0c2fb42da939a186ea8a6862daa31a184a8824524343172b1f50c22ac5d43087b1b50c22ec4d433081065e4ea8619e22aa186b58ca863e7622a185c48f28661022ca184148d286111a24a1865e8e2863e9a28a18b3d8c2862d560b3a9050c5f843d313f2184f282d525e430c011b90c5b344e43094d1d90c22f45643087b1990c5cac46431f3b1e90cc2045a430d651a90c5d9416a92521909085b5272430d6b1490c5cac6243087b045e48486171a0da29f10c20a45c43088d0fa64d8861802262186788e88614822a2185888c8863e22222185c08f08661022c21845d8d08611562421846d8e0862fb62821848a8275260430d711010c7a4c2da53fc184898248a5f830c011be0c26644f830b991de0c5f04578309e105a04cf063f060df491e0c34141be93dc18b698b7063df235c18f4985dca4b830bc10fa44e706180229c18b668c7063ea221c185948fb062e522ec184c08db063f0226c18bf08366275830c011560c5b34658309991160c2e64798317c11660c7ab469830b411260c3854103938c18f868368a51830c011860c33c441830b111fa0c7c441ba92f4186788dd063ffe27418fa38ed062dce0b8895a0c33c466830aaf11a0c331c7a8309e705c44b50652823541863b895061b2e39419620829da528316cd18a0c297442830cd71f20c23bc3d592e4184008d90617fe2641859b8e9061a3e0c809520c20f42ddd32419f808890677023c41984082af2588316cd1a20c26743d59244185ff8e1063ffe28418b9c8c1063e7220418f7b8fe062f6e2f818bac8de0612b227818f5485b7277031f3b15c0c32ec6703172b11c0c2aac7b030e3b16c0c5dac6b031efb1180496061002398184788a6062ffe3181841b88606135e3e818ff78ba061a7e2a809b40c5ed44d0308751d40c5b8c1b192a8187048ca061902228184198f2062f260b929640c2b3469030b151240c239471030c751440c7ff4125930818b66882061b3a1eac9f80c21ec5e03167b1b80c5cac4e0316ab1d80c35ac56030afb1980c2cec46030cf11e80c5b0c5a0308cd1a80c33344a031f0d1c80c223452030da31880c7e34171121018b668f80616562e018f558d8062e56260184d58e80610f62a018b5d8c806157a2201845e8f00619da1eac9600c2004680308f11200c5a4c700317d31400c320460030a2f1000c27bc1c11) (ReplayFast.packedGroup 6 0x2fb984b38dee614de27b990f08eee653c22bb999ec8cee67bb223b986028f6e61c0a2db986828d6e6134a25b98fa78e6e62d1e29b98bb78c6e6119a21b98f988fae616fa2eb9867a8dae6647226b99e9c8eae659722ab9865e8cae6617222b9843d8f2e6673227d8965cc297469733081125cc7cec7173172b145cc7f6c1be930b9865e882e610f63f39853d8bce62e563739855589ce616563b39850d8ace61076333986cc88ce65da20df49e9cc32a45a7316991a9cc21e44a730cbd1c9cc2e145273087b189cc31ec427309f71f1cc5cac5c7308ab1b1cc31ac4c731f1b1d1cc2b64547309551b084c8e616e6223986c98f0e63da62c398fd8835c268730c01121cc32f47073087b141cc29ec6073172b101cc2aac7fb30b2b17ecc286c6fb3333105cc49f662e563bd986358af663e762b9899ecc7d3447b309a51eeccf8445db12dd98bf285a826bb31fb112ecc300c73b3177114ecc5b4c63b31e931f644876615fa21c89f6ccd1843da52ed986008db662d9a26d9865e8eb6610f62ad9853d8cb662e5622d985558f36616562cd986358d3663e7624d9850d8e3663d5a28d99bac8c366168220d996cc8fd6617322f598be0826626eb3081913accc74417313b598b668ad6617fe3359966888d6615fe3d5985138b5661c4e3559858b895662e2e3959859b8a56618de3159868f88566157e3e598b5f8b9661afe365995648996673323a5999cc8a96660b232599e2c8ae6244b308ab06ed4f16619e22c5986358d16679920a6a922cc33c470b30b2b142ccbe64195530598678881663e763f99865d8be662e563799855589e661c763b998bb58e32257332d990f564ce661802239985308f6663f420bd496ccc5b346b331f5112ccc7fb44311399986008a66619e231998b66886662d863e9990748ba665362369997f489a66111a3a998f868aa661712329986b588a6616d63c998bb58b2663ed634998b95892661156389985558a26613563099840d8826619b63f198fed8bc662ef63719840389c6619563b19865d8ac661bf6331986d188c6664323d1985a08b4663d5a35199b0c894661732391986cc8a466164a311984908846618263e1985f68b8661b2a27a09b0cc30044c330de11d0cc5f04543323c104cc4c86663a2221985cc8f066180a2c1986828d066164a241986098e06619062819870a8c0661bea20198b6a8ffa61caa0d9497f4c30046fd30cf113f4cc7a477d30b8915f4c35ac67d3176b11f4c5cac7bd30aab16f4c206c6bd30e3b12f4c32ac73d31f4d14f4c2694766131e98600887a610523ee99f108bba61c7636e9849d89ba61a763ae99c588aba62e5632e9845588ba615563ce987028b3a6114a34e98595893a63cd638e986758a3a613d630e9850d8a0c241d30c1d1fb4ca3245ed30a751bb4cb8a44ed317891db4c20a456d3088d19b4cf88446d30e3b1eb4c24ec5ad30d3b1ab4c5cec4ad3172b1cb4c22ac52d30aab18b4c26ac42d30b2b1f34c226c5cd3099b1b34c216c4cd31f3b1d34c2dec54d30afb1934c7fec44d30ceb1e34c5d6c58d30ddb1a34c25ec48d317fb1c34c286c50d30d5b1834ccca440d30c011fd4c5b345f530bff1bd4c7ab44f531f9d1dd4c2bb4575316ed19d4c317c47533a711ed4c2f545b530d251ad4c21444b532b291cd4c2d0453530d2118d4cc744435317a11f54c7a645d5331711b54c38e44d5317c51d54c5f3c555316e11954cf2a4765122a98b6987dc2795308f11654c2ffc695308911254c2e4471530cd11454c2c3c615308d31054c8f247e531e931794c5dc46e5317d31394c26c41c113b2984f283352565309911a244cca62d86232986028f4a61c0a2d2986828d4a6164a252984528e4a67c52292986098c4a61b4621298b7e87d8a7c5326090b664b8a619e2362985c4898a61ad63a298bb58a8a62e5632298555888a63fb63c29865d8d0a2585316e1062f4d0a62d9a24298f568e0a63f3a28298bce837d260530ac31014c5a4c7f930b9317e4c7a4c6f93179313e4c7b2c77930c2b15e4c360c6793167d049148f262da63dc984e98b7263d2635c98bc9897262d2639c985698a7265c8231c985488334243930cb106bc4fb263ce62ec98bb98db2611720af89364c59a42df93ac98fd885dc255930cf11964c2f6c459317db1e64c5cac599308ab1a64c38ec49930b6b1c64cf884171128c986788c3262d9a20c98b618fd267d122f4998248dd26769227499a3882e22769316cd15a4c20a46693088d11a4cf8847a93099116a4cee046a930e3b12a4c24ec72930d3b14a4c5cec6293172b10a4c22ac7c930aab1724c26ac6c930afb1324c7fec74930ceb1524c286c64930d5b1124cd12478930d251624ce6c474e1344986008912657a238498fa48a12617821e989824c300440930cf11fc4c26945f1308a51bc4c23344f130e3b1dc4c24ec5713172b19c4c22ac47130d6b1ec4c33ac5b130ddb1ac4c2e244b13088d1cc4c264453131f4918c4c388419a9218986a882f527d130c011744c33c46d130bff1344cf1c475130b891544c20a46513088d1144cf88479133b811644c38ec6913093b1244c34ec7113173b1444c5cac611308ab1044c2aac7e1309ab1784c2cac6e13089b1384c266c7613085b1584c2bec66131ffb1184c5fec7a130a1b1684c356c6a130b411284cc74472133df11484c301462130e051084c34147c1317cf1704c393c6c133a090f7f4982615da0c829d04c5b3454131ead1904c2b3444130bff1e04c59b458131f9d1a04c317c481316e11c04c2bd450131fb11804c300c401317711ff8c5b4c5fe30bd31bf8c7a4c4fe30a531df8c262c57e317cb19f8c24b447e30d7d06c14f7c618022df185668d7c62d9a25f185ff8e7c63d3229f18f568c7c62cda21f18fce8fbc615da2ef18b768dbc62f3a26f1862f8ebc617aa2af18f7f8cbc62f4222f18b708f3c615ea2cf19d388d3c6198a24f186928e3c662e228f18be28c3c62f9e20f18fd88fdc618062f718bb88ddc62da6277185e98edc63d262b7185298cdc63ce6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x293584b98c4d619720bb8909ac7a4c13153e358bb98b8d63d260d729b1ac2b344c6b0a1d1d1ac347412592a3584008c8d611e2223585618f0d6138a2c3586128d0d61b8a243591fc8e0d61c12283584918c0d614a2203584ec8ff56161a2fd58b488df56190227d584ac8ef561582094895eac23c467ab0ac311eac24947bab084516eac31146bab0e0912eac248c73ab0e5114eac2b8c63ab0cd110eac296410713ed594d282b0a5dab172b057d4db56100226d585668eb56143a2ad5868e8cb562ec222d586708f356125a2cd586408d3563f1624d585298314a71ab087b055e4a3561bda1eac986ac29ec197920d5853d8fd561bea2f558555820ea6eab083d0f5649d561b463b558f568ad563df633558555832ea46ab17910baa4f55618022d558b668d5561652255598aa8cc5272ab0a9114aac394419a13155850d8855615563e55853d82af25cab0abd1b2acba5416a9265586408e95619220e08952acb254180132559bd08368a44ab08011e2ac23c458ab0a111a2ac384419a1245586788e1562d86285585428c1562d0a0864902ac33c47f2b16c317cac2e246f2b0d6b13cac7dac772b172b15cac26ac672b0e3b11cac21ec7b2b0dfb16cac7d346b2b1f0d12cac368c732b0b3d14cac30f43ced31958f8688656157a3e95846a8ba5644b20c7a9b4ac5f144d2b1f031d4ac7f7418252a9587288ca56190222958bf28f25610e216a0964ac5e64692b0b99124ac25a44a29389584b482d02512b0cbd184ac7f741b45209584008fc5611e22f1584e88dc561ba227158be88ec5610ea2b158b8a85ad2662b0c01118ac5b347a2b1729168ac365c6a2b1f3904cc494562fd20b409c8ac365c522b1f391ce04c4562d86211586b58f8563ed62e158b958d85613562615871d8e8561bf62a158fa68c8563e260da2910ac2004782b08f1160acb394682b0c81120ac5f94702b0a51140ac8054602b0af11bf248056159a3fe593528bf967eca31a49bf2c20044fcb2ce51df2c320457cb17e519f2c21c447cb0c511ef2c5a845bcb09531af2c354c4bcb0b531cf2c5d4c53cb1e9318f2c364c43cb17931f72c214c5dcb08d31b72c27cc4dcb0d8b1d72c9d9455cb088b1972c2b4445cb08951e72c263459012ce585618d3962d2624e585c98e3966d8a28e58f498c3962f2620e585fe8ee927ecb179317b2c2fcc6ecb0b8b10e249d9611e23b6585618ad963ffe33658fa988d9615a63d6586798b5961856356585688959619a2396584918a5963d2231658489885962cfa3e6586228b9962f0636658492899963d963a6585e58a996159232658f498899610a63c6585858b196131634658bf989196590208949c32c33c450cb081b1832c286c40cb172b1fd2c2aac5f4b0d6b1bd2c34ec719127a58f5482262774b1ecb15d2c30ac674b092311d2c244c67893da58f7c8b6962df235a5851289696117239a585be8260a534b0e131fe04c69614a221a585ff8fa9617662ea58b398da96119623449352c23c4754b0acd1552c2b0c654b0bff1152c7ffc794b1ecd1652c2f94694b1ffd1252cb894714b17931452c2b4c614b08331052c2ecc7e4b16731792c2d2c6e4b0c2b1392c34ac764b23f91592c3344664b0e091192c7e647a4b1edd1692c29246a4b0c491292c7f64724b0bd91492c2f74624b0a251092c248c7c4b167d04b14b896158636258bff8989617e63a258f858a8961896322586e588896112a3c2584768b0961706342586c18909617ba382584898a096166a3e449812c2004404b0acd1fe2c2e4c5f8b16b31be2c2e2c4f8b0c811de2c2264578b0ba904964cf162cfa178291e2c266c3ff13dc584558b7162dd617c89ae2c24b44b8b179305c54e716159a29c58bf28c71617d221c5844a8fb1611ca092c9762c25f4125936c58b4989b1660523ac58f498ab161c2632c58f6582e0a458b16c31e62c206c598b0a1b1a62c5cac498b0aab1c62c2bec518b0d3b1862cad141b4520c5840d8fd1614362f458b958dd16155627459ca28ed161a762b458f8687d32668b1f1d0f8c48d1647f23d458fcc8b51617b235458fec895161b8a17dc9ca2c5b0c528b0afb18a2c7fec74f121458b95838ea7c8b0bb51722c248c6c8b0d8d1322c20ac748b0d930f454a91612c2324586f088916570a3c458b668b1162d86344590f089116197a38458fa68a11610f630458f86881162e563f858f9d8be1615f637858ffd89e161b463b858fe289182570b0bff19c2c289c470b0b371ec2c31bc5b0b0d1f1ac2c2afc4b0b2985062f4e61616f208c494c2c23d44d09318584008861619023e858b498ba163d2636858b698ede24d0b08011d42cede4550b16d31942c7a4c450b16931e42c254c590b0c811a42c2944490b17e518824e2162e562885857d8368a610b08cd1042c841411853f058b668bc162d8637058f5689c1611763b05865d8ac1611563305855588c162fd63d0584038b4163df6350586d1894163f8a390586098a41616060e189882c5ec42d412105869d8f81615560cfa9702c30046c0b0bff1302c95e4740b33991502c2d04640b0b2b1102c5cac780b0bab1602c206c680b0e3b1202c21ec700b17991402c2334600b0cbd1002c25847ff30a7517fcc289c6ff30b1713fcc2cdc77f30c6f15fcc347c67f30abf1d7c48fe611e23df985698b7e6106636f89afcc5a441c1125f984788e7e62da629f984e98c7e63d2621f98bc98fbe62fa62ef985698dbe61c1226f98b488334275f30bff157cc5ffc65f31fff117cc7d4479f317e1167cc345469f31695127cc2f5471f30851147cc38e461f33b79107cc274c7ef3179317bcc2b4c6ef30a0b13bcc5f5415a13b7984008ade611e233798fb888de62ee23d7986988b5e62e6235798bd88aa024af30c011cbcc2f6c52f317db18bcc5cac42f308ab1f3cc206c5cf31f2b1b3cc5e644cf30da105a04e9e618260da2953cc2ec42ee1327985b9821e244f316cd1e3cc5fb41c312c7986788d1e62d9a24798b618e1e617fe28799dac8c1e6150a207984c28fee6108e) (ReplayFast.packedGroup 6 0x2cdd84928d3762e5624dd84e28e3763db628dd85ed8c37647f220dd862a8fd7610a20dd497aec23c46ebb0afb13aec37ec76bb172b15aec26ac66bb0e3b11aec7dac7abb08cd16aec7a346abb178d12aecbd0472bb178914aec382462bb09c510aec39447cbb0db10b644b9763e720abc9b2ece9744cbb3635110a4e97610022a5d84c58c9761716225d8fc58f1763d262c5d8bc98d17614a6245d8b698e17618a6285d8bb88c1761902205d85908fe763d6223f897cec7ffc6f3b166d13cecb074773b0ba315cece474673b31f511cec7fdc7b3b093916cec7ffc6b3b27ed12cec7ffc733b2a9d14cec277c633b25ed10cec7dec7d3b0cfb174ec5cac6d3b0aab134ec35ac753b0d3b130e4aa7615c2329d9cd688a763e3a3c9d857a8b2761586349d905689276765a389d8bc98a27615a6309d8b398827619e63f1d86158bc767daa371d849189c761b8a3b1d95ea8ac761706331d8f6588c7617963d1d8f498b47610a6351d84c5894763d662e6c9c8ec7ffc523b087b188ec59ec423b172b1f0ec5aac5c3b0d6b1b0ec2cec4c3b08cd1d0ec3334543b0c8d190ecbd04443b178d06af4f0767c0a0a7a960ec5b0c683b1fff120eccfb4703b087b140ec59ec603b172b100ec5aac7fdb0afb17f6c2cec6fdb23ed06d149fb62cee3bed8f9c8afb65bda0cbc99f6cb7b4167923ed84668f7b6171a0d5e96f6c7ffc6bdb083d06af497b62d9a39ed8b618a7b6118631ed8661887b61a063eed8f768bbb6167a36ed843d89bb62cf63aed8b958abb62d5632ed857d88bb616763ced86d18b3b61ac60ccc9a76c5b3449db16c31c76c230c51db0cc31876c2c0c41db0cfd13aa4fdb62d862f6d86918ddb6191a276d97a08edb67c9a0b3c95b6c5b3466db1eed059e48db63fda1eac9eb6c5c0c3d592d6d99668d5b6150e256d8b9c8e5b663ea296d863d8c5b616d2216d84558f9b63e360cd89736c2b346cdb08991336c7c6474db1ea91536c2ba41259326d8400889b617263c6d8b598b1b61716346d9056891b67d6a386d844c8a1b63e32306d8b54896b240db08011fd6c5f4c5f5b08331bd6cecb44f5b352d1dd6c7a4c575b179319d6c3874475b16a91ed6c32cc5b5b0b931ad6c7c644b5b09e906404e6b6635a29ad8bc989ab2635b16b310d6c2e2c7d5b20ad1756cfad46d5b0ae90f8c49ab615a63aad84198aab6141632ad971688ab61ca23cad85698b2b619e634ad8505892b6185638ad91fc8a2b67daa30ad84e28e732415b0acd1f96c5acc5e5b0b8b1b96cfad44e5b27a504964ecb6159a2b2d84198ccb66a5a232d8bc98f4b63d522d2d85c5824b26a5b17d31296c20cc725b1e931496c5e4c625b0cb31096c2e2c7c5b3eb5044c4b8b611e2362d85ff898b62ffe3a2d8fff8a8b61c12322d8b488fa32445b0ac51e16c23a4585b1f191a16c32cc485b1e931c16c79cc505b17731816c22e419f1202d86d18ff36187a09d697e6c31cc6f9b1e93065949f3610f631f49de6c9e342d852bcd861e8cf361b4623cd857d8f73669ea2dcd8b958d7362f1a25cd871d82332739b08f114e6c2ffc639b17ff10e6c7ffc7d9b09251766c21146d9b2d8d070449b36119223f89d66c37fc559b1f1d072f4cb36150e22cd87228efd2799b35f90bac4b33617220ad89a66c2004499b08f11c66c2b0c519b0bff1866c7ffc419b2d4d1fa6c33445e9b1f591ba6c39444e9b0a511da6c5b74569b0a6319a6c3824469b0c811ea6c22c412912d4d84008d53611e2254d8b488e5361522294d954a83822629b080110a6c23846ee93e4d8bc6838f25c9b16c31b26c5f8c4c9b09e318424e93618022a4d8b668c9363e1a224d855e8f13610f62c4d863d8d1362e56244d84558e1363e76284d86ed8c1363d5a204d840c8fe3616822f8d84108de3612420cd493c6c2334771b0ccd15c6c5e34671b0b8d11c6c7c347b1b34f506d14b6362faa358d872882b424b1b0bff1cc6c5ffc531b1fff18c6c234c431b080b1f46c5f542da12e8d85558da362ed6268d869d8d602751b16c31546c21ec651b0a7b1146c59ec791b3f011646c5cac691b0aab1246c5aac711b08a71446c2bec611b0cfb1046c2cec7e1b0cc31786c230c6e1b08cd1386c3334761b0de310064ac361002330d856688c36123a3d0d8b8e8b4363dc2350d8496894361316390d8fc58a4363d26310d85298843611a63e0d86598b8362f66360d86298983616323a0d86748a8361902320d85488883619a23c0d8f6c82562581b0b3d1a06c5b34481b0cbb1c06c33ec501b1ead1806c7bb41185200d86b18368a7feb0a7b17facfc046feb0aab13fac33ec5de93bf586008afd619e233f585ff88fd61a223df58b888b7d61c4e35f58543897d62e7239f5855e8a7d678ea0ad898fac5ce4157921f5973a82cea7deb1ee504ca4bbd62d9a36f58b6189bd62f7a3af58661837fa55eb16cd197ac5b0c45eb1f5d059e4f3d62e7209f6967ac5cac3ef534f58678893d615f638f586fd8a3d62e5630f584d5883d61c763f758fb58e9d25eeb088d05c44ddd616c20c8093bac2f2476eb081315bacbd0466eb0c8d06d148dd619e23d758b618b5d62ec635758ba4895d61b4639758fc68bd0252eb08f118bac2aa468e92175922a8f9d612b62e758b558d9d62cf60abc933ac27141c113a7585c48a9d6111a0ccc993ac2bec44eb172b043d4f1d63e362c758455831ea68eb1f59123ac27146bf1387586bb8a1d63e3a0b9e983ac31dc40eb1f1d04774fed6115609ea97dac2e246f6b0da313dac7dac776b09ab06fd4aed6155630d499dac2aac15b523b584008f6d6159a2db58bd68d6d62f5225b584968e6d6190229b585b68c6d63cda21b58528830e27d6b0acd175ac38746d6b0b1d049649ad610023ab584788aad6158632b58fff88ad613163cb585c58b2d63d2634b58bc9892d615e638b587058a2d6185630b59f6a882d63fea3f3586068bcd612ee3735845a89cd6156a3b358f8e8acd6163a33358b6085b92466b35c506154f4d613162d358bc58d4d63d26253584298e4d61ae6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b938f8d8ce4e1436239384cc8f64e2f322d9386d08d64e1682259386e08e64e10b20cd894c9c5b0c632717ff10c9cea4c7d27172b1749c2bec6d270da31349c30f42fbd3a938bff8aa4e10f63293855e88a4e106a17de9e49c300459270cf11a49c7ffc492737131c49c3444512717111849c7d1c412709351f89c33645e273c7518fa4dc4e3ffe271394898ec4e16be2b13846f8cc4e2dbe23138ba38f44e15ce2d13856b8d44e3e5e251386778e44e7fc62e7c9489c5b34622709351089cf9547c270aab1709c32ec3d5936138f7d8984e15560caa9d09ca9e419012a1384618c84e2e0634ec9109c206416813c1386fe8248a58270ba304914d04e1a060da29209c21141c1138138fff8a04e7bc63013853a8804e74463fe3861a8357a5fc708011bf1c2b344fc709a91df1c36a457c70c8119f1c27a4125923e39bde82b327bc71fff16f1ce78c6bc73d6304ef4978e3cfa17829cf1cc38c63c529e38636824b263c72ea310f1c5b4c7dc70dd31771c7a4c6dc708531371c5a4c75c7098b1571c7acc65c71f191171c226479c708011671c2b3469c70ae91271c33a471c7092d1471c2ea4190130e385668838e183a3f639db18bd8e2e3a3763848e89d8e6ac6092c9db1c7ffc56c71e9f19b1c34d446c716f5157e4f58e40c62d639f5a8d58e131625638f498e58e2da62ea294b1c318c2eb1316397518858e17a63e6399318b98e14a6366384898998e2cfa3a638be585e0a54c72ea31931c2b0c44c716d31e31c2f4c58c71e931a31c294c48c71fcb1c31c5f2c50c73ed518214c18e10a61eb29031c2b347f472ea317d1c5b4c6f470dd313d1c2f4c77471e9315d1c214c67470a5311d1c262c7b471fcb16d1c7acc6b4717cb12d1cfb5473471f1914d1c2e0c6347178310d1c5db45d893ea3841d837d25d473b791b51c36c42ee126a38b698ea8e7a3a0dd29551c214c65471eb30f8c48a8e7daa0b829e51c2b3459471ecb1a51c2f2c49471e931c51c214c5147098b1851c7acc4e5920a386d18fc8e71720afa9791c2b346e470ac31391c32cc76471eb31591c7a4c664708531191c262c7a471fcb1691c2f2c6a47092d1291cfb54724709231491c29f42f0531238bc98848e2f063e2386158fb525c470d330b644d88e1382262386c98394a744720031511c345464472afd1111c7ffc78470c1d1611ce60c684737c31211c808c2ced38238b668a08e3d3a1eac9811c5cac728920238fff8ff0e7f062fc397618277a6f87308113e1c7ce477871f3b15e1c32ec6787172b11e1c2aac7b870a5b16e1c38ec6b87176b12e1c7bec738726fd14e1c233463870ccd10e1c8dd47d872efd04324bb0e123236c3869c89b0e59863ac385d28ab0e4dfa32c386b588b0e2e563cc3843d8930a598733031a61cdd0c498716cd1c61c22f451870ced1a014c30e2e560d6a9061c5b347e870ced17a1c5bb42da937438fff89d0e2e723b43869e8ad0e3fee3343993688d0e1abe3d438bc98b50e185635439f6a8950e5afa3943998e8a50e7886314384668850e1c763e438b958b90e18d636438f6d8990e17b63a43862a8a90e1baa32439b088890e10a226cc9e21c2b0c588716c31a21c2e3448870da31c21c2e8c50870d751821c248c40870bfd05c14fe0e2d9a2f838fff8de0e3d3a27838f568ee0e3e762b83865d8ce0e2e56238385558f60e1c762d838bb58d60e3df62583937e8c40a730716cd14c1c7ffc63071ea510c1c26947d073a831741c277c6d071e9d1341cb20c3d593a838fff8aa0e150632839f8188a0e2cee3c8398408b20e3e763483865d8920e2e56388385558a20e1c7630838bb58820e3df631029f81c5b345e0709191b81cd00c4e070ced1d81ccc0c11792b038b498320266071fff1181c21ec7a07167b1681c5cac6a0716ab1281c35ac72070afb1481c2cec620708cd1081c33347c070d5f1701cbdf42d853603845585fea4c07171b1d01c2c6c58052a038b958c80e11562203848d8f00e3e362c03842c82362680716cd1201c397470071ead1401c2eec6007172b0f9d4800e2d863ffd8fff8bff63d3e37fd957e89ff658823bfd8f9d8aff6197633fd8b9588ff615563dfd871d8b7f62ed635fd8f7d897f64dfa39fd84668a7f6199a31fd9f7e887f67bda0da29f7ec7ffc54392efd86788dbf64eea16c2937ec7f2475fb082917a04abf671fa32fd8fe488bf610523cfd85d28b3f65e8234fd86b5893f62e5638d49c7ecb9f451fb1ea513be4c3f67daa1782907ec285416813f7d8639830e25efb178d1bbec2e3456e9277d8fff8edf666fa2b7d948e82af266fb317d055e48df611ea3d7d8f9887dc25afb206d1abecc9b44afb2f5d1cbec5e4c2e65297d8f4982c2a62fb16c310bec7ffc70393e7d8b7087a7a5cfb16c31b3ec7ffc4cfb2f9d1d3ecf1f454fb087b193ec59ec44fb391d180e4f1f63ffe2c7d972e8d1f62cee247d869c8e1f663ea287d8ffb8c1f615c2207d905e8fef613be2fbd935e8eef26f7b091d13dec5c7412593bbd8b618aef6437a33bd8b9588ef61c763dbd8fbd8b6f6119a35bd8461896f61bc639bd86d18a6f63df631bd85558b032437b16c31f5ec2bec5d7b0da31b5ecb934167926bd8b618eaf6517a2abd84668caf6199a22bd86b18f2f619862cbd8fbd8d2f62e5624bd86b58e2f63f763f6c945ec5b34617b33e1071d482f610023f3d84788bcf61586373d903689cf664da3b3d8bc98acf615a6333d8b3988cf619e63d3d86158b4f67daa353d855e894f6407a393d8f8e8a4f66fba313d85d1884f612463e3d86e28b8f6124a363d8422898f61c123a3d87288a8f619a2323d8548888f614b23c3d872c8b0f617b2343d844c890f619d2383d86598a0f61902303d8f4985a4a407b1fff1feec5ce45fbb39ad0ffb4df76158627dd8b618ef763ffe2bdd855e8cf762e7223dd8ffb8f77640da2ddd99368d7762f2625dd8b998e77619e629dd86158c7767daa21dd86af8fb765eba2edd86d18db7611c626dd861e8eb76171a2add84918cb76119a22dd86228f3761c76) (ReplayFast.packedGroup 6 0x16cd144dc5b0c61373b1b104dc330c7e3708c3178dc2d8c6e371eed138dc340c46d53b1b90aa833ea56372ed1198dc96ac5f81231b84b08f46e2ffe2d1b95b98d46e2ffe251b90808e46e62aa291b85cc8c46e2dc2211b8bcf8f86e4b562e1b90aa82b6a6c37087b130dc2e3471093a1b8f98821e254370c01190dc33c4443716cd1e0dc7ffc58371ed11a0dc20c448370c311c0dc281c503716a7180dc799c403717671ff5c5b9c5fd717e71bf5c245c4fd70c971df5c2a5c57d7093519f5cc55447d72fd31ef5cf9545bd70aab1af5c2e6c4bd70adb1cf5c32ec53d70d7b18f5c33ec43d72d6b1f75c7ab45dd7166d1b75c25d44dd722eb1d75c7a5c55d70cc31975c29e43df922eb85668f3ae5d462ceb8b698d3ae17a624eb8f498e3ae14a628eb84c58c3ae3f9620eb8be58fdae125a2f6b9f6a8ddae12fa276b84c18edae13fa2b6b86018cdae17f20c6691b5c368c7ad73275065e4b5ae2d9a356b84b0895ae2dc2396b85cc8a5ae19ce316b91b682e5242d71fff1f35ce1ac5cd70b5f1b35c237c4cd716df1d35c7b7c46252a6b8b668c9ae2d86226b86618f1ae11862c6b85b18d1ae1b46246b868187ab270d709351435caaac6481306b9c6a881ae2e563fab85958beae1ad637ab8fdd89eae62aa3bab85cc8aeae4b5633ab856d88eae15563dab869d8b6ae14f635ab9f55832f24b570c011cd5c2e545357179518d5c298443571ee505a04faae19e22eab84668daae199a26ab8ba48eaae7c9a0b889555c2af465570cf11155c21ec7957167b1655c5cac695716ab1255c35ac71570b3b1d054a2ae49fa0b2a9855c33c4415716cd1f95c5b0c5e5717ff1b95c7ffc4e57380b1d95c5af4565717bd1995c7ef44657087d1e95c349c5a5717271a95c225c4a570a971c95c22dc52571e6f1895c7c7c425709bf1f15c5dfc5c570b2d1b15c2c8c4c571e7f1d15c7b7c545709351915cb02c44573dcb1e15c397c5857340b1a15cbb4448570de11c15c2cac5057172b1815c59ac40570a9b1fe5c5e6c5f970e3b1be5c21ec4f970ccd1de5cc7d45797174919e5c231447970cb105bc4f72e18022dcb86788d72e3ea225cb868a8e72e721629cb92458c72e133221cb86d08fb2e51962ecb8b958db2e175626cb854d8eb2e2f362acb871d8cb2e10f622cb86668f32e63ea2ccb8ba48d32e118a24cb85bc8e32e178217e09465c300461970cf11065c2cac7e97096b17a5c35ac6e970beb13a5c266c76971edb15a5c2d046697174111a5c37047a971fc116a5cf12c6a97093912a5c7c3c72970b4514a5cc7d462970b8910a5c31ec7c97167b1725c22ac6c9716ab1325c376c74970b3b1525c7d54649708cd1125c5e3414a93c4b86788b12e1c7e344b91458912e1bfe384b857a8a12e5716304b85a28812e63ea3f8b85c48be2e2cf6378b8bc689e2e2d563b8b859d8233257171f0f19c5c200447170e191ec5c2fe45b1716b11ac5c5dc44b1716d31cc5c274c53171e9318c5c5e4c431716931f45c7f2c5d170cf31b45c32044d173ed51d45c2944551709251945c27144bf1228b98428f22e2f1a2c8b86388d22e17f20e189245c300471170cf11445c306c61170a1b1045c22ac7e170aab1785c79ac6e17169b1385c7e6c76170d3b1585c29ec66170ccd1185cc7d47a1717491685c23146a170b791285c2f041961390b86788a42e2f32310b840d8842e14363e0b8b958b82e1556360b86b58982e1a763a0b84668a82e199a320b8ba48882e17123c0b8bc6838fa581709611a05cc5542f31240b8b708397a701717ff1405c7ffc60173bd31005cdacc7fe70bc717f9c305c6fe71f5f13f9c300477e716c315f9c5ffc67e7237311f9c5d8c7be732f316f9c5f7c6be7083512f9c840473e7315514f9c2af463e7099910f9c31ec7de70da11779c22ac6de70b411379c376c75e70dc11579c7f0419a932f38bff88bce2f323cf391498c55259e716cd1a79c2bec49e71efb1c79c5cac51e70aab1879c21ec41e70cbb1fb9ca35419792f738bff8ddce1606277384e78edce16ea3ac895b9c38d466e716e10bcf48dce2ffe3d738bef8b5ce180235738678895ce106a397390808a5ce62aa3173855e885ce13323e738bcc8b9ce18f6367386d0899ce11563a7385a08a9ce1bb63273861d889ce1b823c738fe08b1ce70e60cd49a39c8df4109d247384f18230a70e717490b464a1ce180230739080881ce62aa3fb3855e8bece133237b38bcc89ece10f63bb3863d8aece1b4233b38b9588ece11563db385a08b6ce3db635b386ed896ce1b8239b38fe08a6ce14aa1f5498d9c38d4436721011f59cc5545d672ed10bcc4dace2d8626b38fff8eace6e662ab38fa38cace126a22b397e98f2ce157a2cb3843d8d2ce2cf624b38b958e2ce2d5628b3857d8c2ce167620b386d18fcce119a2f3385c68331a6e670c011399c33c4766727d31599c24d466673e551199c2aac7a6732411699c7a6c6a670d7b1299c33ec72671fd11499c30c462670d091099cbf4c7c670abd1719c5b0c6c67087b1319c31ec7467167b1519c5cac646708ab1119c5aac78670afb1619c7e6c68670b3b1219c368c706708c51419c233460670de31019c2de47fa708c3057e4bf4e3e1a37d390fa833324fa71fff1d894ef4e2e8a2bd39ca98cf4e6aa623d386008f74e19e22dd38fff8d74e712625d38fff8e74e762629d386008c74e2d9a21d38fa88fb4e126a2ed398aa8db4e7caa26d3855e8eb4e64822ad384cc8cb4e2f3222d385558f34e10f62cd3863d8d34e3d0224d38bc08e34e3fda28d386f68c34e2f5620d3856d8fd4e2e562f5384558dd4e2fc2275390f08ed4e12362b538f8d8cd4e132a235386668f54e10b22d5386aa833626aa717ff12a9c7ffc42a539538bff8a54e3ffe31539e498854e178e3e53860b8b94e68a61f5e9b29c5b4c4ca70bd31d29c7a4c54a70a531929c262c44a71fcb1e29c5f2c58a7363511514d14e1802245394c98e14e2e7a2853843d8c14e18f62053853d8fe4e2e562f9384558de4e1556279385958ee4e1236)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c17850b8b05e5ace34178bbb8905e420238179e738a05e5da230178fef8805e107a3fe7865e8bf9e43c237e794f089f9e10f63be7863d8af9e14f633e78b9588f9e11563de785558b79e1ad635e785f58979e3d7639e7857d8a79e3ff631e784f58879e2f563ee795938bb9e1b4636e785c689b9e6d2a3ae79ca28ab9e6eb232e7913c88b9e7b3609989e73c300459cf0b991a73c5e6449cf1f691c73c206451cf1fe91873c32a441cf0b411fb3c373c5ecf1e691bb3c38e44ecf0ac51db3c243c56cf17d919b3c356446cf0c731eb3c7a4c2f652d67869c8d59e15c225679ed38e59e3f3e296797518c59e13a621678bc98f99e15a62e6785058d99e74ce1fde9333c5ba419013a678b618a99e17fe32678bff8899e3ffe3c67841e8b19e182a34678bea8919e197a386785688a19e10f630678b3d8819e10a23fa78b958be9e2d5637a786b589e9e17b63ba7857d8ae9e167633a7959388e9e42420bd49ed3c5b345b4f16c31ad3c7f7c4b4f083d1cd3c32f4534f087b18d3c59ec434f172b1f53c5aac5d4f0d6b1b53c2f6c4d4f0afb1d53c7fec554f0b3b1953cac9c454f0da31e53c949c594f0b8d1a53c23fc494f36951c53ce514514f1f1d1853c373c414f0bed1f93c2f545e4f08511b93c23a44e4f1f191d93cbf343fb12b2786788cc9e2d8623278bb18f49e3e8a2d278fa68d49e2f1a0b889293c5b0c724f0da31493c2e34624f0d031ca24849e3ffe3e279f838b89e784e362798138989e104e3a27848b8a89e11be322798438889e107a1fde9e13c7ffc584f1ec71a13c5f9c484f0b5f1c13cc21c504f083d06ef4c09e3ffe202795e38ff1e3e8e2fc7849a8df1e5fa627c790a38331a778f32cd0f434af1e698e33c78fff88f1e738e3dc7856b8b71e126a35c797e98971e428e1ed69ce3c7ffc538f26c718e3cc31c438f16df1f63c24d45d8f2fd31b63c851c147d26c78fff8eb1e3e5e2ac7849a8cb1e5fa622c790a3832ba798f08391663c5e4c2ce534c78fff8931e2ece38c786778a31e548230869863c3004418f0cf11fa3c7ffc5e8f3f871ba3cd11c4e8f1ed11da3c20c4568f0c3119a3c281c468f16e71ea3c24d45a8f389b1aa3cf9544a8f1e971ca3c2aac528f0b9b18a3c79d445d521478b618f91e107a2e47865e8d91e10f626478b3d8e91e2e562a478b558c91e15f62247859d8f11e1b462c4785c682332688f1fff1223cc11c708f17471423c2b9c72253047849a8811e7e020abc9fc3c5b345f0f09611bc3cda1c4f0f2a871dc3c37b4570f0ae111c34ce1e1a6a1e9e91c3c7ffc7b0f288716c3c24d46b0f368d12c3cc554730f0aab14c3c2e64630f0cab10c3c2b6c7d0f31db1743c5b8414ed3687857089a1e1b4e3a87950d8c2aa550f1fff1943cc21c450f17471e43c2b9c590f2e7d1a43c34d4490f1e9f1c43c7b84510f216b0b3b4c21e126a20879f80832f27e0f17ff1783c7ffc6e0f087f1383c59fc760f0dc71583c2f1c660f08171183c305c7a0f08371683c26bc6a0f1fef1283c34fc720f1f5f1483cccec620f30ab1083c5ffc7c0f0b771703c34e46c0f20bb1303c21ec740f0c7b1503c29ec640f172b1103c22ac780f0aab1603c2cac680f0d6b1203c246c700f0bdb1403c2bec600f1f1b1003c2b6c7ff70cfb17fdc92ec6ff7097f13fdc8fec77f7096115fdc7b8467f731db0bcf48fee19e23dfb8b618b7ee2ffe35fb967d897ee4df639fb9b7d8a7ee1b4631fb977d887ee168a3b7a9f7dc7a8416812efb8bff8f3ea6df717ff117d49bee2d863afb8bff8abee3fba32fb86d188bee2e8a3cfb9cd68383a59f717ff1a7dc7c7449f7255b1c7dc33c451f716c3187dc5ffc41f72e7b1fbdc383c5ef717451bbdc2d144ef70da31dbdc2e2456f717df19bdc300446f716cd1ebdc20d45af7084d1abdce5144af70bed1cbdc2f5452f7095118bdc216442f70b411f3dc364419b12e7b85668d9ee1586267b85ff8e9ee2ffe2a7b8fff8c9ee64da227b90368f1ee79462c7b8bc98d1ee10e6247b86798e1ee1696287b86158c1ee7daa207b8bef8feee124a2fbb9add8deee174627bb86a28eeee12462bbb84278ceee3dc623bb94ba8f6ee3d062dbb8fd685b726b770cf112ddc2b0c737716c314ddc5ffc63770da310ddc238c7d770923175dcb2ec6d773945135dc213475770b89155dc35d465770945115dc5e0c79771e7d04274b2ee13fa34bb86ba82e0a497716c31c5dc330c517708c3185dc2d8c682520bb8bff8f56a7e771eb90f7e4bcee2ffe373b8f5489cee1b523b3b87078acee1c8a084e999dc5ffc46770ca91e9dcab6c5a770b771a9dc34e44a770ae11c9dc5ffc52773d5b189dc3004427716c31f1dc5ffc5c77087b1b1dc31ec4c770a7b1d1dc5cac547708ab191dc2aac44770b2b1e1dc7cec58770afb1a1dc27ac48770ddb1c1dc2b6c50770cfb181dca9ac4077097f1fedc876c5fb717c11bedc20844fb709211dedcc76c57b7179f19edc7c7447b70af51eedc22645bb717df1aedcbc8c4bb708351cedc238c53b7339b06d14c76e1c6a2eda90edc2da47db70e4506b44bb6e180236db8bca89b6e172a3adb8f72883f255b716cd196dc5ffc45b70e391e6dc8c6c59b7369b1a6dc25fc49b72b5b1c6dc5e7c51b70e35186dc840441b731551fadcac6c5eb72ed11badc2e644eb70adb1dadc37b457692b5b868a8cd6e2ffe235b9cad8f56e45262d5b8bff8d56e197a255b841e85f7a72b7087b14adc31ec62b70a7b10adc5cac7cb708ab172dc2aac6cb70b2b132dc2f6c74b71ebb152dc2bec64b709eb112dc5eac78b70a1b162dc300468b717ff122dc2bd470b717df142dc20d460b7083d102dcf66c7f371f6917cdc20646f370b4113cdc5d0477371e6915cdcd9741c1d339b8b6188e6e2ec60cd49ecdc30045b3716c31acdc7d444b370b991ccdcd0e4533717c118cdc5f8443370ba11f4dc20745d370de3194d4da6e2ffe269b91498b26a753717ff154dc5c0c4ee5329b86d188a6e2e8a3c9b86a285da2593716cd1a4dce26c4225249b927e87cea7137) (ReplayFast.packedGroup 6 0x369510f7c2fb47ddf0b891777c5ae46ddf16d51377c2f5475df0afd1577c395465df09511177c2d0479df0df51677c365469df17c11277c2f0471df337b1cc24a3be7d5e30ef9bb7883be15c23f6f84d38bdbe1c72276e9bb7c2b8410ed276f85708edbe2f6e2b6f867b8cdbe3e0e236f84cb8f5be2dc22d6f84008d5be11e2256f85668e5be1586296f85ff8c5be14ee216f8b7a8f9be2dee2e6f8fb08d9be1ac2266f86408e9be2d262a6f85c98c9be59ca226f8f498f1be2f262c6f84798d1be1496246f8f658e1be1c56286f84198c1be1856206f854e8febe7daa2faf84be8debe135a27af84928eebe13062baf8f7189cda675f0acd11d7c2b0c7b5f3eb516d7cfb546b5f092d12d7c5e0c735f0b8314d7c2494635f0a7d10d7c7b8c12453eaf93e78babe1c7236af983b89abe195e2aae9d57c21b411312aaf8b778cabe3dce22af84638f2be6e5e2caf8f6b892ba695f0c6d044a492be147e38af84078a2be5d4630af8b69882be4d463f2f8f498bcbe131623e29b97c33c44e5f16c31d97c3914565f0b451997cc7d4465f087b1e97c31ec5a5f172b1a97c22ac4a5f0d6b1c97c2bec525f1ffb1897c25ec425f0b891f17c368c5c5f1f8d1b17c238c4c5f1fdd1d17ccddc545f0c131917cda54445f09fd1e17c24fc585f1f1d1a17c7b5c485f0a3f1c17cbc8c505f33451817c2264405f08011fe7cdb145f9f16cf1be7caddc171d27cf871c8ef3e60ee2bcf84cf8cf3e2dea23cf86578e73a7b9f0b7d16e7c7cc46b9f1f7112e7cfb642f7139cf8b7789b3a539f0b7d18e7c7cc4439f16b51f67c7dc45d9f090b1b67c364c3da526cf84008eb3e11e22acf85668cb3e158622cf94a78f33e609e2ccf8f808d33e13a224cf86e88e33e3e2e28cf8b4b8c33e12e220cf8b698fd3e17a62f4f947b8dd3e3d26274f85298ed3e17fa2b4f84c58cd3e3f96234f8be58f53e12462d4f84968d53e7d6a254f9f6a8e53e2efa178294a7c2004629f0acd10a7c2c047c9f09271727c7c9c6c9f22551327c234c749f0ad31527c7a4c649f17931127c262c789f1fcb1627c372c689f092d1227cfad4709f3ed51427c25f42f05304f84008813e11e23f8f85668be3e631e378f851489e3e1c523b8f858c8ae3e1966338f8f5988e3e3d263d8f84298b63e2fa6358f86e98963e2ee2398f8fb88a63e1b62343698c7c28fc5d1d218f8b728fa3e2e1a08b49747cea3c6d1f31f51347cafdc127d3a8f84008aa3e159a328f856188a3e2d863c8f843d8b23e18f6348f853d8923e2cf6388f8b958a23e1156308f85558823e2d563f0f86358bc3e12d6370f86b589c3e15d63b0f848d8ac3e15f6330f8ffd88c3e13d63d0f8f8d8b43e15b6350f859d8943e1b46390f84718a43e3fba310f99fb8843e57ee3e0f84478b83e5d46360f8b698983e3da63a0f86e98a83e3d26320f86c98883e10a63c0f8b498b03e1316340f8fe58903e3f66380f8f598a03e125a300f84918803e3d523ff7856e8bfde163237f78fac89fde15223bf786748320257ef39ad04074cfde180223f786788f7de2d9a2df785a28d7de171225f78fc68e7de182629f78fa68c7de6d2a21f785f68fbde10b22ef7997b8dbde2f9226f78b388ebde15022af784d0893da65ef0c01117bc7d4479ef0b51167bc2a0469ef1ea1127bc876c71ef2d5306ca4a3de2da630f785e9883de3d263f7785298bdde131637778fe589dde2f963b779f5a88a8a56ef09a913334cdde462e0cf091bbc30047aef16c316bbc7d446aef174512bbc5d8c72ef1f4514bbc2af462ef087b10bbc31ec7cef167b173bc5cac6cef08ab133bc5aac74ef0d6b153bc7b6c64ef086b113bc376c78ef0b3b163bcac9c68ef0a55123bcc65470ef0b55143bc30842f213077991b881de666e3fb784788bede159a37b7856189ede10ee3bb78bdb8aede19ee33b784d388ede3e0e3db7853b8b6de132e35b78b7a896de2dee39b797518a6de2da631b78f69886de13a63eb785e98bade3d2636b786c989ade2f263ab785298aade2fa632b784c588ade3f963cb784958b2de19e634b78be5892de125a38b79f6a8a2de12fa30b78492882de13063f378bc18bcde17fa373784d689cde12463b3784b18acde161a2674999bc8404466f2d371e9bc8b5c133d2d3786008d4de2d9a253798d98e4de5f82293797688c4de1032213786f68f8de3fda2e3785a08d8de197a263784908e8de14f62a3799da83652646f0d15111bc90dc786f0997161bc8b5c3dad3437869883822486f2ed71c1bc5edc506f22d706574c0de2d862037865e8ff5e10f62fd7863d8df5e14f627d78b958ef5e11562bd785558cf5e1ad623d7857d8f75e3ff62dd784bd8d75e107625d786d18e75e19e229d786fa8c75e1a0621d78ba18fb5e6a2e0c12976bcab5c6daf30d7136bc33dc75af22d7051f4ab5e134e32d78f7388b5e107a3cd7865e8b35e43c234d7843d8935e14f638d78b958a35e155620d6986bc9d5c7b2d20d786b58fd5e15f62f57841d8dd5e564e291693abc300476af16cd15abc5b0c66af083d11abc7f747aaf1eed16abc37b46aaf1e7712abc266472af0b9914abc840462af17c110abc2d047caf09a1172bc9e5c6caf0da3132bc2bec74af16fb152bc5cac64af08ab112bc7bac78af087b162bc366c68af31f5122bc7fe470af1769142bc5b3c60af1eb9102bc29e47f2f0ac517cbc5d0c6f2f35d9049f49e5e2e8a3b9786a28ae5e157a33978bb488e5e7f6a0c7a9ecbc30045b2f1f511acbc32f44b2f087b1ccbc31ec532f0a7b18cbc59ec432f172b1f4bc22ac5d2f0aab1b4bc5aac4d2f0d6b1d4bc7b6c552f0afb194bc21ac452f097b1e4bc20ec592f0b3b1a4bc9c5c492f17451c4bc7d14512f2b27184bc2954412f1e771f8bcc6545e2f28731b8bc20842f2127178b618ec5e1b462b1786788cc5e1bea231786818f45e2e862d179ca28d45e3dfa25178fc68e45e128a0b88948bc949c1be9311785668845e15863e178b618b85e185a361785168985e1aba3a1785ae8a85e2eba321785118885e2f8e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcfb2760c5caced830aab2b60c35accd830d3b2360d3d041c7d7ac186ff96b061c7e6ac1ae6092b0610f672c18b3d94b062e5662c18b5590b061ad67cc1859d93d02b98331f53660dd3043e1d4cc190b582bdae9833acd2a60c82b4c9833ca32260c5e4cf1830cf32c60c30acd18333af2460cfb54e183098b2860c2494c1831e932060c2714fe830cb32fa0c8fe4de830dd919a253d0619e27741866695d06119a67418ba48d49a8e830cf13da0cabd4b683087b35a0c59ec9683172b39a0c5aaca6830d6b31a0c2cec86830ccd3ea0c2334ba83174936a0c2e249a83178d041f5d50619e255418b61995062ffe45418fff9e506141a594187069a506167e49418baf9c506126a514190fa87d32c2830cf120a0c5b34fc8316c32f20c5ffcdc831fff2720c34b4ec830b2d2b20c5cb4cc831f2d2320c59b4f48374412d20c2834d4830e0d2520c2cfce483175f2920c24d4c4831f4d2120c2cecf88316ab2e20c59ecd8830cbd2620c20f417bd74418bff951063ffe644190939110614ea784195bf9610610fe68418b3f921061b8e704185e394106102e6041860b90106106e7f8184d797e063fde6f81869f93e063ebe7781871c95e06159a67818bff91e0659fe7b81a08096e06de026b81bc4092e062f3e7381871a94e0662aa6381958f90e065a6e7d8185bb976065d466d818b69936061ba675818f499560610a665818b4991606131679818f5996606125a6981979d92606163271818fb494606fd0261818b959060610f6355abf40c2004bd030c013740c33c49d0316c33b40c5ffcad03099b3340c28ec8d031ebb3d40c2becb5031ffb3540c368c95031fdd3940c340ca5030c133140c207485030c153e40c2854b9030c4d3640c2d04990309c93a40c5d04a9031ff93240c320489030de904e75e2061a2a58818bff9a206452648818bff9c2062fbe5081841e98206197a4081853d9fc0615565f01841d87bd2de0317ff2780c25fcee0353012b80c3454ce0317df2380c20f4f60308352d80c32f4d6030a7b2580c2aace603083b05fa54c062ffe63018bcf90c061c6a7d0198aa97406563e6d01969b9340616ee7501a480954062ffe6501937d9140615f679019cd6964062e56690193e68383a92030cbd3880c29eca2030aab3080c20ec13e941018b619f8062ffe5e018ba29b80616c64e0186a29d8061c1e5601842799806a00246018bcf9e8061c6a5a019d8d9a80662aa4a01855e9c80610f652018b959880616564201969b9f00616ee5c01a6009b0066df6097ea600c5ffce80317432a00c27f4c80317032200cba8cf00309cf2c00c5b4cd0030ac52400c23a4e0031fb116e0540062ffe6001868a9000645263fff9d8d8bffe62aa37ff855e89ffe18f63bff853d8affe115633ff855588ffe13d63dff86ed8b7fe107635ff957f897fe17ea39ff8b668a7fe2ffe31ff8ba1887fe2fda3eff9d4d8bbfe133236ff85bb89bfe15523aff958689a8a55ff0c01197fc5da445ff08211e7fc248467352cff8bff8d3fe56e630fe927fcd8d471ff3ed5147fc35f42f0530ff98aa883fe2ffe3f7f85708bdfe2dc2377f85bb89dfe2f3e3b7f90808b4da56ff0c0119bfc33c446ff1fff1ebfc89fc5aff0d111abfc7c444aff1f471cbfc24d452ff319518bfc331c42ff16c31f3fc20f45cff0cbd1b3fc21ec4cff172b1d3fc2f6c54ff0afb193fc84845181227f86008f1fe19e22c7f8b618d1fe3ffe247f8fa88e1fe5dbe287f8f688c1fe1062207f86188fefe140e2fbf8b538defe3cce27bf8bb38eefe2dce2bbf8bf38cefe122e23bf864b8f6fe3d022dbf86848d6fe126a25bf98aa8e6fe1c7229bf9c1f8c6fe417e21bf8ba28fafe2ec62ebf855e8dafe10f626bf863d8eafe2e562abf84558cafe133622bf84358f2fe2eb62cbf86ed8d2fe2f2224bf866a8e2fe13ca28bf8b7a8c2fe45d61e96905fcbcfc7c7d3f3f8b958266a5e7f0d151b9fc279c4e7f083d1d9fc32f4567f087b199fc29ec467f172b1e9fc2aac5a7f0afb1a9fc949c7d45253f8b618e4fe13ce293f841e8c4fe197a213f9b0d8b3427c7f0ce7171fc5bd46c7f1e97131fc8bac747f2ea3151fc266c647f09d3111fc5cac787f1793161fc21ec687f26ad121fcc7d42f4d383f84008a0fe12c2303f8570880fe1b4e3fdf85cc8bf7e3ed237df8ff489f7e18ce3bdf85628af7e2dc233df8fd888f7e3ec23ddf86b08b77e19ce35df86408977e2dea39df84c98a77e3d2e31df86c98877e18063edf8fb987be25dbf08f11b6fc2b0c4dbf1fff1d6fc817c55bf080d196fc303445bf0b5f1e6fc24d459bf31551a6fc8ddc49bf2b1f1c6fc837c51bf0d9f186fc5b846ebd20df969b8fd7e12ee2f5f85708dd7e62be0dde93afcbb3c15693b5f8bd88b00256bf080119afc262c46bf1f8b1eafc7a4c5abf0a531aafc5b4c4abf0c531cafc5dc452bf17b106404c57e2d86215f841e8f97e197a2e5f843d8d97e2e56265f857d8e97e3ff62a5f86d18c97e171a225f86098f17e6d2a2c5f84fe8d17e3d9e245f9d648e17e3f62285f8b698c17e52fa1fb4902fc5b347f3f16c317cfc7ffc6f3f329f13cfc357c773f083d15cfc30d4673f0cbd11cfc21ec7b3f167b16cfc5cac6b3f16ab12cfc35ac733f1edb14cfc2f6c633f0afb10cfc7fec7d3f0b3b174fc31546d3f2b27134fc368c753f0b8d154fc96841825329f849a88a7e62aa3c9f9d8d8b27e622e349f91bb8927e563e389f9c8f8a27e1232309f969b8827e4e3e3f1f85cc8bc7e12c2371f871c8c1da4e3f16cd1d8fc37b4606d2b1f8b618cc7e1656231f86558f47e2e562d1f85558d47e10f6251f8f7d8a252723f0c01148fc33c4623f16cd108fc5b0c7c3f28ef170fc20f46c3f0cbd130fc21ec743f0c7b150fc29ec643f167b110fc5cac783f08ab160fc2aac683f16ab120fc35ac703f091b140fc226c603f0bdb100fc2bec7fdf1ffb17f7c949c6fdf1f1b13f7c5a6c77df1f9b15f7c25ec67df0adb11f7c20ec7bdf0b3b16f7c368c6bdf0b8d12f7c304c73df1f4d14f7cf88463df) (ReplayFast.packedGroup 6 0x7f519d2697d46157a6f51843d93d46cea277518b9595d461ad67d10b3a8c5b348ea3087b3da8d5e44b6a3172b35a8c349496a3614111f05cd46baa25351871c94542c6a30d1121a8c7c4463297d518b3c82da2baa31ec736a8c5f5c9aa30bef3aa8cc554aaa30ae132a8de54412ed45519a7e9f442f2a316cd2ca8c8404d2a316e124a8c367ce2a32d37108954546180261518b6690546eca27e51b1289794616526e518570895529ca316e1066b5d946180256518b66999461aca465185b29e946157a5a51853d9a94615564a51856d9c9461b2a4b60a928c7c345ca9625198aa909462dc25c50be28dec442d855c518b669b146dbc24c51a4289d146164e5451852f991464936445185709e14619ee585190809a1465a6e1eaca428d7644e0a30b472828cd3f4c0a37d112028d1784ff2321012fc8c2e64df23179927c8ce934ef230abd2bc8c5b0ccf23087b23c8c59ecf723172b2dc8c5aacd7230afb25c8c256ce7230da329c8c2194c7231fc521c8c7f8cfb2308131d50576462dea6d91a68893646ab22759185708221aab2316cd32c8c926c8b2334fd3cc8df444b3231ead34c8c200493230ac338c8c2ffca323166d30c8c2b84832316f73f48db244bd231f613748c35849d230ba33b48c3204ad232ce53348c5a4c8d230b933d48c7a4cb52317933548c292c95231ecb3948c30aca5230a9d3148cfb54852309233e48c25f4b9230bfd04c15b24610024c918b619d24617fe54918b7b992463ec2449186b09e2461902589196729a2462d26489185c99c2463d2650918bc998246149640918f659fc4618565f11854e9bc467daa4f1184be9dc4613065711860199c46176e4711b1889ec4610f65b118b3d9ac462e564b118b559cc4615f6531184ad8c952c6230cbd2188c20f43ced7d118678974463f926d11841482e229a2316cd3a88c2464aa2321013288c2e648a2317993c88d2844b2233a4d3488cb4dc92231ead3888df844a2231fc93088c353460b1411199da829eafc2316cd2f08c5b0cdc232cf32708c7ab4ec230da32b08c7ceccc23172b2308c296cf423087b2d08c2194d4231fe3065e528461002721186009484611e26211867890846159a7c118561970462d866c1185ff930461a2274118f889504677ea6411845391046632a78118fb0960461ac26811967992046190270119672940461b4660118b499004617267fe1847197f863d266fe18bc993f8611e677e1852595f863d9667e1871591f8610667be1861596f867daa6be1849192f862cfa73e1862294f86130663e1849290f863ffa7de1854e97786135a3b36b6f0c36149bc30aa53af0c3494abc361413e7059786153a0d82a2f0c2b8414ed79e1840096786158669e185ff927863ec271e186b094786190261e19672907862d267ee185c997b863d266ee18bc993b86149676e18f6595b86185666e1854e91b867daa7ae1849196b863ffa6ae18b3e8260a95c30c013970c3904a5c309413170c345c85c30a973e70cef8415795ce18541837d2d9c316cd2670c5b0ce9c358e12a70c2ab4c9c316ad2270c328cf1c35d61266056386180268e18b6692386f4c270e1b73094386e6c260e1a6b0903861aca7f6185b297d86123e6f619f8093d867caa776198fa95d861556676185fb91d8615b67b61849c96d86132a6b61a13092d862dc208eeb9b0c3004a6c316cd31b0c2ca486c331553eb0ccc54bac30d3936b0c2b8484c14d6190239d58655ea5561843d9958614f645618b959e5861556596185959a58614364961856d9c5861c725161a130985862dc2416185709f98610be5e61958d87ddadcc31fff2730c2d7cecc316df2b30c5b5cccc31f2f2330c2bbca2417a618fff96986126a6a6185af929862dbe72618b6b949863e5e626185779570284c31fff3e30da184b8c317073630c7a9c98c316d73a30c34dca8c30ab73230cc21c88c309353c30cbf4cb0c344a104eb5a18619e248618b619c1863ffe5061bed0981862dce4061868b9fe86152e5fa186849be863e124fa1849a9de865fa657a1855e99e8610f647a18b3d9ee862e565ba18b559ae861ad64ba1857d9ce86167653a186d198e86119a43a185c68ad02fb4316c32ed0c7ffcdb4365a126d0c7d1ceb430c272ad0c5c9c656565a18fff91686d54279a1ab5096686c34269a1bf5092686126a71a185af946862dbe55c0b0d0c5af4834309bf31505fa863ffe5ea1a3509ba8616be4ea1866f9da862dbe2e7cab50c2fbccd43089f315051a86408e7aa18f9f96a863efe78a0b550c7ffc95431f2f3950c5ebca5431e6f182358a863ffe42a1bc509f28615de5ca1848f9b286193e4ca1849a9d2865fa654a19843992863dde44a195e685b0af1431fff2c50df884d14370a12450c24d4670d70a18b66942862d8660a18fff9028612ea7f21a49097c863f7a6f21843e93c86194677218f6f95c8699826721a09091c86d6427b2198fa96c86735a1f0eb590c33c49643087b3990c59eca643172b3190c5aac86430d6b3e90c266cba430b3b3690c33349a4308cd3a90c5d24aa430b893290c27248a430bf93c90cba8cb243082f3490c300c51ed4921a8909c4868e822046a890c7ffcc2430cdf173e504867fea0abcbf10c3454bc4355c13710c24d49c4347413b10c811cac434cc13310de8848c436a213ce05e886123a5a21a9109a8861c7e4a21a1e09c8863eea2ef4a910c38fcc44343c12110cbbd4f84370212e10d3d04d8430d6b2610c5cace8431ffd2a10c21ecc84331f52210c7c3cf04331ad2c10ccc74d04317932410cf88c17057021859d940862d5660218b3d9008663ea7fc18f8797f06635a6fc1903693f0615d277c18bc995f063e3267c1849991f0610e67bc1867996f0618566bc1865992f067daa73c18f4994f06124a63c18b498a8d287831f7b3ee0c33ecbb83172b36e0c2aac9b830d6b3ae0c34ec9e8155c18fff9970619be45c18f6f8e44af38316cd2ce0c5b0cd383093524e0d1d04e383204728e0c7ef4c3834cc120e0deb04fd8308c32f60c7decdd83)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9413aa4c799caa9317e732a4c325c8a9331553ca4dfe24b2930a7534a4db9249293091938a4d3924a2930d0530a4c381482931e973f24c7e9cbc9316e130385b92615c20da6a724c2e64ec9308012b24c5b34cc9316e12324c7d84f4930d612d24c339cd4930c812524c5bd4e49316932924c2e4cc4930c532124c7a5cf8931e932e24c5e4cd8930a532624c7b2ce8930c2b2a24c7e2cc8933ed52224d61244225784985be8e86ab0930acd3424c59b490931fe93824c24b4a0930c673024c25f480930c0304c15fe26fb125f8984d29be2615c24f8986d39de26157a5789843d99e2614f647898b959ee2615565b898f9d9ae2615b62d6aa5c4c5b34e7131fed29c4c37b4c7130b9521c4d044419797d89840097626159a6d898b6693626158675898b61956265fa665899f2a9162615567989856d96626197669898570926262dc271898fb0946261ac2618986d39062619ce7e89864097a2671aa6e8985ca93a262d26768985c995a2618a666898b9591a263d267a898bc996a2614a66a89857d92a263d5a72898b6994a26185662898fc590a261b467c898b36972263fda6c89847193226125a748985cc9522612466489868291226180a788987029622612ea68898bbe9222686627089a03887e9aa11370f13044c25d4811316e13f84d5c24be134d093784c7e1c9e131ec73b84c2b84ba115709860099c262d9a470986b29ec26128e5b0984779ac262f2a4b09866d9cc2615b653098b9598c261556430986b59f426fa22368cae84dd424da1308872684d1544408d7509aaf8954263f926509841491426154a790984d2964267aaa690986789242662aa71098bcc94426173261098fb490426bc127e099a7e82e22bc1308013704c30049c130cf13b04c5b34ac1316c33304c34448c131f113d04c2c9cb41316813504cefd4941331953904c7d84a4130d613104c3164841309393e04cb3ccb8130c813604c368c981309933a04c7e4ca8130d933204c214c88131f733c04c25ccb01363f13404c5da490131eb93804c22e4a01353f13004c229c801347f13ff8c5cacbfe31f3b37f8c7ab49fe31fe93bf8d2fc4afe30d8733f8c7ec411f147f18b619efc610f65bf18fbd9afc648e60cbca5f8c7fa4e7e30ac506c354fc615064a10b1f8c5b3487e31eeb3ef8c27acbbe3172b36f8c22ac9be31f3b3af8c31ec7ee555f18600997c62d9a45f19f2a9e7c662aa59f185559a7c61bd649f1856d9c7c6197651f1b578987c6408e41f18b409fbc6168e5ef185ca9bbc63d5a4ef18ff69dbc6173256f186cc99bc6114a46f187029ebc677ea5af1862c85da2d5e30c012578c5b34e5e30b292978c5ca41b3162f1b8a885b3285e336d53e78cfb54b9e336c53678c5e0c99e30acd3a78c2b0ca9e3167d3278c25f491e144f185669e3c6158658f1927f9a3c63cfa48f19e09824b2e1e30a752878d3344c1e30b252078d88c4fee309192fb8c3814dee30d0527b8c3014eee37d712bb8c5b84cee308f123b8dcdc4f6e316f12db8c37c4d6e30a8f25b8d55c42e9d7371bcb894dc6113e637184c790dc6c0e2169ebeb8c23c4bae31ef136b8c2fc49ae31ecf3ab8c5e3caae31f6132b8c35848ae366b116005e5c61002597185619a5c683624971a6389c5c6129e5171842b985c6191e417185a79f9c63ec25e7186b09b9c6f5624e7186409d9c6174656718601999c63f62467184c99e9c617265a718fc99a9c61b264a718bc99c9c610a652718fb9989c61856427184b99f1c612465c71845c9b1c63d8a0af8a638c2004e8e364712a38dbac43f9d64718400911c63ec2787186b0961c6190268718b49921c63d2670718b69941c68662607185be901c610027fb1847897ec6159a6fb1856193ec617fe77b18bff95ec63ffe67b18fb091ec61ac27bb18f9896ec619026bb18b4992ec6172673b18f4994ec62f2663b186b990ec61c167db18645976c614966db18f65936c6185675b19f6a956c6130665b18bc1916c612da79b1854e966c6175a69b18bd6926c63d6a71b1843c946c61cc661b1872485c32836308013f58c7a1cbd630d873758c7d849d630d613b58c3204ad6316933358c7cc48d631fb118105eac610025ab185669aac615864ab185ff9cac63ec252b186b098ac6190242b18b499f2c617265cb18fc99b2c63d264cb18bc99d2c610a654b18b69992c61ae644b184799e2c6149658b18f659a2c6106648b186159c2c612e650b1a198982c69e6240b18f5e9fcc6137a5f3186e69bcc63f9a65e0a798c93f4ae61773186018e692ae630ac33398c5b0c8e630d6b3d98c7cecb6630afb3598c368c966308e33998c248ca66343313198c38e49a61433186179f4c6169e5d318fd89b4c63e620d70a698cfb54ea63167d2a98c23c4ca630cf12298c2b34f26316cd2c98c2ffcd26309832498c5e0ce26309fd2898c25b4c2630a9d2098c5eb4fc631ead2f18c7f74dc6339452718c7e34ec630b892b18c5e24cc630e092318da8c4f4631f852d18c300c191d6a318492928c62d8a7231865c948c617720c8eb118c200484630acd3e18dc344b8630ae13618c25dc98630cf73a18c5b84a86345e13218d5744886316f53c18c5bdcb0631f613418c358490630bfd3818c384ca0630c813018cdb14806316933fe8c264cbfa31f9337e8c314c9fa31e933be8c364cafa3085333e8c294c8fa31ecb3de8c7dccb7a3097335e8c7e2c97a3098339e8c2df4a7a3097d31e8c36dc87a308b93ee8c24b4bba3080536e8c2db49ba30bb73ae8c7b1419f155d1840099746159a45d1a2f09e7462dea59d18b7b9a7463ec249d186b09c746f3c251d186409874612fa41d18b499fb4617265ed18fc99bb4659ca4ed18f499db462f2656d1842999b462f5a46d186b99eb463d965ad186159ab4612e64ad19f6a9cb46130652d1860198b46197242d185db9f346100a5cd186db9b3463e621fb8a668c23c4e9a30ac32a68dcd44c9a317052268c7e1cf1a30d572c68c38bcd1a331552468d4344e1a30ae10bdb54346420260d18bcc903461732) (ReplayFast.packedGroup 6 0x72598bad949661bb662598bfd909662f567c59856d9716616766c598fb1931662e9a7459a2cc951661712645987209116612827859841896166186268598f33921662fce7059864b941663d0260598bc0901661b4e7f9985f097e66eb326f99867393e663d5a77998b6695e6616ea6799b1cc91e663d2e7b998f8e96e6664c66b999d6492e6618ce739984fc94e662fda0bf8b1ccc7d4487330cfd3eccc2da4bb3309e536ccc33549b332c030bc85d666b332559985ca99666182a0e4ca2ccc3004f3336351067856666180269998678926662d9a719985c4946661c821eacb0ccdca64833309a53b4c5fa6618025e998b669ba661aca4e9985b282652ed330cf12b4cd2a64cd332047234cc3424f5331f092d4ccd3f4d533622915a052a66c4520cc6b94cd0a64a5330947314cc7d9cfb914299b04c9f2662e0e5c998f539b266e9324c99ac308c21ae93316c32a4cdf444c9330d6b224cc7dacf133172b2c4cc26acd133087b244cc37ece133202d065e5426663ea1796b04cd4b2481337ce13f8cc59b4be334269378cd60649e330d153b8cdf864ae336519338ccf9548e330aab3d8cc37acb6332047358cc300496330cf1398cc3444a6331711318cc7e1c86330e473e8cc7b1cba330b27368cc5a049a3308873a8cc229caa33411916b659466154a4519a2a89e4663f0e591987239a4663d8e491985939c466110e511984539846677ea4119869c8e6b2fc330c012f0cc33c4dc330831270cc30c4ec331e672b0cc5d9ccc3317e7230cc325cf4331e812d0cc5e04d4330da7250cc7a5ce43316cd290cc7d44c4333e55210cc2aacf8330b9b2e0cc2b6cd8330be1260cc33d4e8330b952a0cd2e24c8332ea3220cc2fb4f0335269147b560662d866819b6f4920661b467019857d940661bf660198b959006613567fe9852d97fa61c766fe9843d93fa63ed677e9865e95fa6107a67e9866391fa613ce7be9867896fa6fbd26be99a7a92fa6119a73e985e494fa610ca63e99e1390fa61b0a2bc6bef4c7f24bbd3082915a05b7a63fba4de9865e9d7a610f655e98b95997a61ad645e98ffd9e7a683d259e9b0f49a7a63f9249e984149c7a68aa251e990bf8ad02c3d327c71f80507a619e27ee9868497ba63e126ee9ab7493ba6568276e98f928851aadd31e673374c5d9c8dd317e73d74c325cb5d30da73574c7a5c95d30ce73974c2bd4a5d309e73174c2e3485d30c3d3e74c304cb9d309fd3674ca3dc5d454ce986009d3a619e254e9848c993a6f85244e987209e3a6128258e98fe89a3a6106248e986189c3a63cce50e98bb3983a62fce40e9864b9fda63d025f698bc09bda63e124f6998aa9dda6a1525769867399da6c0d24769be709eda62cda5b69a6b49ada61a0a4b6986029cda61c0a53698f4b98da618ce43698fd39f5a619ea5d6997519b5a616fa7fc8a6b4d09a4ead31e972ab4d31a4cad30d2522b4cf954f2d30aab2cb4c7a6cd2d30b9b24b4c35ece2d30afd28b4c33d4c2d32ea320b4c35e4fcd316d32f34c2f4cdcd31fa72734c7a4cecd30a532b34c2df4ccd3098b2334c7f2cf4d317cb2d34cfb54d4d358492534c260ce4d309fd2934c300cc4d317f90633509a62d867c69b514971a63fba6c69868197ca298d316c33a34d21a4a8d30da33234c7f7488d30cbd3c34c21ecb0d3172b3434c266c628d48698b7d9c1a61156506986cd8c51ac0d316cd2034c5b0cff530d232fd4c2e8cdf531f0d27d4cbf4cef530abd2bd4c7c94cf530aa523d4c2694f753087b2dd4c31ecd7530a7b25d4c59ece753172b29d4c22acc7530aab21d4c5aacfb53099b2ed4c28ecdb531f3b26d4c27aceb5317fb2ad4c2b6ccb530cfb22d4c2cecf3531f632cd4c5d34d3530c7d24d4c7ab4e353166d28d4c3934c3530acd20d4c5b34fd530bff2f54c7ffcdd530c152754c2654ed5309752b54c8baccd531f652354c7a5cf5530cfd2d54c230cd55317ed2554c2664e5532ea32954c32a4c55317692154c5b4cf9531ed32e54c374cd9530c592654c7a4ce9530d932a54c214cc953098b2254c212cf1530d4b2c54c252cd153092d2454c2774e153169d0536542a61a2a60a9bf94902a6fa521e96bf94c34149e515f29865e9bca6783a08c2a794c5b34ee531f512b94c2af4ce53087b2394c29ecf653172b2d94c2aacd6531f3b2594c5eace6530cfb2994c5f84c65308c32194ce18417317d298b66974a63ea26d29857a934a613ce7529b914954a6b452652997e9914a6157a792984d2964a610f66929853d924a62e5671298555944a63e7661298bd5904a62fc27e2985cc978a63ed26e298f56938a63fd276298633958a63f6266298601918a675927a2985628f702b45316c33514c368c945324fd057d5c8a6187a522985c68b342c45316c32114cd91c15797c29bde4970a6134a6c298682930a6180a74298702950a6408e64298fc3910a63d8e78298593960a6114e682986c3920a63d0e7029867a940a616fa60298f98900a63ee27fc9860197f262da66fc985e993f263d2677c9852995f263f9667c98be591f267daa0982bde4c3004b79316cd35e4cf554979371c939e4c3594a793176531e4c251c879352513ee4db724bb937d112a505b7262d864dc986b59d7263ed655c98b9599726135645c9843d9e7261bf659c9865e9a7261b4649c9861e87bbae3937ec928e4cbf4cc39372c9102350726d59226acbf64c3004bd930cf13764d15449d930d113b64c7c44ad933195396459b264d5a46c98bba9eb262f265ac984e98eb22d5932ea32564c5e4c13a572c998bf9f382a59321550bd558b261a4a6140a164c2004f9930acd2e64c2584d9937d492664c3194e9930a652a64c3994c99309652264c391cf19317672c64c7d5cd19331552464d1544e19320472864c29d4c193376f2064c8404fe934f492fa4d8bc4de9316e10fb753d261a0a7749860295d261c0a6749854f91d26119e7b498f4796d2616fa6b498f9892d26180673498fd894d262d6a6349843a90d2652fa0e0abea4c3004ba93508936a4c39049a93))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4733c2d28a48f0b43053dc2d2e141b455b85854f9ae16539e1e8ea5c2c5bbce70b710529c2c27f4c70b0df521c2c2c0cfb0b08cf2ec2ceb24db0b1fb126c2c5b4ceb0b297d043a55616180265858b66916162d867985ae429661616ca69858bb292616d50a6a28b8c2ca5541c1151858be9986161066418586199fa163d265e858bc99ba1614a64e858f659da1617165685851599a166c6a30fca342c5e24f50b1e8d2d42c85741c116a858f7792a16187a728585c694a16197a62858b6a90a1610f67c858b9582f6ab90b08f13642c2b0c990b16c33a42d6c14a90b1f053242c2214890b1f873c42d28a4b10b43053442c368c910b5ce13842c2dbca10b0caf3042dc414810b09fd3f82c2c0cbe0b174f3782ceb249e0b1fb13b82c5b4cae0b35c1057c59c162f6247058b989ec163d262c00ad82d741496096b0585c882e22960b430506fa5cc1655460bcaa982cc9b4c60b179311fc50c1642aa083abe82c835419795d0584789b41615864d058b619d416bc0a5505840699416181a45058f639e4169452590586d19a416820a490586ef9c416171a5105a7fc984163f8a50f8a082c27f4fc0b0b031a2f578162d866e05b5029381619ae7605a514958161b46660584cf918162d9a7a05861e9681657c20cbcb502c5b0c940b57f93902c2c94a40b09053102c3414840b0a433e02d3014d4515c0586cb9b0161a7272f8a602d3fe4e80b1e772a02c34e4c80b0a3f2202c2e3cf00b2ea32c02c5b4cd00b0dd32402c7a4ce00b08532802c5a4cc00b098b2002c7accfff323e32ffcc7c64dff32fe3044c53fe6187a77f985c6956e2aff30acd33fcc2b0c8ff316c33dfcc5ffcb7f366f935fcc26f497f30dbd39fcc2c9ca7f30bc331fcd28a487f30da33efcc28fcbbf30c3d36fcc2e349bf350f93afcc2324abf31fc532fcd56e48bf30b033cfcc7f3cb3f31fb134fcceb2493f316d338fcc7a4ca3f30b0b30fcc5a2c83f30d8d0fda5fbe618025ef986789bbe616224ef98f889dbe6170256f994108331acdf30c01237cc5b34f5f37ce12d7cc2ca4d5f30e39257cc9554e5f32ea3297cc5b4cc5f30dd3217cc7a4cf9f308532e7cc5a4cd9f3098b267cc7acce9f323e31971553e6100264f98b69913e64bf278f98f49963e614a22b02b47ccede491f33185387cc29444bf150f98678983e669fa40f985c49fde643ea3e20afbcc3004def30cf127bcc3904eef309412bbcc7f44cef30c3123bcc799cf6f317672dbcc5f9cd6f30c9725bcc7c24e6f30ce729bcd2b84c6f316c321bcd29e4faf375b92ebcc32f4daf3087b26bcc29eceaf3172b2abcc2aaccaf30afb22bcc7fecf2f3083b2cbcc33ecd2f30da324bcda9e4e2f3417928bcc2f8cc2f3174306fa505e613ce7e79929f979e64a4e6e7985c6939e61b4e76798f4b959e66d2a66798609919e618ce7a7984fe969e651ee3ac8b53cc2c946e7d4a79ae3c9c9e6eb725279865e989e618f6427984559f1e612f60afcae3cc5b0cd8f30943263cc7e0ce8f375b92a3cc32f4c8f3087b223cc31ecf0f3172b2c3cc22acd0f30afb243cc7fece0f3169b283cc25ecc0f30da3203cc7bf4ff736fb92fdcc204c6e7d6fb9aadc93ee66d2a77b9869295ee618ce67b98f3c91ee675927bb9865496ee61c726bb98b6992ee61ba673b98f4994ee610a663b984f390ee659a27db984c5976e63d666db986d3936e647c60898badcc20f413cd55b9865e996e644ea3944a2dcc3004f3730acd2cdcc5b34d37316c324dcc348ce3731f0d28dcd1664c373315520dcc2af4fd73087b2f5cc31ecdd730a7b275cc59eced73172b2b5cc22accd730aab235cc5aacf5730b2b2d5cc35acd573091b255cc216ce5731edb295cc7cecc5731ebb215cc21acf9730ceb2e5cc27acd9731f1b265cc5a6ce973175b2a5cc376cc97317fb225cc5eacf173083b2c5cc256cd1730b3b245cd8f64e1736dd9285cc7cb4c173166d205cd04e4fe731fc92f9cc2a94de730d4d279cdf444ee731f632b9cc799cce731767239cc5f9cf6730c972d9cc7a04d6730ce7259cc2794e6735251299cc2954c673083d219ccb344fa730da72e9cc34e4da730df5269cc33f4ea731fa72a9ccba8cca7316d3229cc374cf2731e932c9cc214cd273098b249cc7acce27323e3289cc24b4c2730da9044c504e63e9a7e39bb1c978e6114a6e398fb1938e612860df4bb1cc3004ac730cf1331cdc0e48c731e813d1cc5e04b4730d09351cc7c2494736239391cc3614a4730d253a20588e63ea242398fb19f0e610ca5c3984f29b0e619aa4c398bc89d0e6f072543986fa990e619fa443985b48b00af0731f512c1cc5f84d0730b99241cc7fa4104970398600940e619e2603991bb900e63ec67fd9843297f6617926fd985c493f66d7b277d985a095f6613ca67d9a92891f6614aa7bd9856a96f6667824bd8b5ecce62418014bd9870a9cf66103a53d9860c82092c7b30c0121ecc5b34fbb30d652eecc5d94a4a16dd98b6693766abb275d98fab87ab2abb316cd32ecde7648bb30d570f565e766180259d986789a7662d9a49d98fa89c76653a251d98594987663e5241d984549fb663d4e5ed98beb9bb66196e4ed984c09db6619ae56d99c8a99b66fa2246d9869c9eb663e9a5ad991bb9ab663ec64ad9846c9cb6618fa52d984f298b662f2e42d9a9289f36619aa5cd9852a9b3662f224cd98bc69d366169254d9a46c99366128644d98f5b9e3663e3a58d998d69a366663a3122a46cc2194e1b31e79286cc2094c1b30857206cc7de4feb30aa92facc2e14deb33d3527acc8f8ceeb32e6d2bacc32ccceb30ab323acc7a4cf6b30d932dacc79ccd6b30b73189a52d6618027359867894d662d9a63598b6190d663ea27d59a67497566c3326d59869193566174675598f86955665fa66559855e915663f9279598414965663e4a6959855292566134a7159843d9456618f66159853d905662cf67e598b959796611566e598555939662d56765986b5959661236665984cd9196614767a598f9d9696610d66a5984f5929663e36) (ReplayFast.packedGroup 6 0x89938cac5ba451c5519584c1986561b064195935a8fad2fd2b08f12f4ac2b34dd2b0ac3274ac2ffced2b17ff2b4ac7ffccd2b6095234ac38b4f52b1ebd2d4ac36f4d52b0dcd254ac270ce52b2ea3294ac7b4cc52b09d3214ac364cf92b17932e4ac5bccd92b090b264ac2a2ce92b0ad32a4ac282cc92b6895224ac2ad4f12b170d2c4ac29247d1968958bff922563ffe70958698942562e62218eb04ac2004812b0acd3f8ada794be2b0a65378ac39949e2b09653b8ac3804ae2b0d01338add8948e2b49153d8ac5b4cb62b09d3358ac7a4c962b1793398ac2c2ca62b5d15318ac233c862b1fb13e8ac300c10e95d1593569b4561bee4d1598fa9d45610f65515863d994562cf645158b959e456115659158b559a45669fa54e4a48ac23c4e22b0ac3288ac2ffcc22b17ff208ac7ffcfc2b3ac92f0ac5dc4dc2b1f71270ac233cec2b16b12b0ac36c4cc2b0d31230ac2014f42b2c012d0ac3824d42b1e93250ac7f4ce42b0c33290ac234cc42b08f3210ac202cf82b0e0b2e0ac322cd82b1ecb260ac364ce82b0a532a0ac5c2cc82b0a2b220acfb54f02b47e52c0ac59f4d02b0923240ac2ff4e02b0bb5280ac5bbcc02b17d5200ac7a34ffcb083d2ff2c3054dfcb0ad127f2c32f4efcb08512bf2c21eccfcb7c8505ea51f962d9a7be5856196f962ffe6be58fff92f96130673e5845a94f9613fa63e58b8690f9617467de5873197796124a6de58662937965dbe75e5be289579610ca65e5865e9179614b679e586f6967962e5623c4b4f2d639493cb0acd38f2cba8ca3cb16d330f2c2f4c83cb1e933f72c294cbdcb098b3772c7f2c9dcb17cb3b72c24b4adcb3ed53372d6c948dcb0c033d72c2edcb5cb3eb536785ab965d464ae58b699cb9617a652e5947b98b963d2642e585299f39613165ce58fe59b3962f964ce59f5a9d3967daa6cf0aa72c246cc9cb1f1b2272c256cf1cb085937325639619e268e5856692396158670e58b61943965d4660e58b699039613a67f6585e997d96f74a6f658f4993d962f267765852995d96131667658fe591d964d5a7b658be596d96125a6b659f6a92d96136e7365ad9294d9663ea636584fe90d9617fa7d65843d9759618f66d658491935962e5675658455955961746656586b5915963db67965857d965963ff6696586ed925961b4671658be2945966d2a6165a7fc90596129a7e658fc69799614aa7bc4b732c33c49ccb08053b32c3914accb08653332c2b648ccb0bc535825e99611e25a6585669a99615864a658bff9c9963ffe52658517989962cde42658b789f1961be25c6586e19b1962f6e4c6585b79d196f74a54658bb8991963ee244658bd89e1962e62586595af9a1965802486584969c1967d6a50658f499819612fa406586599fe961c165fa586459be963d964fa586c19de96113257a58b8699e96136a47a58636822d2f74b16d32dd2c374cd74b1e9325d2c214ce74b169329d2c262cc74b1eb321d2cfad465c57da58b559769612b60864b6d2c23c49b4b0ac33ad2c8404ab4b2ed132d2cb4dc8b4b08a53cd2c3814b34b0c0534d2dc894934b762538d2dcc94a34b56a530d2c7c14834b08853f52c5d3cbd4b0b6f3752ceb249d4b1fb13b52c300cee0956a5a35299a96f94a093ea352c2b34f54b0ac32d52c7af4d54b0bbd2552c253ce54b64252952cba8cc54b1f312152c30944b9d7ca585669729615866ca59751932962da674a58f699529617a664a58f49912961b2678a58529962963ce668a584c5922963f9670a585b9942962f9660a58496902967daa7f25ad9297c9618066f2585fe93c9619727725864795c961246672585be91c963e627b258fc285ee2b64b0acd3592c2e0c964b0dad04c15cc962d865325841e98c96197a432590f09f49610f65d25863d9b49614f64d258b959d4961156552585559949615f6452584bd9e4962ff65925856d9a4962dfa4925bd129c4961b4651258f8687d8ac24b08d32092c2b4cfc4b1e932f12c5e4cdc4b1fcb2712c372c8f917625840095896159a662585329189612ca5b84bd12c2e34b44b0c153512d2a14944b3fe90fa65c89611e252258561988963fea422586069f0962f7e5c258f679b0962f1e4c259d649d0963e62542585be89d7ac84b0acd2212c2b0cf04b09bd2c12c2ef4d04b1fcf2412d3c145d4570258b66940968b726025afbc90096808a7fc58b9697f163e5a6fc58b3693f16563e77c598aa95f16f48a67c5baa291f16b78a099ebde2d8d1417115bc5865792f12d78b081321a252f161c7273c5866394f168aa263c586ef90f16147e7dc5b5a297716b58a6dc58fee937161a0675c5865e9571614f665c585559171619f679c5af62967165d4669c58b69927161ba671c58f499471610a661c58b499071613167ec58f599db12bd8b0b253762c34149d8b090526025db16cd8a56c5ba7c879dacd8b09192362d5e44f58b0d25121b56b1610026ac5860092b16159a72c58b6194b161b4662c5857d90b1659e67cc58b959731610f66cc598fa93316715e74c58407953163cee64c59751913161a0a78c58b69963163da668c585cc92316133270c58f49943161b2660c58654903162f827f458b4997d1613166f45872993d1616827745849695d161a426745847291d1619027b45854896d162e6209c0b5a2c5b0c968b534510515cd16d9e20b82a9a2c7f74fa09634585c882352868b1fc51c645f5163e325d45844c9b51619d24d458b5483202ea8b0cf12aa2c5b0cca8b217f22a2c20f4f28b0cbd2ca2c21ecd28b0a7b24a2c59ece28b172b28a2c2aacc28b16ab20a2c35acfc8b0afb2f22c20ecdc8b0b3b2722c368cec8b0b8d2b22cf884cc8b0b892322c7f14522d7a458678969162d866a458723929162dde7245841e94916197a6245843d9091614f67c458b3d971162e566c458555931162d56744586b5951163e766445857d9111610767845859d961161b46684585c6921167c42704585c4941163f8a604593d093fe2808b08013fc2c2b34bf0b16c337c2d56149f0b0e653bc2c2594af0b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea32646c268ce91b2af52a46df444c91b30c3043d5123614ea588cbc46dab943eed588da8469a236d5ca488d84979c2361bde4550a846c7edcc11b0d7722a85023663ea7f0d9356827dabe1b0c013786c5b349e1b087b3b86c29ecae1b172b3386c2aac8e1b0b2b3d86c7cecb61b0a1b3586cbb44961b1ead3986cbf04a61b17993186c59b4861b1fe93e86c2064ba1b38953e525b4362d9a4d0d8b619d43617fe550d8556994362d5a450d8bde9e4363f7a590d85519a4362d46490d8b939c436152e510d8f3798436137e410d8b7f9f8361cbe5e0da13a9b8368aa24e0db0fa9d836f41a560d86ff998362dea460d9d8d82d0af41b08012d06c23c4d41b43f52506c33d4e41b580d2906c2bdcc41b4ae52106c7dc4f81b17712e06c5cc4d81b0d312606c7cc4e81b0d4f2a06c2014c81b082f2206c26c4f01b0bb11540560361c0a680d86a792036157a700d843d9403614f6600d8b3d900362e567ff5855597fd62d566ff5859593fd615b677f5859d95fd65da267f5866691fd62f2a7bf5868696fd63eca6bf5867a92fd63e6273f585be94fd63ee263f5976787ad287eb0a753efacba8cbbeb16d336fac2f4c9beb4ae53afac7a4cabeb0a5332fac2bdc8beb1fcb3cfac5f2cb3eb0e0534fac301493eb3ed538fac353ca3eb77310417587d6180241f585669fbd6aeea5ef5853a9bbd62dea4ef586ff9dbd65d4656f58b6999bd613a646f585e99ebd695ca5af58f499abd62f264af585299cbd615ee52f58fe598bd62f9642f59f6a9f3d64d5a5cf58f879b3d663ea4cf5843d9d3d614f654f58b95993d6155644f585959e3d6143658f597689a3d65f8248f58bcc9c3d62cd250f58f34983d61a9e40f585a09fdd616fa5f758bf49bdd613064f758bc19ddd612da7ca4abbac33c4ceeb412123bad39d4f6eb31f52dbad6c84d6eb0af725badc5d4e6eb08cd29bac3334c6eb088d21bad55d4faeb0b892ebac2f24daeb4fb526bac296ceaeb6175072d555d61ad665758bb5915d62e5679758555965d610366975866d925d619562b1ab8bac38eca2eb0d3b30bac5cac82eb0aab3f3ac2cacbceb0a1b373ac2b6c56354e7586789d9d610f656758b3d999d62e5646758b559e9d61ad65a7584ad9a9d616764a75a7da9c9d6119a52758666989d617922f74a13ac33c4f8eb0ba52e3ac7a94d8eb1f39263ac5ce4e8eb0af72a3ac7c3cc8eb39ad223ac37fcf0eb16f52c3acc214d0eb1743243ac7dece0eb0cfb283ac5cacc0eb0aab203ac35acff6b0d3b2fdac3334df6b088d110553ed610ca77b586c299682af6b0ba522a859ed62cda6da4a3dac5b34f76b1ead2ddac59b4fd296bb585ff92ed611d273b59cd694ed6158a63b58fcc90ed619f27db58bec976d62ffa17dcb6dac2a4416b14db585669d6d6bd6a55b5b99a996d67daa45b587099e6d63f9659b586159a6d65e4649b58f499c6d62f2651b5844c986d61c1641b585c59fad653c608b4af5ac2004dd6b0acd275ac2b0ced6b097d2b5ac2df4cd6b167d235ac24b4f56b098b2d5ac2e2cd56b1f8b255ac7a4ce56b1793295ac294cc56b08d3215ac7cccf96b0cb32e5ac23ccd96b0e0b265ac7b2ce96b0c2b2a5ac314cc96b1f19225ac2264f16b3ed52c5ac248cd16b6935245ac2e0ce16b1ee3285ac2804c16b1721205ac2494fe6b0a692f9ac396419a16f35847893cd6158677358ffa95cd6101a6735860691cd6158e7b358b9f96cd63d7e6b358f7892cd617e26634b99ac2b34a66b1783319ac7b2c866b09cb3e9ac2f2cba6b1e93369ac364c9a6b08533a9ac262caa6b090b329ac7acc8a6b092d3c9ac22d4b26b0c6d044c5a4d610024935b09a9c4d6190251358560832d2c26b0801209ac2b34fc6b1ec12f1ac31b479a96e358566938d62d26763584c5958d68b2a092cb31ac2b348c6b43d53d1ac25f4b46b48d5351ac24b4946b3eb5391ad7f54a46b1e93311ac2c2ca8694235a5ac9f0d658825c35865d9b0d677024c3585559d0d62ed67d10aa1ac2b34c86b1ffd221ac7ed4f06b17b12c1ac2ed4d06b2c01241ac7db4e06b1731281ac7c64c06b1f71201ac7accffab085306e957f5610026fd5856693f562da677d5865995f563ee267d58f8c91f562e627bd58bb696f563eda6bd584f492f56190273d584c994f561b2663d58b8582ed287ab1fff3eeadc754bbab0b1d36eacfad49bab1f1d3aeac262cabab1e9332eac5b4c8bab0af33ceac382cb3ab1f7134eac22d493ab17310b725c756d5aa51d5bc6a98756113241d586599fb5615665ed58f599bb563d264ed586c99db5610a656d5848599b561ba646d5855a9eb562ee25ad58b988ed7ad5ab0acd256adb354e5ab1e93296ac2c2cc5ab1ffd216ac2ed4f9ab51952e6ac7db4e6096cd5856693356196674d58f65953563e3264d58bb69465289ab702525ac5e356159a58d5a06a9a356125a48d584c59c35656be50d58f49983562e6222a8a06ac2b34feab0c6d2faac2ea4deab08b527aac382ceeab090b2baac7a4cceab0d9323aacb004f6ab1ed32daac5ec42ee16b55856692d56f4ca7355bf4a94d56153e63558b7b90d5613fe7d559751975562da66d558f699355613a6755586e9955563d26655586c9915562f2679558429965562d2669558be992556131671558729945561216615585459055619e67e558f5997956125a6e55bcca9395665c67655840095956159a66558561919562ffe7a558fff969562f5a6a5585d69295616327255867494956e8aa62558640909562e627c5584e0971563d6a6c5586489315610c6170cba2ac2004a8ab08f1322ac2b0c88ab17ff3c2ac7ffcb0ab0ce9342ac320490ab1731382ac2704a0ab1eb5302ac292480ab0e093fcac5c34bf2b09c532ca5be5610024f9584789de56159a5795856199e562ffe47958fff9ee568b2a5b958bd69ae56175a4b95858c9ce562dd25395864098e562e62439584e09f6563d6a5d9585249b6561c124d958b869d6562d8a55958431996561cc60924a2cada654100179958566966561b5a3aaeb4cac7c64932b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b1d85e492c761b920bd4b98edcdb4139d531d860098c76122a431d85d09f47614c20b98ae8ec23c4da3b16cd268ed5874ea3b0a092a8ec2c14ca3b0d57228ec38bcf23b16af2c8ec5ebcd23b4551248ed9ab4e23b4b59288ec3454c23b7ecd208ec29d4fc3b0e392f0ed387442256e1d9b01831ea9c3b166d35aa5d876b40a16ccab0ec23c4cc3b0acd230ec2b0cf43b0bff2d0ec5ffcd43b1fff250eda074e43b0e2d290ec7af4c43b0dbd210ec7f0cf83b096f2e0ec36fcd83b1f7f260ec3734e83b09c32a0ed9ab4c83b4b59220ec3454f03b0a752c0ec38e4e529681d8b66920762d86701db756940761a2a601dbd7690076115a7fed8fae97fb611ba6fed8f5193fb6134677ed850f95fb655ea67edae4691fb610f67bed863d96fb614f66bed8b3d92fb62e5673ed845594fb6155663ed8b5590fb61ad67ded85ed977b619d66ded8bad937b61bb675ed841d957b612b665ed859d9e7b28bdb178d1cd05e7b619e259edab769a7b61a4a49eda0f69c7b6171251ed85e4987b6bdda083ea0f6c2234fddb6bd91f9057bb619e26eed9f1093bb61baa76ed86e482e22addb08653376c36148ddb0df536705ebb619e25aed8b619abb694da4aed85429cbb62d0a52ed8f4298bb616ae42ed84979f3b61a5e5ced8f579b3b616124ced86449d3b63e4654ed871c9c3b2c9db0aaf2276c20f4f1db0cbd2c76cb1e4d1db167b2476c3534fb4970edb536943b615ea60ed8557903b69ada7f6d841e97db6197a6f6d843d93db614f6776d8b9595db61556676d84b591db613367b6d850d96db6b11a6b6db1b692db63e9e736d860194db66ca63ac8b1b6c300486db1fe93eb6c27e4badb0b9936b6c268418e14d6daab69d5b69b1a1fb6aab6df9b4cadb168f22b6c2df4f2db237d2cb6c5b4cd2db0bd324b6c7a4ce2db0a5328b6c262cc2db1fcb20b6c5f2ccd097e6d8b66979b63d5a6e6d8f9d939b62e56766d8b35959b61536666d8f3d919b615fa7a6d90ec969b612d20978b536cf9d410c94a6db3569c9b62fde526d871c909b2c4db083d1b08509b619e27c6d8b61971b615ea6c6da26a931b62fea746d8706951b6121a646d8feb911b61bde786d8544961b617be686db4d6921b6141e706db7d6941b61aee606d9668901b6107a7ce0bfd6c3204bf5b1eb107045beb63e3a4fad90369deb664da57ad8bc999eb615a647ad84399eeb62ce65bad86799aeb618564bad9f6a9ceb611e253ad856198eb6663a43ad85c19f6b62f065dad95ea9b6b6184a4dad84e29d6b61b8a55ad8704996b647f245ad84919e6b62d2259ad84ec8a58ad35b16cd24d6cc7d4e35b087b28d6c5cacc35b0c6b20d6c2f6cfd5b1f3b2f56cdd546c216eadbd5693ab6173e76ad842f95ab62e5e66ada26a91ab614ea4b58bd56c23c4b55b0ac33556d22b4955b17f53956c7fd4a55b080d3156c3034855b17d73e56c7abcb95b09ef3656c2fbc995b1f3f3a56c7bc4a95b0bf13256d2d64895b7ecd3c56c29d4b15b09773456c38e4cc6948ad871c9c2b6180250ad8b66982b6865a40ad85949fcb616ae5f2d8fab9bcb63fae4f2d869b9dcb696b2572d853a99cb65d46472d84e99ecb695ca5b2d8bc99acb6662a4b2d850d9ccb61556532d935698cb614f65098a196c3004fa5b16cd2e96d7734da5b0c652696c3594ea5b17652a96c34bcca5b17ef2296c247cf25b0d812c96d8f64d25b4b592496c29d4e25b2ea32896c5b4cc25b1ed32096c274cfc5b0bd32f16c7a4cdc5b0d932716c5e4cec5b0a532b16c79cccc5b098b2316c7f2cf45b0b732d16c24acd45b17cb2516cfb54e45b422d2916cc7d4c45b26ad05fb508b6159a7c2d8561970b62d866c2d8fa8930b610f6742d863d950b62e56642d8455910b61ad6782d857d960b610d6682d86ed920b6fa22702d86d1940b611c6602d8491900b62cfa7fcd8bc197f3613066fcd84b693f36180677cd849695f36197267cd866791f362f5a7bcd84d696f36f8a26bcdb66892f361b0a73cd84c794f3612c663cd872290f36128a7dcd868688d52bb9b494d36e6dd7349b9b0a1f3f665d736839a55cd843799736e39a45cd853a9e7365d4659cd84e99a7362f2649cdaf8690232e39b0abd28e6c21ecc39b6175053d50736dd9a7ecd98aa97b36420262f0b766c5b349d9b16c33b66c3374ad9b1ea33366cabd48d9b5c8d3d66c21ecb59b0c7b3566c29ec959b167b3966d39d4a59b172b3166c22ac859b0aab3e66c5aacb99b0a753666c2cac999b0d6b3a66c7c6ca99b0a1b3266c256c899b2ed13c66cba8cb19b17993466c5b4c919b1ed33866c274ca19b0ca93066c7a4c819b0d933fa6c5e4cbe9b17d337a6c7f2c9e9b0b733ba6c33ccae9b3ed533a6d55348e9b0cc53da6c3494b69b092535a6dcd34969b26ad06875cd3611e2534d867898d362cd2434d856c9f53617225d4d85279b53617124d4d8bc29d53611920e08aaa6c2194ca9b0d8522a6c9ab4f29b0d0f2ca6c59a4d29b7849052752536e09a714da6269453642ea614dbb2690536d49a7e4d957a979363eee6e4da73a9393614ea6ae4bb26c33c4ac9b16c33326c28348c9b0e0d3d26c35dcb49b7b8d0fa65a93696b24a4d853a9c936d5ca524d97519893613a6424d8bc99f136b09a5c4d98fa9b1364d5a09b6a626c24bce89b0def2a26c287cc89b4b592226c29d4f09b0abd2c26c21ecd09b172b2426c7cec8f69704d8f9294136154a604da24690136b91a7f8da84697e36911a6f8d867893e362d86778da9c695e36141a678d870691e362e9a7b8d859d96e362d566b8d8b3d92e3663ea738d9cd68283aa71b0cf131c6c5b0c871b4b593ec6c7a14bb1b1f2336c6c33d49b1b08013ac6c23c4ab1b4ae532c6c7dc48b1b17713cc6c28c4b31b173134c6c34c4931b1f3138c6c5ac4a31b168f30c6d8a34831b08ab3f46c366cbd1b0c7b3746cc7d49d1b09f73b46c81b4ad1b3a5d3346c38248d1b3eb53d46c26c4b51b1eb13546c7d3c951b0c813946c2fe4a51b09fd1b6258a362d36428d84bd9f23615fa0d78ae46c5b0cd91b) (ReplayFast.packedGroup 6 0x7a0386159680e7daa6a0385c19280e2f06720385fe8cf22a40753bd2dbe5880e2ffe4203b5fe9f00e2e725c0387079b00e615e4c03a7fe9d00e3ee254038bb89900e1002440384789e00e159a58038b989a00e1a6248039d2e9c00e1c12500384969800e47c640038f589fff63d525ffd9c1e82262dffb24d5064053ff62fa677fd841995ff63d2667fd8bc991ff619667bfd85c596ff647c62e6cb5fed220497fb16c339fec5c4ca7fb0d1331fec368c87fb0afb3efec5cacbbfb087b0f9e5b7f6159a4dfd8bff9d7f6197a55fd843d997f62e5645fd85959e7f63d7659fd84ba9a7f6a9fa49fdb5729c7f612fe51fd9751987f62da641fd8f699fbf613a65efd86e99bbf681fa4efd8f499dbf61b2656fd8bc999bf610a646fd8fb49ebf62d265afd8be99abf613164afd87299cbf6121652fd854598bf619e642fd8f599f3f6103a5cfd84969b3f6f32a4cfd8b819d3f6df2a09ceaa7ec3004c9fb0a15227ec2d04f1fb17412c7ecba8cd1fb0801247ec5b4ce1fb40fd287ec7a4cc1fb16931dfb503f6159a7f7d8b6997df61ba66f7d8f4993df610a6777d84c595df63d66677d849691df63e327b7d8bd682c62b6fb17ff35bec345496fb488139bed89f4a6fb097f31bec7c7486fb76bd3ebec32f4bafb087b36bec31ec9afb172b3abec22acaafb0d6b32bec2bec8afb1ffb3cbec7c6cb2fb17df34bed45f492fb0ba338bec2bd454c5517d8678985f62d86417d8bff9f9f61b465e7d84719b9f694fa4e7d857a9d9f6e6da567d9791999f6139e467d844c9e9f66d2a5a7d86549a9f6109a4ebca53ec5ffce4fb0e0f293ec35d4df59627d8bff909f6bb7a7c7d8bff971f6157a6c7d853d931f61556747d867d951f61186647d8b81911f6139e787db8de961f62cea3ac8b43ec219490fb0825383edac7419e1507d8709981f62ffa0b82a03ec2194ff7b0cc5376e57ef62ffe6fbd865493ef6155277bd846c8383aaf7b0c0133dec33c48f7b0b893ddec2a34b77b589d35dec7d8c977b0b4139dec7e0c97b153bd86c298ef6114a43bd855298b22fb7b23e30f8c576f6120a6dbd8502936f6109e75bd84e7956f6e37a237cb2dec7dc48b7b17713cdec24c4b37b0b3134dec26c4937b0bb112c05c6f62da651bd86e9986f63d2641bd84299faf613165ebd8f599baf647c66e34a75edac142db176bd8bff8956aad7b0ae10f8359af615c21776a35ec29d4f57b16f52d5ec5a5cd57b4ae504b852af619e272bd8b6194af68aa262bd86d190af6d78a0864be5ec20f4b97b0cbd365ec21ec997b172b3a5ec31aca97b0bdb1b08592f614ea2ea2a25ed58742edd78bd8b66962f63ea268bd84b0922f62dc270bd8b97942f6aa7a60bd840c902f6142a7f3d85cc97cf610366f3d850d93cf62e56773d855595cf61b56673d863591cf612d67b3d84cd96cf614f66b3d865e92cf6107a733d8f7694cf62ea2633d86fc90cf614e20e60be9ed54f4ba7b0819369ec2e649a7b0a1b3a9ec2aace879553d8600994f62d9a453db31e9e4f61732593d840d9a4f61436493d870d9c4f62e56513d8555984f61356413d85959f8f614f65e3d8b6d9b8f616824e3d865e9d8f63dca563d84f683652cc7b0c01231ec5b34f47b0ded2d1ec7fb4d47b0cbd251ec21ece47b0a7b291ec5cacc47b0aab211ec2cacf87b0adb2e1ec2d04d87b1ee506ca530f6ac3a1fbeba1ec29ecd881543d8400990f611e2443d85089e0f61222583d86439a0f61272483d912a9c0f616b2503d8669980f61b261fb2a01ec2dd4ffbb3ac92feec7ec4dfbb16d327eed53e4efbb1e932beec39445c4567dd860091f762d867bdd8bff96f763ea26bdd85cc92f76fdba73dd8bf094f76174263dd8bef90f76107a7ddd865e9777653c26ddd843d93776aeba75dd8b95957763d7665dd857d91776103a79dd86f18368ab3bb0cf134eec20f493bb0cbd38eeca784a3bb31d130eec21ec83bb1ec92f6e5fb767eb20c00af6ecc30c17116edd8bff93b76157a76dd843d95b7618f666dd8b9591b7611567add859596b7618d66add86b592b76123672dd85ed94b76147662dd8f5d90b7615f67cdd86759737613d66cdd8f8d933762eb674dd86ed95376f33a64dd8bcf913761c7278dd8678963762d9a68dd8bff92376acba70dd85bb94376d6ba60dd85c49037617927f5d86e497d762fbe6f5d841e93d7617aa775d8ff69f972aebb17ff33aec20648ebb0b993daec5f7cb6bb083d18e85ad7618024b5d86789cd762d86535d8bff98d761212435dbcae9f5761b465d5dac4e9b57616824d5d840c9d5761732555d8bef99576107a455d85268c742f2bb16c32caec5ffcd2bb1fe324aec204ce2bb0be328aed7974c2bb17df20aecb664fcbb343904cc5797618026e5d840c93976103a765d85d082e62acbb0cf1332ec5b0c8cbb17ff3d2ec7c74b4bb405d352ec2e2494bb1789392edb174a4bb0da3312edf14484bb08e33e2ec273cb8bb1f75384e5b17618024c5d84789d176151a545dac4e991761682445d86909e176604a585d8bc99a17615a6485d84199c1761c12505d9d949817611222954a02ec23c4ff3b0ac32fcec5b0cdf3b17ff27cec2324ef3b0bc52bcec7f14cf3b09cf23cec368cf73b08e92dcec2e8cd73b334525cec32cce73b16b329cec7a4cc73b179321cec5f4cfb3b1fcb2ecec33ccdb3b0e0926cecfb54eb3b09232acec2494cb3b17fd22cec5e144459799d8678966762ffe699d868a926765a6e719d85bb946761a72619db24e9067617127e9d85e297a76139e6e9d842c93a76735a769d847495a761c1e669d856c91a7611b27a9d86c896a7619526a9d85b492a761632729d8f5c94a761966629d8f4990a761b667c9d8639972763ce66c9d8bb9932762e96749d845c9aed2a93b7d510fa4592762ffe449d842c9e276735a571cac4ec2a34d7b1689d98e89227667320b98b84ec7c74a13b08e9304eccd14813b0cb33f8ec7accbe3b2f23378ec7a4c9e3b08533b8ec200cf639571d96668383ace3b1e93238ec214cf63b1fcb2d8ec2f2c4545)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c41055e5404e2d9a60138f569004e2ffe7fe38f9d97f8e19766fe38b9593f8e155677e3843d95f8e3df667e3b9f191f8e63ea7be3860e96f8e10ba6be3844c92f8ec586097eb9f1d940c2d8553e38b6198f8e2ffe43e3a5319f78e94525de398fa9b78e2fbe4de3bc519d78e187a55e38ba28368acbc717ff22f1c3454f3c76f232cf1c383cd3c7173924f1d158ce3c7656328f1d558cc3c7080120f1c23c4fdc70cf12f71c2b34ddc716cd2771c5b0cedc717ff2b71d2d8ccdc7092d2371c8f8cf5c708992d71c7ab4d5c70cb32571c2acce5c716b32971c7cecc5c70cbb2171c7a4cf9c70d932e71c5e4cd9c7172b2671c2aace9c716932a71c394cc9c70ad32271c5c6cf1c7176b2c71c346cd1c71efb2471c5f7ce1c70c3d2871c368cc1c708592071c5d14fec72ccd2fb1c2b64dec70b8927b1c2244eec708c92bb1c3344cec70e0923b1c2944f6c70c812db1c2b94d6c708b104e052d8e2d9a73638bff94d8e131663638f4990d8e19667d63844c9758e183a6d638f8e9358e12fe756384498844aaac73be13d315958e19526e62a2b1c2004f2c717d32cb1c20ccd2c7790324b1c7a4ce2c7179328b1c32ccc2c70b8b20b1c8f8cfcc730252f31c2a843e316e638b669398eb8c676638f569598e3e7666638b959198e10f67a63845e9698e3e7a6a6384498d00a94c716c33931c5a94a4c717133131c344c9b45426385a29f18e172216d8ae31c3774d8c77fa32631c262ce8c70d8b2a31c2e2cc8c71e932231c364cf0c717932c31c234cd0c708f32431c29cce0c708332831c2eccc0c70c2b2031c7e64af457fa3856697e8e2d9a6fa3849693e8e5e7677a3b65187ab2af4716c333d1c5ffc8f47098b3dd1c7e2cb7471e9335d1c294c974717df39d1c32cca7471ecb31d1c314c87470c3d3ed1de68cbb4716a536d1c5c4c9b470da33ad1c2becab4709fb32d1c5cac8b4716ab13015e68e100259a384789a68e158649a38bff9c68ed14651a38f8c9868e19d241a386409fa8e11825ea384d49ba8e19a24ea384279da8e1ca256a386ec99a8e1c8a46a387049ea8ef1465aa3855e9aa8ed9464aa39c119ca8e12fe52a39f6a98a8e170642a385fe9f28e124a5ca385228248ad9471f3b2651c32ece947172b2a51c2aacc947171b2251c346c580578a3843d9628e54060c7ab451c2b0c914716c33851c3074a1470d193051d28a4814717d93f91c368cbe470dc516095bc8e10024f2385669dc8ea0865723a89199c8e1132472391f19ec8e13165b2386c59ac8e17164b238fc59cc8e3d26532386c998c8e2f26432385299f48e11a65d2384799b48e14e64d238fa59d48e1066552386299948e1002452384789e48e8906592395869a48e1902492384229c48e15227184a891c2b34c2470cb32091c2accfc4716b32f11c7a4cdc470d932711c5e4cec4716932b11c5f4cad056623854894e0a8c4716cd3d11c5ffcb447166d3511d130c94470c1d3911c7a74a447099d3111c33b48447097f3e11c5e7cb8476fad3be15b08e10024c2385669d08e3d5254238b549908e125a442384c59e08e3f1658238f499a08e14a6482386599c08e13e6502386299808e3e32402386409ff0e15425fc3844a9bf0e166a4fc38b9a936d2ef8717ff2be1c383ccf87173923e1c5b0cf78771c32de1c284cd78716a525e1c5c4ce7870d1329e1c368cc7870afb21e1c27ecfb87172b2ee1c5aacdb87171b26e1c2c6ceb8708592ae1c2364cb870ca922e1c2264f3871eb32ce1cbc8cd387085324e1c2f2c408571c3845e9470e10f661c3863d9070e2e567ec3845597b0e16566ec386b593b0e123676c385ed95b0e15f666c38f8d91b0e10b27ac3b16196b0e11326ac3865492b0e11b272c386c294b0e1a4a2cfab161c32cc85871eb33e61cbc8cb9871e933661c214c99870e133a61c262ca9871fcb3261c2f2ce68944c38b619e30e2ffe58c3bb5e9a30ea48648c3868a9c30efe8650c387079830e2e7240c3b9fe9b7f2fe8708012fa1cba8cde8716d327a1c274cee8740fd2ba1c7a4cce87179323a1c33a4f68716932da1c5f4cd6870ad325a1c282ce6872e2d29a1ce5541901634385ff90d0e2ffe7d438fff9750eb2866d43858c9350e2d6675438bc99550e15a6654385059150e5b1a2e2cbca1c7ac42d41594384009a50e159a49438be99c50e106651438f499850e2f26414384699f90e19665e438bd99b90e17264e4385c59d90e11325643858c9990e125a464384d69e90e19d25a4386409a90e15224a43b6da9c90e3db20cd0a921c5ffcc487179f2121d0c0cf8870e0f2e21d880cd88708012621c2b34e88717ff2a21d3c0cc88772832221c5e94f0871ea52c21d3ff4d0876fad2421c25fce08763832821c7aa4c08716a92021c24b4ff07098b2fc1c362cdf070b8b27c1c7e2cef071e932bc1c364ccf07179323c1c294cf70708d32dc1c23ccd7070a7325c1c7d2ce7070c5329c1d120c190163838bff90e0ea3067d83844c9760e16326d8395869360e3ed2758384749560e170a658384e79160e109e79838b819660e54266983840e9260e3ef671838b9587aeaa3070acd30c1c32cc83070ab33f41c5accbd071e933741c364c9d0717933b41c5a4cad070c733341c262c8d07174b3d41c394cb5070ad33541c33cc9507528304965ca0e97fa5202a941c2004c50708f12141d120cf9070c812e41c2a44d9070ae52641c2704e9070cd12a41c3944c90708b107045120e1586788385ff9620e19d2688398d29220e14a2708384e29420e19a26083861c9020e17b27f03852c97c0e2fba6f038671824929e0716cd3b81c5ffcae070bed3381d380c8e07097f3d81c224cb607627d3581c7a94960708c33981c33eca6070aab3181c29ec167943038b619f40e2e725d038f9e9b40e10f64d038b959d40e15f65503a9019940e2e26450386898368af2070acd2c81c5f4cd20708332481c7a4ce20717932881c32ccc20709f32081c2e2cfc07092d2f01c8f8cdc0734af044c5380e158676038f8e9580e64da66039e519180e2f26) (ReplayFast.packedGroup 6 0x16cd3cf9c5ffcb3e7087b34f9c5cac93e71f3b38f9c7ab4a3e7166d3e19587ce112641f3a9799fbce2ffe5ef399b99bbce2ffe4ef3871a9dbce10ba56f3a37999bce15c20b76a379c5b34f5e71f392d79c3414ae656af3840092bce19c272f38bb083202a5e717ff3179d76cc85e70c1d3e79c7a74b9e7085d3679ce08c99e70c5d3a79c5e7ca9e71f3b3279c32ec89e70b773c79c5cacb1e70aab3479c34e491e7087b3879c7beca1e717ff3079dd5cc81e717393fb9c383cbee77fb337b9c2b349ee71ecd3bb9c2ba4aee7080133b9d3ff48ee752d33db9c32ccb6e70ab335b9c5acc96e71e9339b9c364ca6e7179331b9c5a4c86e709533eb9c7eccbae70d4b36b9c2b4c9ae70cf322395d5ce159a55738bff995cea0e645738f669e5ce4526597385619a5ce2d8649738bff9c5ce2fbe51738574985ce3e32417386599f9ce15665e738b599b9ce3d264e7386c99d9ce2f2656738be9999ce1b66467386399e9ce3f965a738fd99a9ce1a964a7385699c9ce19e65273845e989ce1bba4273861e9f1ce1b465c7385d19b1ce12464c7386e29d1cea76654738bec991cefda61f98a239dfb4cf0e70c812c39c2944d0e71fe52439c5a84e0e7087111fc541ce2ffe60738bef901ce106a7d52bfd9c5ffcbf67173937d9c383c9f674ffd39695dece1ca257b3852889952cf67080123d9c3254f7670a952dd9c7c84d7670cc1064052ecefdba0b40b9d9d4ef410c953b3840098ece2d2643b386399f6ce436a0c80aed9c5ffcdb67473326d9c5e7ceb670e352ad9d22cccb671ea522d9c2294f3670a052cd9c2414d3670d0524d9c273ce367084f28d9c2ddcc3670d3920d9c2af4fd67087b2f59c31ecdd670a7b2759c5caced6708ab2b59c2aaccd67091b2359c7cecf56709eb2d59c7c6cd5670adb2559c5b34e56717ff2959c7ab4c567166d2159d188cf9676dfd2e59c27b4d9670a752659c2654e96708592a59c7b94c96708e92259d7ef4f1670b692c59d8d0cd16778a30707522ce2ffe70b3a799942ce16ee60b3869c902cebe667f3384ba9188abe6709753799dc94cd7254f338b669dcce3e725733908099cce62aa7150a399c3454f6670e39359956cce2e8a08d8b599c5ffc96675c333999c2ddca66766333199d94cc866722933e705f4ce46fa5d3386e99b4cee37a4d3384299d4ce123a55338f748ca8aca6717ff2299c7a94f26717392c99c383cd26730af2499d3ff4e26717df2899c20d4c26776332099c29d4fc676b932f19c2474dc670ae92719ddb4ca5a576338b66958ce9ba61eacb319c5ffc8c67166d3d19d08ccb46717393519c383c94674ffd3919c5f7ca46708353119d2b4c898542338bff9f0ce45265202ae19c33c4d86716cd2619c5ffce8671f392a19c3414c8676dd32219cc554f06717df2c19df384d06753bd2419c20f4e0670cbd2819ca784c067087b2019c29ecffa7167b2fe9c5cacdfa70aab27e9c5aacefa7085b2be9c28eccfa70cfb23e9c256cf7a750812de9d71a4d7a708c325e9c5fb4e7a7170329e9c2fb4c7a7099921e9da1f4fba734392ee9c7b2414996dd38bff88a4a9ba716c33ae9c5ffcaba71f3b32e9c32ec8ba7172b3ce9c2aacb3a71f7b34e9c7bec93a708c338e9c330ca3a72f7330e9c368c83a70cfd1a395fb4e11e25ed385619bb4e17fe4ed38fff9354aeda70cb32b69c5acccda71e932369c5e4cf5a716932d69c254cd5a70ad330a952b4e81a672d3a16994b4ed62662d38b548226285a70acd3e69c32ccb9a70ab33669c5acc99a71e933a69c364ca9a717933269c5a4c89a70c733c69c262cb1a7174b3469c394c91a70ad33869c33cca1a7092d3069c7aa4a50540d384009fd4e47c65f538f8a9bd4e13164f5386c59dd4e171657538fc599d4e3d26475386c99ed4e2f265b5385299ad4e11a64b5384799cd4e14e653538fa598d4e18a64353b31185b42faa7167535c95754e42026d5398aa8b4da9aa716a93aa9c2a44aaa70cd132a9c39448aa70e093ca9c2114b2a71f5934a9c256492a716dd38a9c7e8ca2a709d904925854e10024153bb299f94e19025e538ff29b94e14a24e53bca188fe2eca708f12b29c2a44cca70cd12329c3944f4a71f712d29c38c41c116a5386648382294a70b310fb85c94e2d9a52538bff9894e1a2a4253aa299f14e1c1e5c538b9c9b14e42264c538b669d14e76aa73e2aa29c2ba4c8a778532229dfe4c1631785385ff9614e2ffe68538fff9214e196670538b599414e3d2660538bc99014e2fa65542bfc9c2b34bf2716a937c9cba8c9f2716d33bc9c9a8caf2754f933c9c7a4c8f271e6d3dc9c3944b72709c51fbe5ae4e2ffe4b93b2f19ce4e2f3e5393a18998e4e2f4a43938b9c9f64e1c1e5d939cd69b64e12fe4d93842e9d64ecb265593b56482b4acb27629322c9c33a4f32725632cc9c2004d32708f124c9c2ffce32717ff28c9c7ffcc327169320c9c5f4cfd27098b2f49c3204dd273ce32749c2a44ed270cd12b49c5b44cd271ed92349c3944f52717d52d49c3824d5270c0b2549c2114e5270d932949c7ecc12b16293856690a4e2d9a7c93bb899724e3d266c938be99324e18e6749384c59524e125a64938f549124e3d5a7893858c9624e3e7668938b599224e2e5670938bc99424e10f6609385059024e5c5a7f13859e97c4e1ca26f1384e293c4e1bba0c38bb89c2ffcae270cb33389c292c8e270b193d89c7c64b6271ea9044e5ac4e10024b1397369cc4e3e3253138fc598c4e19d26ffca189c5ffcfa2779132e89c383cda2716cd2689c5ffcea2739ad2a89c25fcca2708932289c217442257913bb099644edc266913b9f19244e15f671138f7d9444e2e56611385559044e10f67e13865d9784e58821f3cb709c5b349c272be1045e5d84e1002561385669984e2ffe4613a8099e84e19525a13a5319a84ed0264a1387229c84e5e76521384279884e125a421384d49f04e13165c138fc59b04e3d264c1385299d04e1966541386299904e19024413a9f19e04e19d25813860e87c62d02778a32409db28ce027)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58eb2675c2694e9d77d112a75c35acc9d7172b2275c2eacf1d7081b1050563ae100268eb8fa8923ae6d1a70eb9de6943ae155660eb849d903ae2f567f6b850d97dae11566f6b8f8d93dae2fc2776b857a95dae3d32676b845291dae1c0a7b6b860296daea2d66b6b842b92dae14ae736b85c294dae158a636bb92590dae7daa7d6b8fe5975ae18566d6b8f49935ae2f26756b8b69955ae1726656ba5298e84a8ad72c413cb5cc204b2d70a7734b5c2bd462c5496b84db9c5ae2f2e3080a8b5c3004c2d716cd20b5c2ca4fcd71f292f35c23642f2d6e6b843d939aeeea23f00bb35c276cacd70ddb3335c5cac8cd708ab3d35c35acb4d7093b3535df44446014a6ba0d59c9aeab56526b8f8c989aee0d6426b8b499f1ae17265c6b86299b1ae3d264c6b8bc99d1ae14a6546b8f65991ae1856446b8fc599aaaf0d70c012c35c2d54d0d708d52435c308413c9706b8400941ae3ee2606b8bb8901ae2e627fab845083202bf5716cd37d5c7ab49f5767b523da5deae2ffe57ab843f99eae2cfe47ab86e39eeae102e5bab841b9aeae135e4bab8ff79ceae103e53ab869f98eaec3e643ab84bf9f6aef5565dab867a9b6ae1c724dabac559d6ae183a3162aad5c32cccb571eb322d5c7a4cf35708532cd5c262cd3571fcb24d5c2f2ccd5571ab8478946ae56be61ab86d89694a835716d33f55c2f4cbd571e933755c294c9d57098b3b55c7f2cad5717cb3355cfb54e68946ab8be983822f5576aab2d55c38e4b1556aab8bff92aaecde672ab8bff94aae14ba62ab8bcf90aaed5e67cab8b49972ae17266cab8629932ae3d2674ab8bc9952ae14a664ab8f65912ae185678ab8fc5997cab157494b3455d3f2c9157592b3855d3e2ca15716e13055c5ffc8157179f3f95dbcacbe57778b33795bcae2ffe4f2bb3799dcae1002572b856199cae2ffe472b848c9ecae1c0a5b2b86029acae109e4b2b84e79ccae19ea532b8fb098cae1ac2432b86409f4ae2d265d2b85c99b4ae3d264d2b8bc99d4ae3d96552b8615994aea0fa452b84919e4ae3cfa4070ac95c2004d2570acd2495c2b0ce2570bff2895c5ffcc25736d52095c5e7cfc570e352f15d7f2cdc570b772715dde2cec570e052b15c3014cc57084f2315c273cf4570cf52d15c7d84d4570d612515c3204e45716932915c264cc4570b932115c7a4cf8570d932e15c5e4cd85708f32615c292ce8571f732a15c30acc8573ed52215d01c4f0570d7d2c15c79f4d05716832415c2a74e05709232815c2db4c0571ec52015c33e4ff9709b9049257f2e7d6a6fcb9a6a8c5329f9717ff3be5d492caf97229333e5c5ffc8f9774cb3de5dcf2cb797179f35e5c33d497974ecb22a55cf2e3eea53cb8bff98f2e9d9643cb85bb9f72e8c465dcbb2f19b72eeb964dcb85748cd12eb9717ff2ae5c32cccb971eb322e5c7a4cf39708532ce5c262cd3971fcb24e5c2f2ce3973ed528e5c5e0cc3970b8320e5c200cfd9744f12f65c273cdd970805042753b2e158676cb8bff95b2e1c0a66cb860291b2e109e7acb84e796b2ea2966acbb2de92b2e144a72cb8f6294b2e2da662cb85e990b2e3d267ccb85299732e3f966ccb8be59332e4bc60922ba65c5ffca9975f4b3265c7c74899736353c65c2ddcb197098b3465c381491970c053865c7a4ca197084f3065c273c819716d33fa5c2bd4cb795f4b85669bd2e2ffe4f4b8bcf9dd2e19ea574ba2a599d2e1c0a474b86029ed2e109e5b4b84e79ad2ecb7a4b4b8b699cd2e17a6534b8f4998d2e14a6434b84c59f52e3f965d4b8be59b52e7daa4d4bb2a59d52e125a554b84b68e692ca970c032d925152e2ffe794b85bb9652e8c46694bb92990c4a929717a538a5c7a94eb15514b85619852ecb7a414b8b699f92e13a65e4b85e99b92e3d264e4b8bc99d92e14a6564b8fe59992e19e6464b8be59e92e7daa5a4ba83e9a92e124a4a4b8fc28248ae497584b04925492e2ffe624bbac59092ee7c67c4b857d9712e3df66c4b8b959312e1556744b843d9512e1976644b91499112e2d9a784b8bff90e2ab09708f33425c33cc90971e933825c5e4ca097098b3025c7f2c80970dcb3fc5c5e0cbf1744f105c15be2e54aa16b8a7c5c5ffc56e5778bbac595e2e8f16678b9b099cf8a8f17758b3dc5dcf8cb7170afb35c5c7bec9717172b39c5c2aaca717081b31c5c32ecbb15438b8bef9f62e6eaa1f3caec5cbf04db17491326c5ca3542d99758b84009562e11e2658b85669162e2ffe798ba3859662e1472698b8f9c9262e2e72718b85bb9462e1c1e618b85709062e735a7e8b993697a2e40da6e8b8f8e93a2e2f26768ba96995a2e15a6668b843991a2e2ce67a8b867996a2e16966a8b846592a2e1856728b865994a2e7daa628b8f4990a2e2d267c8b84c59722ea1166c8b8f669322e3d52748ba2419522e1902648b85489122e19a2788b87289622e1c12688b84229222e124a708b84ec82562a1170acd3045c2b0c81177ed33f85c24b4be177b0b3785c2ba49e170c253b85c3114ae1753b33385c2f741245470b871c9242af61708012d85d4b4cd617326d2585c81b4e6170cb32985c5e4cc6171e932185c2b4cfa1708732e85c33ccda170b4b2685c30acea177ed32a85c5a4cca173ed52285c3204f21709252c85c2944d21709c529825242e2ffe710baef99442e2cda610ba9de9042eefe67e0ba7f99782e2f3e6e0b8b709382e4526760b86009582e19e2660b8bff9182e62aa7a0b855e9682e42026a0b863d9282e14f6720b8b3d9482e1156620b85559082e2d567c0b8bad9702e1bb66c0b8bd59302e12b6740ba03e9502e15ea640b8bef9102effe6780ba0059602efdba680b85a09202eb3ba700bb3ee9402e151a600b86a48eca2801717ff37f95ffce2ffe5ff385cc9bfce3fd2731ca7f9c38d4baa577f38bff95fce16ee67f3b5f991fce3dc27bf38bcf96fce1c6a30feb5f9c5ffc97e743f339f9c5e7ca7e70e3531f9c33d48c4543f3bb5e9f7ce8be6173caef9c5b34dbe717ff26f9c7ab4ebe71f3b2af9c5cac552565f38fba90bc28be7) (ReplayFast.packedGroup 6 0xc2b36bdc22649af709233abddb08caaf70c4532bdc318c8af70a113cbdc24442eb1597b86789a5ee117a497b843d9c5ee18f6517bb735985ee2e56417b84559f9ee1a9a5e7b84a69b9ee1ad64e7b86759d9ee3e36567b8bad999ee1bb6467b85c49e9ee84c65a7b85c89a9ee168a4a7b95e88eca2e4f70801293dc23c4c4f70cf1213dc3744f8f717d12e3dc269cd8f70d39263dddeece8f71ffd2a3dc2ff4c8f72f23223dc2264f0f70ca92c3dd3eecd0f70ba7243dc22f4e0f7087b283dc31ecc0f7172b203dc22acff770d6b2fddc7c6cdf77426305c453eee97767ebabbddc7ed4af770b0b33ddc5c2c8f771e933dddc364cb7771ecb35ddc20ac45454bbbb0dd9ceee17fa59baa9ddc5b0cc7776ebb21ddc368cfb770afb2eddc37ecdb77172b26ddc26aceb771fdb2addc38eccb771f6b22dddf444f3770df51de6566ee159a69bb8561926ee2cfa71bb84be946ee466a0922b0ddcf28c8377682110565faee79465ebb9891882b2dd770cf1275dc2e8ced771f0d2b5dc22f4cd77087b235dc31ecf577167b2d5ddb9acd577172b255dc22ace57716ab295dc3534c5770d6b215dc33acf977175b2e5dc376cd97717fb265dc2cece9770b892a5dcac9cc9771789225dd6274f1771f632c5dc31f4d1773b29245dc2244e1770e39305d542ee15a62954b05dc23c481770ac33f9dd4614be770e09379dc39449e770cd13b9dc234cae776125339dc7a4c8e770bfd3d9dc7f2c12455b3b86009acee19e24b3b8b619ccee1822533b858898cee3e22433b87039f4ee82765d3baa9d9b4ee11564d3b86ed9d4ee2df6661aaa9dc5b34ca7708db229dc5f6cf2777ef92c9dc5bb413a9693bbf1d924ee1822713b8703944ee8276613b86ce98f6a827742c9226a5f8ee2dc25e3ba6ed9b8eef4764e3b98409d8ee3e76563bae1a998ee2e56463b84ed8bc82f4770cbd2d1dc29ecd4773f553735528eeb076723b865e948ee10f6623b853d908ee2e567c3b8555970ee17b66c3b841d930ee5182743b86fa9b9aaa87709d1321dc374416e1443b84d39e0ee3e0e66acac1ddf76cd0770855241dd576ce0776bdb281dd1f6cc0772921201dc5b0cffb70afb2fedc368cdfb716cd27edc3974efb70aed2bedce514cfb71fc52dcd51f6e2f767bdb855596f6e14f608bcb5edca48497b71f3b39edcc204a7b716e126ed58f6e180243db86208d882fbb779db2eedca304dbb7292105ed5376e1a0e75db85539976aabb71f0d35cd5976e123245dba76d9b7aaf3b708bd2cedc21ecd3b7739b24edc5cace3b7088d28edc33c4c3b70d6b20edc7d6cfdb70bdb2f6dc2e24ddb720c322f653b6e123276db8f9c95b6e8c3666db871c91b6ed5b67adb869796b6e2fde7c1ab56dc33c495b716c3396dd236ca5b70a0d316dc383485b7090d3e6dc271cb9b71fe7366dc7f5c99b758db3a6dc2694a9b77541326dc7d3489b730813c6dcc00c1c7558dbae8e9a36eb4363080a46dc3004e1b716cd286dd146cc1b75c9b206dc2ca4feb717292fadc7ca4deb708a927adc7a9ceeb70b572badc2604ceb71f8123adc7cb4f6b770252dadc3074d6b7695b25adc5e34e6b70b8d29addcdb4c6b70a5721adc3014fab7755b2eadc5cacdab7096b26adc31c4aab5755b8fa8913aaaab7099b32adc2dec8ab708830bfc5e56e2eb6595b86ed9e1aad2b70cf124add1e6ce2b7090928adc7f24c2b7545b20adc7c34fcb738b92f2dc5b0cdcb71f5b272dc2f6cecb71f3b2b2dc2becccb70da3232dc30f4f4b71fc52d2dc22f4d4b73945252dc31ece4b70a7b292dcce84c4b708ab212dc2aacf8b709552e2dc7c6cd8b717ab262dc286ce8b70cd925cd5516e2d86645b8fa89116ee736785b8fa69616e1c76685b849d9216e2e56705b84559416e15f6605b84359016e3e367f9b8bad97e6e1bb66f9b845e93e6e187a779b86d195e6eb666679b8bc88eca28f3738653dcdd566cb7376d9b35cddce6c11794b9ba8f5925aae737087b29cdc59ecc737172b21cdc5aacfb370d6b2ecdc2ceced356d9b86789366e111a759b9c9082e22ab370cf132cdc5b0c8b370c3d3ccdd266cb3371f0d34cdc22345f69499bb0cd9c66ead36519b8fa888282c3370bab20cdc5eacfd37172b2f4dc2aacdd370d6b274dc34eced377d110fa655a6e2d86669b84d291a6e114a7a9b870296a6e3e9a6a9b871d92a6e1276729b8b9594a6e1156629b857d90a6e12f67c9b8bfd8c4a2b937649b364dc259c99372cb93a4dda074a9370c0525b65926ee04a449b98409e26e3e76589b865d9a26e2e56489b85559c26e3f56509b85ad9826e13b6409b871d9fc6e3cf65f1b85fd9bc6e2ed64f1b8f7d9dc6e6242571b860099c6e2d86471b8fa89ec6e187a5b1b86d19ac6e3e1a4b1bbc359cc6e15aa531b8fa698c6e7c42431b85529f46efa225d1b8fb19b46e3d024d1b84f29d46e19aa551b8bc89946e4d926ca2a28dc3004f2370cf12c8dc5b0cd2370c41248dc2624e2370889288ddc094c2377229208dcc204fc371f3b2f0dc32ecdc37172b270dc2aacec3709db2b0dc7beccc3738c127f55186e155e7a1b85ef9f06ab4371f3b350dc5cac94370b5b390dc276cf0d5521bb40e9886e157a421b84d28e282f83770252e0dc3074d8370801260dc23c4e837426b2a0dd06acc8371771220dc7dc4f03717312c0dc34c4d0370c81240dc3284e0371eb1280dc3824c03717d3200dd4614ffd71e932ff5c7cd4dfd709f3044a53fae180277eb867895fae1a2267eb8f88823528fd70a7d04915efae3cee5beb8f9c9afae62aa4beba2a89cfae89aa53eb868a98fae1c7243eb927e9f7ae3e765faaaef5c5ce4d8996debae1a937aedcd675eb871c957aee3d665eba5ac917ae3e7279eb86cb967ae167a69eb8f3b927ae6eaa16ccb8f5c3074edd551eb8400987ae3ea241eb8bf09fbae15ea5eeb8f4c9bbae1c0a4eeb86029adaaedd70c012b75c5b34cdd71f512375d15acf5d70b292d75c5ca4d5d709812575c7e04e5d71f2d2975c365cc5d72d412175c7ce4f9d70a5d2e75c275cd9d7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1b2133c5eacf8cf0adb2e33c2cecd8cf08592633c368ce8cf69272a33c7f14c8cf39452233d419cf0cf66ad2c33c7ab4d0cf7a252433c5f04e0cf31d105f05419e736216ccb033c2b3480cf0ac33fd3c3574bf4f0b5d37d3c5d749f4f0c233bd3c288caf4f7aa733d3c22f48f4f087b3dd3c31ecb74f167b35d3c5cac974f08ab39d3c5aaca74f0b2b31d3c35ac874f0aeb3ed3c246cbb4f0bdb36d3c7c6c9b4f0b3b3ad3df444ab4f085932d3da49c8b4f0ca93cd3c2264b34f1eb334d3c214c934f0dd317515c69e19e251a78b619869ee73641a78bc69fa9e171a5ea785c49ba9e1b464ea7a1319da9e168a56a785c899a9e3ec646a795e895272f54f090f2d53d329cd54f72a72553c5e4ca14d72a7a453823c2a54f08f13153c5b4c854f09d33e53c7a4cb94f17933653c5f4ce14d4ca7a8539d29e138a54a787288f31ac94f0c3d2253c20f4f14f16cd2c53c5b0cd14f5a2713aa5229e106670a792099fc9aa14f08013053c2e4c814f16b33ea25fc9e11e25f2784199bc9e10e63ccca793c376412497727840095c9e11e26727856691c9e14527b27871496c9e12526b27848392c9e194e7327872b94c9e1bae632785cb90c9e2e327d2786599749e15666d278f499349e1b2675278be99549e3f66652787049149e2d227927842282562b24f6f350bdf5a49e1802492786789c49e84c65127866c9849e11b2412786c89f89e17125e2786929b89e16824e278bc69d89e12a256278fa69989e2f92462784aa9e89e18c21ed4ad13c7c34d44f72273e705289e3dc245e0b913d609ca44f7d113113d209c844f2c413e13c7a54b84f1f3b3613c5cac984f09db3a13c38eca84f0b553213c2b543e9944278bfb9e09e735a095eac13c5b34d04f3e130bb55209e2d9a7027be889409e804e6027985e87d32804f16cd3fe3c2b54bf8f5a1b0f565bf1e76aa16cca7e3d04ecef8f0c5d2be3d1f1ccf8f5c051c1151f1e2d867bc78f9d96f1e19766bc7ae1a92f1e2e5673c7855594f1e1c8663c7871d90f1e17f67dc78bb59771e3df66dc7be889371e1b4675c78f869571e564e1f62b2e3c30048b8f16c33ce3c3104b38f0c1134e3c381c938f413b38e3df86c704551c786009871e19e241c7b37d9fb1ede0e5ec7b3c39bb1e1a724ec78f709db1e858e56c7862099b1e182246c785889eb1e3e225ac787039ab1e114e4ac7a09d9cb1e704652c7845d98b1e1156553aa163d0d1cf98f64c72e63dd31cd98f6e6b045e5331eba663b72ba63c8354117954c78bc6965eac98f0c012263c5b34f18f2e112c63ce08cd18f17292463c22a4e18f0d072863c2a9cc18f08bd2063c21ecfe8f0c7b2fa3db9acde8f172b27a3c22acee8f08432ba3c350cce8f634723a3c266cf68f1f1b2da3d45acd68f2ea325a3c3494e68f5d3329a3c37e414ad634793518ba8a868f0acd3ea3c32f4ba8f087b36a3c5cac9a8f1f3b3aa3c7aecaa8f428732a3d491c8a8f413b3ca3c341cb28f225534a3c234c928f0ad338a3c7a4ca28f179330a3c262c828f09d33f23c5accbc8f0bf33723df6f49c8f3ac93b23c7da4ac8f09873323ca9b48c8f16cd3d23c2394b48f1ead3523c2254948f17033923c37941039524784009891e11e2424785669f11e13a25c4786e89b11e2fa24c47abfd9d11e2da654478f699911e1ba644478f499e11e1b26584784299a11e1616484784c59c11e121650478f599811efb7a4047a7c39fe1e125a5f87bcca9be1e11ca16b4a7c3c2b34ef0f0be52bc3c5db410e96787bdc391e1e2dc25386bdc3c3044b70f0e0735c3c229c970f088739c3c317482755387aa4398e1e197a4387a21d9f61e10f65d87863d9b61e14f64d878b3d9d61edcd655878b959961e1156458785559e61e2d56598785959a61e1ad64987848d9c61e10b651878f6d9861e3e7641878f5d9fa1e10d65e8786759ba1e13d64e878f8d9da1e2eb6568786ed99a1e2ff646878bd59ea1e14365a87841d9aa1e19f64a8784ad9ca1efa2252879c8a98a1eb90e42878f939f21e2d2e413aae43c3414d90f16cd2643d421ce90f166d0f565521eb10e64878b7b9121e1b2e788797088e08ab10f16cd3443c3174910f0d9d3843c7adc9c2550878b669821e2d8640878f569fc1ecd8a5f0786919381ade0f0c1d2783c32f4ee0f087b2b83c31ecce0f0a7b2383c59ecf60f172b2d83c22acd60f0aab2583c5aace60f0d6b2983c246cc60f1f1b2183c5eacfa0f0a1b2e83c33ecda0f095b2683dc01cea0f39152a83d241cca0f413b2283c269cf20f16972c83c3414d20f16e123fd5241e1002710784789441e1822610787089041e12227e07be889781e2dc26e07871c9581a9c0f1f0d3b03dd8e4abb5560785669981e17fe4607912a9e81e11a65a0785699a81e3d264a078bc99c81e18e6520784e99881e1c96420791be9f01e75925c078b439b01e130e4c07842c9d01edcca5407ac039901e193a440785b69e01e3cda1fd8ac03c2b34d00f17ad2403c26b4a8797007869c9401e47c660078f709001e13167ffb8f4997fee11a66ffb8b6993feeaff677fb912a904eaaff7080133fdd50ec11e147fb84009efee11e25bfb85669afee17fe4bfb84e89cfee1ba253fb8be898fee2d2e43fb84b89f7ee2da65dfb8f699b7ee1ba64dfb8f499d7ee1b2655fb8429997ee161645fb84859e7ee129659fbbf7d9a7ee13fa49fb84b69c7ee2e8651fb864e987ee18fa41fb85d685ad2fdf70acd2f7dc2ffcddf70875277dc8254edf70be52b7dc36b4193966fb854191bee94767afb8f4696bee2f1a6afb85c692beed27672fbad9d94bee99f662fb860e90bee3e3a7cfba21d973ee134e6cfb8f838db5299f716e13c7d5d3ee158654fb85c1993ee2f0644fb85fe91faaf1f7727b2c7dd4eecd1f71f07247dc34e4e1f740fb287dd1decc1f7597b0643503ee3ffa7f7b912a97dee11a66f7b856993dee3d26777b8bc995dee3f96677b86e588a8a8ef708013dbdc23c4b6f70ac335bdd86ec96f720ad39bddfaeca6f70bfd31bdc5e4c86f72f233ebdc21ccbaf7) (ReplayFast.packedGroup 6 0xcfd0fb155ede100267b7847891ede17fe7bb78bff96ede3ffe6bb7868a92ede5d4673b78b6994ede13a663b78f4990ede2f267db78b49976de2fa66db78569936de141675b78bea956de2da265b7bbd982b428b6f08013cdbc23c4b36f74b734dbdacdc936f088138dbc2744a36f0dd130dbc5f44836f17f13f5bc7fc4bd6f1f17375bc24049d6f09f13b5bdd95cad6f16f5335bc5a5c8d6f0ac33d5bc5ffcb56f0d15355bc7dc4956f16d3395bd06aca56f1e93315bc7bcc856f0b0b3e5bc5a2cb96f3681365bc2b34996f0d6d040a5d2de100254b78478992de2e0244b784049e2de181258b784939a2de3e0e48b7b4ab9c2de14ba50b79080982de5da240b798aa9fcde44aa5f3785699bcde2f264f3784e99dcde759257378fb899cde130e47378f989ecde180a5b37952a85a1ad66f7b17259bd8cdce66f0977299bc5edc9a6d6337bf1b970da866f413b3e9bd70dcba6f5487369bc21dcf26d4d37a31b9d4ded26e5537a09d994deb86e4537aa439e4de19ee5937b37d829dad26f0d15249bdf8dce26f0cf7289bc5bdcc26f5b57209bd0724136d7e378b66978de14ba6e37865e938de8aa2763798aa958de10f66637b3da8cf828c6f08013d1bc2b34b46f0a65351bc2594946f0877391bc2a7ca46f5c37311bc2974846f7ecd3e1bc3814d7095c379f08904ead86f0801261bc2b34e86f09192a1bd8d5cc86f0a65221bc3994f06f0c472c1bc359cd06f0a2f241bc27bce06f0c1f281bc5c7cc06f0e01201bc3404ffaf0bcd2febdec5cdfaf0a9f27ebddb5cefaf413b2bebc7dbccfaf0c1d23ebc2254f7af09f32debc37ccd7af0bf325ebc5fcce7af1ff329ebc7a4cc7af0d9321ebc5e4cfbaf08532eebc294cdbaf17d326ebc31ccebaf1fcb2aebc22cccbaf0ad322ebc33ccf3af0bcb2cebc26ccd3af3ed524ebccd14e3af089928ebc2e0cc3af178320ebd7b5cfdaf0b7d053457b5e57aa6ed784e293b5e1bb223f8bb6bc3454adaf7625336bd6d5c8daf0df73d6bc23c4b5af0bff356bc5ffc95af1fff396bc9ab4a5af66c9316bc5e4c85af08cf3e6bc274cb9af16b3366bc201499af17713a6bc7dc4a9af5d1d326bc36c489af0d313c6bc3074b1af0e09346bcb00491af0899386bc7c64a1af0c33306bc7a4c81af0a533fabc234cbeaf08f337abc202c9eaf258d3babc28acaeaf17d533abc39648eaf3ed53dabd3c9c15a15b57a70b9ad5e3e1a4b5784a69cd5e169a5357b4b39b66ac6af08f121abd255cfaaf56572eabc2024daaf0c0926abc5f1ceaaf09272aabda55ccaaf16f522abc7c9cf2af294f2cabc387481f56957a8e38351a92af080138abc23c4a2af09d130abc374482af17f13f2bc7fc4bcaf0a17372bc7c5c9caf46bd3b2bd471c11cd565785669995e15864657af8b9e95e183a5a57865e9a95e8aa24a57843d9c95e18f652578b3d9895e2e56425784559f15e2d565c5785959b15e1ad64c5785759d15e1236545785ed9915e3e764457857d9e15e19d6585784f59a15e3e3648578bfd9c15e16765057a0cb9815ef62e405786ae9fe5e16ba5f978bae9be5e18464f9785119de5e5d4657978b6999e5e1ba647978f499ee5e10a65b9786399ae5e3d664b97842c9ce5ebb2e5397848798e5ea54e439787289f65e138a0838aecbc33c4db2f16c326cbdc69ceb2f69272acbc7c34cb2f088d22cbc32a4f32f0da32ccbc2e24d32f0b1924cbc7f14e32f08e928cbd3fe4c32f0b0306e75065e2d9a7e97842c97a5ed52e6e97a94b93a5ee34e769784a695a5e3d5a6697860a91a5ea77a7a978b6a96a5e12aa0ad8b54bd04ec952f08ff394bc7c743f3d5297856698a5e15864297868a9f25eaace5c97b04b9b25e1aba4c9785ae9d25e2eba549785119925e5d46449784879e25ea54e58978b699a25e1ca2489784e29c25e3d2650978639820e2c12f16cd204bd38743d597f1795af8fad2be2f6067378bdec5cd62d4f1785669dc5e158657178f5e99c5e137a471784119d45af62f16f52d8bde21c82756b17b37392c5eaace7317856694c5e15866317be0b90c5e9c2e7d17ac8b9745e8a2e6d178f5e9345e137a751784ff9545e1b06651799b08ba8a8a2f63473c8bcc58c111d591784789a45e2cde49178b789c45e1be251178f7b9845e4d464117a9699f85e2ee25e178fb89b85ece0a0cb2a70bc22f4ec2f49132b0bc21eccc2f0c7b230bdce6cf42f172b2d0bc22acd42f0d4d250bc35ace42f0ceb290bc27acc42f1f1b210bc5fece34d7c17b60b9705ea98e6b9ab60bc2004982f08f13a0bc2b34a82f0ac3320bc2ffc882f63e73c0bc5c14b02f1f05340bc3214902f166f380bc37c4a02f17c3300bc7bdc802f52d33ff3d939cbfcf50a737f3c32cc9fcf1ecd3bf3c7aa4afcf179333f3c7a4c8fcf08733df3c232cb7cf169335f3c256497cf17dd39f3c2a44a7cf3bf729d958f9e100243e785669f79e15865de7b6b39b79e3d7a4de784de9d79e1b9a55e78fe69979e13fe45e78b879e79e1b0659e7a8539a79e3d9649e78bc99c79e3d2651e785699879e106641e784399fb9e2ce65ee786799bb9e16964ee784659db9e2d2656e7bf6994e0acdcf16cd2373c5b0cf5cf1f0d2d73c2534d5cf0b4d2573db66ce5cf55672973d359cc5cf413b2173cc484f9cf172b2e73c2becd9cf0da32673c7f14e9cf39452a73c2bb4680564e784789139e158678e785ff9639e3ffe68e7b6b39239e2e0a70e78f829439e190a60e78b789039e1b867f678f7b97d9ea14e6f67a96993d9e2f267767865995d9e10e667678b3991d9e16967b678f4996d9e2dba6b678b4992d9e131673678bac94d9e1ab26367854890d9e79c67d6796009759e14a20bd8b6b3d471c884d4d67868a9d59ef2ce4566aab3c2b0ccacf0e232c935159eb2ce761cbcb3cb8445881596784ce93872d2cf0c0124b3c5b34e2cf16c328b3c7d44c2cf08bd20b3c21ecfccf0c7b2f33c29ecdccf167b2733c5caceccf08ab2b33c2aaccccf16ab2333c2cacf4cf0d6b2d33c2bacd4cf091b2533c2f6ce4cf1f3b2933c2becc4cf)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71af844a946be1c1261af86da906be18667eaf85c197abe14a66eaf85158fb529d5f08013b57c23c4ad5f16933357c5f4c8d5f5a5306405eabe159a5aaf8b699aabe17a64aaf99319cabe3d2652af852998abe122642af84c59f2be3f965caf8be59b2bee9f6092ca657c7ff4e95f2ea32a57c2f4cc95f32632257c294cf15f09132c57c5f2c170568af84f9922bece3a17f2b857c2004a15f08f13057d3ff4815f30af3f97c5dc4be5f1f713797c36c49e5f17b13b97dc6acae5f0e093397c8f8c8e5f0e313d97ce0f4a5a55b2faa679acbec59e4b2f853b9ccbeba5e532fb60d98cbe5d46432f9b1a9f4be426a16d2ae97c5bdcda5f7e2f1751534be15f6752fa297954be2e56652f847587d228a5f0cf13c97c2becb25f0dfb3497c5cac925f09ab3897c38eca25f1f6b1693584be10d209c0a097d4b3c3e997e2f8478978be159a6e2f8561938be2d86762f8b69958be3da6662f84e9918be1ba67a2f8f49968be1b266a2f8bc9928be10a6722f8b49948be12a6622f8be9908be1a667c2f84c5970be3f966c2f8729930be1c66742f8459950be3f66642f86a5910be15a6782f8bf9960be546a682fb7c7920be9b9e702faa7c940be1c12602f8672900be15227fcf871897f3e12926fcf84e093f3e1a1a77cf858695f3e2f5267cf843491f3e12467bcf86db96f3e125a6bcf847192f3e2cda73cfa2c794f3e183a63cfb7e390f3e1b467dcf867e9773e167a6dcfb70e87d8a9b9f08013ae7c5b34ab9f0ac332e7c7d448b9f08c93ce7c3944b39f0db134e7c3344939f16c938e7c2a44a39f1e8d30e7c2634839f0c813f67cc164bd9f2ac93767cf1649d9f09233b67c3484ad9f38233367c2e8c8d9f0d513d67c8154b59f0bd53567c7ab4959f3e213967c2fb4a59f3023071d58b3e17fe42cf8bff9f33e3ffe5ccf97519b33e2da64ccf84e99d33e615e5052aa67c2004c99f0acd2267c2b0cf19f17ff2c67c2994d19f0e652467c2594e19f0bcd2867c20b4c19f08772067c7dbcfe9f4b8f2fa7c7c74de9f454f27a7c5f4cee9f1fd32ba7c7a4cce9f0d9323a7c5b4cf69f0e0b2da7c322cd69f0ccb25a7c5c2ce69f1e8b29a7c5b2cc69f177121a7c8df4fa9f3b732ea7c36c4da9f654f26a7c7b0cea9f0d8d2aa7c240c1769654f847e9f63a8a9f08f13ca7d253cb29f179334a7c274c4b1d494f84789c53e17fe514f8fff9853e1266414f8b999f93e10e65e4f86799b93e16964e4f86159d93edf1e564fba279993e1c12464f8b489e93e1a625a4f8fb89a93e12924a4f8f699c93e161a524f86c99893e2dba424f84859f13e15965c4f8fac9b13e2d6a4c4f8554823f2e89f0ac32a27c3944c89f09c52227c36c4f09f09252c27c5dc4d09f16c92427c7b4ce09f098d2827c364cc09f09232027c242cff1f17a32fc7c218c11696f8f847893e3e1586778f861295e3e108a678f862291e3e1c127b8f849196e3e1ca26b8f86d89963a971f08f139c7c2254a71f09f331c7c8e3c2fe5438fb7d68e6b2fb1f08f12ec7c5ffcdb1f1fff26c7c5ad4eb1f08b52ac7c21242e19658f84c685b228b1f08013cc7c2b34b31f1ecd34c7c2f94931f089538c7c3394a31f0c8130c7c31a4831f0be91a665fa3ec94e5e8fb4079ba3ef91e4e8fab5e9da3ecd7a568fb86899a3e851e468fb9479ea3ebeee5a8fa5139aa3e12ee4336a547c5b848bc1728fb14794a3ef2ce42c8b147c2b84134d428f85708265af91f548f2e47dd23cd91f58f72647c5b8411ad748f8b7087e7aa91f08013247c23c4891f0d153c47c5bd4b11f0a5d3447c32f4911f31553847c8404a11f087b3047c5cac811f1f3b3f87d17dcbe1f0e053787c30149e1f720f3b87de43cae1f08813387c27448e1f0dd13d87c5f44b61f17f13587c7fc4961f0a173987c7c5ca61f09013187c5a5c861f08673e87c300cba1f0d713687c5b4c9a1f41ab3a87c7a4caa1f1ef33287c2c2c8a1f6cb7043a5e43e1002590f85669a43e821e490f86169c43e2f8e510f86279843edd620dcea087c23c4fc1f42c92f07c2024dc1f0c092707c249cec1f1f272b07c261ccc1f16872307c300cf41f1fb12d07c2df4d41f1f312507d7f241ae1720f84009483e159a620f85149083e1c527c0f86949703e2d6e6c0f8fcb9303e18ae740f85be9503e3e62640f86019103e3f62780f8fdc9603e7c6a16f8b407c2004901f0acd3807de3dca01f0a293007c38a4801f0d293ffbc241cbfef0ca737fbc395c9fef0dd73bfbdd3dcafef21e133fbde7dc8fef16f53dfbc2974b7ef16b735fbc32f497ef315539fbc8404a7ef087b31fbc5cac87ef1f3b3efbd17dcbbef0e0536fbc30149bef1f973afbc315cabef3dcf32fbc3094dd4945f7b42885b32f3ef3e112cfbc32f4d3ef455124fbc8404e3ef087b28fbc31ecc3ef0a7b20fbc59ecfdef172b2f7bc22acddef0aab277bc5aacedef0d6b2b7bc216ccdef1f3b237bc7aecf5ef0afb2d7bc33acd5ef0ddb257bc5fece5ef083b297bc256cc5ef0df5217bc3414f9ef68772e7bd576cd9ef4abd267bc3614cea174f78478953de132e64f7869c8ee3a89ef3b8f04785e3de1c724776ac7bc2004d1ef08f1247bd7ddce1ef5c37287bc5c04c1ef0809207bc3024feef092734ab57dde10026f77847893dde110277778bf895dde3fe267778f8b9d95a8eef08013dbbc3004b6ef0acd35bbc2b0c96ef6c3739bbd16dca6ef0c2d31bbc2d7486ef175d3ebbc308cbaef0a2336bbc5f1c9aef0a173abbc5ddcaaef29e132bbd5edc8aef3e113cbbc32f4b2ef455134bbcc55492ef210138bbc21eca2ef0c7b30bbc59ec82ef172b3f3bc22acbcef16ab373bc35ac9cef085b3b3bc7cecacef1ebb333bc2bec8cef0ceb3d3bc376cb4ef17fb353bc256c94ef7d05393bc3414a4ef2ea3313bc5b4c84ef1e933e3bc5a4cb8ef0c73363bda1dc98ef689d3a3bc2d04a8ef1741323bdfb7488ef0c813c3bc7da4b0ef0a510fec5a1de19e248778b669c1de2d8650778bc6981de171a407785c49fede1b465fb78fa29bede10ca4fb7abde87ab2ef6f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cbf8b739d2fe2fce54bf868b992fe2e2e44bf864b9e2fe152e58bf86d39a2fe3e7248bf852e9c2fe62aa7d88a85fc33c4c17f0bff205fc7ffcfe7f1fa52f9fc2694de7f0ba5279fd4cfcee7f16892b9fc7a24ce7f0a07239fc5b9cf67f0d172d9fc5c5cd67f0a97259fc369ce67f0a5d3ea454cfe2d9a633f85ff90cfe3ffe7d3fbf1f974fe2ebe6d3f866f934fe15be753f8f6f954fe3e8e653f8b6b914fe115e793f8577964fe2cee693f937e924fe6f86713f8bb5944fe4da2613f8555904fe97122e12bf1fc2ffcbc7f5a3f371fc34bc9c7f17ef3b1fc247cac7f0b1f331fc327c8c7f0c773d1fc2974ae115a3f85ff9a8fea07e4a3fb11f9c8fe144e523f8b5f93f7ac47f0cf1211fdb0fcf87f0c112e1fc36249bbd6c3f8678930fe2d86743fa41f950fe141a643f8706910fe3fae783f86bb960fe2e9a683f852e9c5d2907f43df381fc341c8bbd503f85ff980fe108e403f85ab9ff7e14de5fdf8fdb9bf7e14ba71cca7efc5b34efbf0bff2befd0f7ccfbf16ff23efc389cf7bf17372defc2dfcd7bf08f725efdf444e7bf5c3529efd55d4c7bf1f9d0f5650f7e9bbe7ddfa2ef9777e1b2e6ddf852e8f5529bbf0c273aefc5c9cabbf088732efc2974a11145dfbe889e77e1ad659df8bb59a77e2e5649df85559c77e10f651df865d9877eddbe41dfab6f9fb7e15ee5edf852e955d2ddbf16cd276fc5b0cedbf1f5d045e55b7e58824550b36fc2ffc8dbf0c933d6fc2a4c3dfd5adf976d87ab2d5bf0b9d0f5652b7e15b672df85d28ba32a5bf0bff316fc7ffc85bf0d353e6fc28d415bd5cdf85669b37ee9f62880a66fc2004e9bf0acd2a6fdfa3cc9bf0a39226fc2e94f1bf17252c6fc3294d1bf1f39246fc5ce4e1bf701f286fc3454c1bf16f5206fded7cfebf0a292fafc38a4debf090727afc329ceebf0e572bafc375ccebf099723afd0a3c89ed7b5f840096d7e11e26b5fbaaf92d7e1102735f84e894d7e1ba2635f8bf890d7e3fe27d5f850b9757e3e2e6d5f84d39357ec51e46bcbaafc2004aabf08f132afc2b348abf0ac33cafc5b0cb2bf0bff34afc5ffc92bf1fff38afd0a7ca2bf0a6530afc399482bf09653f2fc311cbcbf0a2f372fc27bc9cbf0c1f3b2fc5c7cacbf0e01332fc34048cbf376f3d2fc37dcb4bf0a9f352fc9ab494bf1793392fc274ca4bf0d0b312fc7c2c84bf17713e2fc7dc4b8bf16b1362fc36c498bf0a313a2fc34c4a8bf2c01322fc382488bf1e933c2fc7f4cb0bf0c33342fc234c90bf080b382fc9634a0bf0d93302fc294c80bf17d53fcfc2244bf3f1e8b37cfc28ac9f3f0ad13bcfc2144af3f6d9f33cfc248c8f3f0d8d3dcfc2e8cb73f167d35cfc2ed4973f08b539cfc27f4a73f0d0d31cfd34bc873f0da33ecfc30f4bb3f0b8d20975b67e19e24d9f84719d67e17fa559f85da9967e3d1a459fad4f9e67edd3e599f8fa69a67e1c76499f849d9c67e2e56519f84559867e15d6419f86759fa7e2f925e9f8fa482e22dd3f0cf1274fc5b0ced3f1f0d2b4fc2234cd3f0da3234fc2e24f53f3dc50b7d56a7e2d866a9f8fb592a7e622a729f84d594a7e3e1a629f86fd8368a853f4d1f3e4fd5af4b93f66bd364fdc344993f0ae13a4fc2004a93f08f1324fc2b0c893f09773c4fc33dcb13f09b7344fc5bdc913f1f61384fc3584a13f0c81304fc5a4c813f09933f8fc2e4cbe3f1e93378fc364c9e3f17933b8fc28ccae3f08f3338fc2ccc8e3f08333d8fc30acb63f6f8f358fcfb54963f0925398fc2714a63f0dc5318fc3824863f09233e8fc5a44ba3f0d31368fc2c3412914d1fa48f9d47e12ee551f867b9947e2f6e451f8bbb9e47e3e0e591f8b7b9a47ed5925deaa48fc23c4e23f5567288fd987cc23f0809208fc5f1cfc3f09272f0fc7c9cdc3f294f270fc3874ec3f0ae92b0fd56ac3e31661fb10f9187e175e7a1f8b379687e16de6a1fbdd29287e3ee2721fac8b9487e2e627f16b10fd107c843f4c1f3e0fc5c3cb83f088f360fdee945d454c1f85669d07ec59e541f86e69907e3f9a5f6ea20fc2b34f03f0ac32c0fc3574d03f0b5d240fc5d74c92d701f85669407e1586601fa5479007eb7de7fef861697fbe145a6fef86ae93fbe16ba77ef8bae95fbe184667ef851191fbe2f8e7bef850b9925ab7df080135f7c2b3497df4def39f7c28a4a7df0e2931f7c241c87df0ca73ef7c395cbbdf0dd736f7d13dc132d4def84789d7be158655efb277997be2e0a45ef8f829e7be190a59ef85c39a7be14ce49ef85179c7be2cde51ef86e1987be2f6e41ef85979fbbe3dee5eefa97c9bbbe2ee24eefa3779dbbe47c656ef958699bbe2d522b5ea377c2004f5df50a72d77d4b4cd5df17932577c32cce5df08732977c59ccc5df0b4b2177c7a4cf9df24412e77c5a4cd9df0a912677c3204e9df0a512a77c228417b164ef8566913be158678efaeb7963be1c5a68ef8fe1923be124e70ef8f8b943be1b9a60ef8fe6903be19ee7f6f8b8797dbe5d466f6f840093dbe2da6776f8f6995dbe13a6676f8f4991dbe1b267b6f8bc996dbe2d266b6f8be992dbe18e6736f8ba594dbe3f66636f86a590dbe15a67d6f867995b9abadf080136b7c23c49adf696f3ab7c2204aadf09d132b7c269c8adf08e73cb7c2e9cb2df30af0fb85a5be11e2496fb9379c5be158e516f84f7985be3de2416f85f89f9be12ee5e6f86079b9be1b3e4e6fa97c9d9be2ee2566f8fb8999be2f62466f8b989e9be56be5a6f96009a9be47c64a6f9be68b9b2e4df406f2937d2ebcc4df0c3d2137c20f4f8df16cd2e37c5b0cd8df1ead2637c7cece8df0cbb2a37c5cacc8df0aab2237c2d6cf0df09db2c37c38ecd0df1efb2437c368ce0df1f0d2837d909cf0d5606f865885de280df08013fd7c5c04bf5f1f0737d7c351c9f5f0c873bd7c8954af5f08d333d7c2b4c8f5f1e933dd7c5e4cb75f098b35d7c5accb7f94bafad979cebe2fee53af84db98ebe1bee72f8a1d7cd8d4fb5f098b2ed7c2e2cdb5f1e9326d7c5e4ceb5f16d32ad7c20cccb5f177122d7dc6ac3ee179af8400966be11e269af8b60926be1c62) (ReplayFast.packedGroup 6 0xc2417720c20bd5c8328ab6720c30051c83ec417b20c206d6c830c1b6b20c5cad2c8308ab7320c266d4c83169b6320fc9050c8317e97d20c2d05748309696d20c25e534830b797520c349554830a316520c2fe5148316b106b87c9062ff2b24186fcb49062d6292418692b89061ae2a2418518835e384830acd4120c300df8831fb15e20d6c95b88316f94e20c2db41259ec4185ccab10654aacc418fb4a31076f02082efa20c2005688316cd6a20c32b528831fc77220c7cfd48831f7f6220dbb7d08830cff7c20c21ed70830a7b6c20c7d8530830d617420c5cad50830aab6420c3205108360717820c2cad60830a1b6820c5a4d208309937020c7e4d40830a4f6020c7a4d00830d937fc0c214d7f030e056fc0c7b2d3f031f7377c0c25cd5f030b9967c0ca9551f031f697bc0c2f3d6f030c034c8075e0615ee97818fbbb9e0618eea7818443bce038f03080143c0c3075f7030a5d5dc0c25ddb7030cf74dc0c7c1dd70316f755c0c7d8597030d6145c0d09ac1901f381c1c0ace061aeed3818fdba4e063e0ee381bea4a8e061472c3818b9c9d27b07031f397ec0fb6057b030d076ec0c2d5d3b031fd73ea47b60619e2ad818b66b36062d868d81ff40bd607f502b5818bfab56062d8e958186dfb96062e12a5818b91b16063f7e8581b038be6063f1eb9818702b6606ea8299818552ba606fa7aa9818f56b2606fcda89818f9dbc6061576b1818b5db46062e5691818b55b86061356a181840db0606193681818f559be2bfd030cf15f40c5b0dbd030a854f40c5a15dd031e855740c5e1d9d031eaf4740c25bded030b095b40c3225ad031f234b40c5dbdcd0360715340c5a3d8d030e054340de2f4fcd9fa8198aaaea064202da81b178a6a061c0aea8186029043b550308016540c2ffd15030aff7940c5bfd65030a276940c389d250317377140c29bd45030b1f6140c2afd050316bf7e40c2dfd790308f76e40c7bfd39031f617640c358559030c816640c5a4d190309937a40c2e4d69031f936a40c314d2903426b7240c7a4d49030d936240c5e4d090308537c40c294d71030c1d6c40c28cd310308f37440c7b2d51030e2b6440c2ccd11031f737840c20cd61030c2b6840c25cd21031f8b7040cfb554103e2016040fdc05010360717f80c393d7e030e056f80e1c053e031fc97780c35355e0338656780c91651e03305959007dc0611e2b7018561b5c0617fe9701851cb9c061672a7018587b1c06df1e4b1ec380e8c05f6030acd5d80c5b35b6030b2b4d80c32add6031eab5580c5cad96030aab4580c26ade6030a5b5980c38eda603176b4980c7bedc60316bb408068c06159ac30185ffa0c07d202fd018f9daf4061976dd018b95a74061556ed01840dab40614b6cd01871da34062ed6f5018f7dad4065f82d501df00a54063ed2e5018496a94063ffac50184c1a140616faf9018727ae40654aad9018be7a64063f623da4f480c2b35520316cd6480ec8051203081b7880c286d6203172b6880c2aad22030d6b7080c2bed42030e5b6080c34ed0203be017f00dd21c1259be018678b7806159a9e018561bb8062d86ae0185ffb380612fa8e01ad92bd806135ab601a038b58061806960185feb98061c9ea6018be7b18061246860185d1be8061b46ba018be2b680610ca9a0186c2ba806128aaa0184b1b280617128a018686bc8063f1a1f4cd900c2b35a40316cd4900c2ffdc801e2018566a88062d9ac2018b61a080617fefc0186d2af0062f4adc018f89a70061626ec0186d1ab00615f6cc018f7da30062e56f4018555ad0061036d4018655a50061976e40197e0a90063d5ac4018b36a10063fd2f8018496ae006ca9617ceec00c5b35300316c37400c2ffd50031fff6400d42fd10035dff7800c3695600317a56800c2a4d20031f137000c2c4d400316ff6000c389d000317173fffc5cdcbfff0a6f37ffc2c7c9fff16bf3bffc2dfcafff0adf33ffc23dc8fff0da33dffc2becb7ff1efb35ffc5cac97ff0aab39ffc206ca7ff0cdb31ffc32ac87ff0cbb3effd8f7c56355dff8b669b7fe17fe4dff8fff9d7fed57e55ffb37f997fe2dfe45ff87139e7fe2e6e59ff85379a7fe163e49ff8b5f9c7fe16fe51ff856f987fe11ee41ffae1a9fbfe6d1a5eff85559bbfe19564eff856d9dbfec7be56ffad6f85b32cdff1fff237fd43fcf5ff42ff2d7fc337cd5ff1edf257fc22bce5ff1677297fc7ce4c5ff0a5d13be50bfefefe7cff8423973fe16ae6cff8697933fe10de74ff86b7953fe3f6e64ff8f9c913fe14ba78ff9c6a963fe2e5668ff8595923fe3e7670ff970d9eafaa1ff0d77307fc7ce481ff0a5d3aa05fdfe2d9a5f7facdf9bdfef6fe4f7f848f9ddfe193e577f8b9699dfeae12477fae1a8b502f6ff0cf12dbfc5b34d6ff16c325bfd49fce6ff53bf29bfc5ab4c6ff16bd21bfc349cfaff09bf2ebfc2cb4daff08a326bfc2bdceaff1f392abfc2974caff315522bfce354f2ff172b2cbfc2cacd2ff0d6b24bfd19fce2ff2b1b28bfdc5d4c2ff306b20bfc2b6cfcff08cd2f3fc3334dcff0aab273fc2234ecff0e5b2b3fc2e24ccff0bc90432519fe1a0a7a7f8702969fe1bfe6a7f86a7929fe16fa727f867a901c2a4ff16cd313fc5b0c84ff0cad3e3fc3374b8ff1f77363fc7ce498ff0a5d3a3fdbb7ca8ff3155323fce35488ff0c7b3c3fc29ecb0ff167b343fd473490ff172b383fc22aca0ff0aab303fc5aac80ff08a53fdfc3814bf7f0b2b37dfc27ac9f7f1f1b3bdfc2b6caf7f0b3b33dfc96ac8f7f17953ddfc3334b77f0d9935dfc7b94977f0d5539dfc2b642ed153bf8b6698efee37e43bfae1a9f6fe6d1a5dbf8f529b6fe15564dbf86559d6fe15b655bfbd5f996fe1a0e45bf8f969e6fe5a827d48acdfc3044d37f088724dfc7ce49bbd71bf8600946fe2d9a61bfae1a906fe6d1a7ebf855597afe19566ebf850d93afe15b676bfbd5f95afe165266bf8f9691afe5a823314bd5fc5b34b57f2c412d6f5aafe18024abf86789cafe17fe52bf8fff98afe1c8242bf84a09f2fe2d125cbf8f449b2fe140e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c618bffbd1863faab461841a829fba8c316c34a30c2ffdc8c3e5a15230e5e8588c317a54230f7e85f0c30a935c30c2c4db0c31f134c30c368dd0c31efb5430c2aad90c30cbb4430e8e85e0c30bff5830c3075a0c3ad214830efe85c0c3eba15030c23dd80c32ea34030deabdff431ffd147b6fe8617fe9ba0efd0c2ffd3f4317ff77d0c29fd5f435aab67d0c24f51f4373e37bd0c30756f4349136bd0e2c842f3d97a185ffb9e862ffea7a1eb50b1e86b86a87a1dad0aae83f743c2a15dd0c2aadb743176b3e8466e8766420c5ef5d0d8f7c2d99aba185ffb2e86eb568ba1e9d0bce86fa22b3a1f1d085daba7430bff49d0cda35c7430aab51d0ff68587430c5f41d0d0ebd1b41fda185ffaf6878542dda1b572823db3b430a9176d0c5a455b430c8166d0c31441c118da185ffbd68716420c5edad0dab94dbd5d5a18b66a56866eaa08bcf2d0c2ffd4b4317ff62d0c2dfd0b430c7f7cd0c2a4d7343f1a16cd0dbb7d33430a3974d0c7ce55343173964d0c7ddd1343438f06877c68619e2b1a1843db46862cf691a1cf50b86862e56a1a18b55b06862f1a81a186b5bfa861676bea185c4b7a86fa222a74cf50c21eddd43167b5750c5cad9d4316ab4750c35aded430b3b5b50df4441199d6a1bbd5829fb2d436c1b042f79a8618bea6a1de50b1a866c6a86a184c5bea861716baa18fc5b6a863d269aa18bc9baa8614a6aaa18b69b2a8610668aa18629bca863ee2b2a18bb8b4a86100292a18478b8a861a62a2a18b989feb385430cab4150c2b6df9432ed12b7f6f28617fedca1b60d8317b394308f17650c2ffd594317ff6650c7ffd1943098b7a50c2e2d69431e936a50c5e4d294308d37250c5b4d4943080b6250c20cd094317d57c50c2b45714316d16c50c7dc5314317717450c7e24d4a5a8a185ffb22862ffe88a18fffbc28612c2b0a1cbe0b428618fe90a1853fb82863cfea0a185e3b0286182e80a1861bbfc861b5ebf21840fb7c86167e9f21bd5587d7bde4309db5790cbb54ecd5cf218566a3c862d26f72185c9adc8618a6d7218f49a5c862f26e7218529a9c861966c7218f65a1c861856fb218fc5aec863e32db219f6aa6c861706eb218bc1aac862edacb21bcca824b31643ad217990dabcd664308016990d32bd26437aaf7190e6485464317716190c7dc506431e937e90c36c57a4317b16e90c27cd3a431ecb7690de6bc1901ad218b49b348617268d218629bd4863d26b5218bc9b548614a695218f65b94861856a5218fc5b14867daabec0c290c5dc5f2431f715c90c2285b2430ac10640664862ee2e9218fb8aa4861b62c9218bd893abb124316d17890d9ecc15a1b1218bc1b4486170691218ffe966ebc2431f7539a2684876442c121a5aca0486b86afe219c1185bdb7c433f3f0fbd7788619e29e218fbdbb88619f6ae218b95b388615568e2186b5bd8861a76b6218466b5886199a96218bc68bdd3cc4317395310d6ccd7441c6218b9c9ea9b0c4342c77d10c30f49f8dba21a250822f3b443171b4d10c7c6dd443172b5510c22ad94430d6b4510c2bede443093b11806c8861b4ed221857ba488618eee2218fdba8886110ec22184bb9b7ab04431f752ab37f0862d86bc219de6b70861c769c21849dbb0862e56ac218455b308617b68c21857dbd0861bb6b421fae0b508689422520ca10c29d5c8434cdf0fef6908617fec4218fffa108612c2f821cbe0ae08612bad8218413a6086122ee821849baa0863f5ec821870fa2086117ef02186bfac0862efed021846fa40861526e021849aa8086e91ec0218570a00862eeeffc18f9caff0614badfc198aaa7f064202efc1a2a8abf06408ecfc1b178a3f0614eaf7c18b7aadf061c0ad7c186029e43b2f830ae173e0e7b054f83dec163e0e8f050f8327e17de0f8f057783240b6de0f4f0537834a8f75e0fcf0557830a9365e0e57051783d1c159e07cf0617fe2c28d9e0c7ce52781d3c18fff8f9f3278309353ea478f062dc20d46d1e0c307587834a8f41e0c2ffdfb832c295ee0c7ffdbb830a934ee0c3675db830c5d56e0e37059b8309351f3e6370696c2b5c0fae0c7c3416a9b5c1cae0b57064816e5c0cae0c5b8410bde5c1e2e0a97062dc20b46e2e0c7ffd0b833e7d7ce0d3945738316cd6ce0c7ab5338327e174e0f470553835c3564e0c29d5138316e178e0c351d2381b1c1a66f8231ba38316e10b97647061002e1c18b70a870614bec1c186cfa07075702095eff60d337c127dbec1ae6f82e0bbd8316e1067367b0619e2eec185ffabb063ffecec1868aa3b06a5bef6c1ec00adb0614ead6c18b7aa5b071582e6c18b44a9b063d12c6c18503a1b062dcefac1868baeb062e2edac1854ba6b06dc92eac18549aab078f02cac18f9c9f523158308017960c2ffd65831fff6960f1d0525830b5f7160c337d45830adf6160c5b7d05831edf7e60c5d1d79831f476e60c5b5d39830aef7660c59dd598309df6660c2a4d1983c7817a60c7ce569831f616a60c358529830c817260d81c5498316936260c264d09830b937c60c7e4d71830c536c60d09ad31830d8f7460c7a4d51830d936460c5e4d118308537860c294d61830e056860c7b2d21831f737060c30ad418309736060c7e2d01833ed57fa0c22e57e83c2416fa0c2b3d3e83af4177a0cc55454a9af418b66b3d0616568f418f55bdd062e56b74184d5b5d06103697418b5db9d061732a7418ff487ab38e83aa8143a0c2a4df683c7815da0f5e05b6831f394da0f4d05d683a34155a0c291d96830d2f45a0c5fbde683091f59a0c327cfa91d3418678a4d061312e34186c4966fb4683080161a0c5b35068316c37ea0fd1057a83f3816ea0c5ab53a8316bd76a0c5ef55a831fbd66a0c21f51a830d277aa0c26fd6a830dff6aa0c7d852a830d6172a0d19fd4a830c8162a0d81c50a8316937ca0c264d72830b936ca0c7e4d32830c5374a0d09ad52830d4f64a0c7a4d12830d9378a0c5e4d6283085368a0c294d228316d370a0c7b2d42831f7360a0c30ad028309737f20c7e2d7c833ed56f20c22e53c83) (ReplayFast.packedGroup 6 0xb7918f49b5e4614a697918bb9b9e461316a7918fe5b1e462f9687919f6abee47d722bb91853ab6e4615ea9b91d2488239bd723f39155c8c30159723086745c8f090515c1f391c9c8ace4611ced391852e9fb3327233635709078e4699be1ee6d1c8c382587230e510b6460e4619e2fd918b61af646141add91870685d333b230cf576c8c2ffd5b2317ff66c8c7ffd1b23b2917ac8c30456b230a076ac8c341d2b23178772c8c291d4b23174762c8c5b1d0b230dc77cc8c7f1d73230a276cc8c349d3323a42174c8c2a4d5323093564c8e9a4513230d4778c8f064563231f0768c8c7ce52323b1c170c8d70d543233081268470646159a8191869cbfa463e3abe91912ab7a4611a69e918569bba46bef6ae918f49b3a462f268e9184c5bda463f96b6918b59b5a461b9696919f6ab9a47d6421f18d348fea458d231f074348c29757521fa91869c9e55b75231f396d48c8405352331557548d8bc555230e056548c3015152316877948d40a4130db29185ffb4a462ffe92918fffb8a475142a291de08b0a47e9228291863fbf24614febc918f3fb7246178e9c91860bbb246186eac9186d7b3246167e8c91bbd587d7be9230bff5a48e5245a9230a93061f6524617fee491c848830fb492352df6248d70d50923eba17dd07e2461316b89185c5b62463f1698918f49ba2462f26a8918529b22462da688918419bc24618a6b0918bb8b424741221f70c848c7ffdc123bf1106af682461002c0918478a02461362ff1185d891abb7e2309356f88cc58d3e2316c37788c30755e23a7116788c328d1e2397117b88c2bdd6e230d396b88c7c74da199711e350b9c478ac20e5ed388e08458e2309194388c7ce5f623eb115d88c309db6230d174d88e5984ac39eb11d108aac461a2acb11c508a2c472622f3118423acc4612ced311c3b0912f326234ce97188e0c45462309476188c7d9d0bc18311ec88bf4461c72bd119751b74462da69d118f69bb44613a6ad1185e9b34463d268d1186c9bd4462f26b5118529b54463ce6951184c5b94463f96a51185b9b14462f9685119f6abe447cc22b91193568ef1bb2230c014c88ea845d2230e415488c38e592232ea34488c5b4de2231ed35888c274da2230bd34888c7a4dc2230d935088c5e4d82230a534088c79cdfc23098b5f08c7f2dbc230b734f08c5f2ddc233ed55708f98459c231fa74708c9ab5ec2317a75b08cc7d5ac230e454b08c59a4f145e6118566a9846a052c61185bea18463e62fa11865cae8461306da118fdca68463ffaea118bd6824b35423561d6508edb84f7d58a118678bc8462d86b2118506b48461c1a921184e3b88463fce521ad108c2abd84230bdf226a608463ceefc11c3508fad378230c016e08c33c538230bff7608c5ffd58231fff6608fff8518230c417a08c2905682309896a08c362528231f477208c2f1d48230c276208c389d082317277c08c22257023cc616c08c2a4d3023f0117408c221d50230d396408d29ad10231f1d63b07c0463e72b011b914b404780229011860eb804614baa011b60d82d1b802316c34008d1664d451ffe185ffaff862ffedfe18fffa7f87efc2efe1e7f0abf861a2a83e0e7f0c7ffd1fc3bae10f4f7df8619e2b7e185ffb5f862ffe97e1e630b9f87fbc2a7e18b44b1f863d1287e1860bbef861a2ebbe18b8bb6f86152e9be18549baf8727c2abe18673b2f86d8368be1860ebcf863e3ab3e1a26ab4f863e720da6c9f0c3455c7c30bff51f0c5ffd87c31fff41f0c38e525c1fde185ffaf7862ffedde1e8f0a77861a5eede18bf7ab786103ecde1848fa3786163ef5e1864fad7861526d5e1f4f0a57874bc2e5e1b572831db4bc31f3962f0c29750bc35d1d7cf0c381573c30c056cf0c263d33c3502906677a78611dea9e1d8f0b27863e7289e1a76dbc786b8364b58d8f0cc1d4d835d1e185ffa47862ffee1e1c370a878616aec1e18feba0786186efee1869bafb862e6edee1855ba7b861526eee1e370abb863e72cee1d370a3b8614baf6e1ae8eadb861c0ad6e18602a5b8610aee6e1a8148295b4dc34ddb066b71b86d5ca0d96c370e0985f5c394e165706eb878d426c1aed70c300535c316cd7570c79a555c322130f5672b861c72b2e0c570c2e0de5c30bfd58906cb8617fed2e1abdbb9a8325c32ea37170c5b4d45c309d36170c7a4d05c317937e70c5a4d79c317d36e70c2b4d39c30a0b7670c5f5559c30ad16670c5b4519c308017a70ddecc11e1b4e18400b53873b4208f0ca70c33c5c9c316c35270c2a4d89c3e7614270c2835f1c30e0d5c70c2435b1c30cbf4c70c2efdd1c30a895470ebd8591c30e394470e8385e1c30a0f5870d0e3da1c30d774870c7ce5c1c30a5d6bb068386d35ac0e19620a03863e76ff618b95afd8613b6df61871da7d8616aaef618f4a85d335ec30b9f67b0db06d1ec30c1d7bb0ce1d56ec31f396bb0d30f52ec309a53aa079d879ac2a76186b7a6d838ec39ca11f5a61d861c0afb618602aed862d1edb61a81487d3b36c30acd75b0cba8d56c36ae565b0c5b4d16c30bd379b0d06ad66c31fb769b0c7a4d26c30a5371b0c307546c31f3961b0c79cd06c317737eb0c5f2d7ac344bd6eb0c38153ac30c0576b0df2955ac3d2610fa7735862d868d61d730bd5861946b561ff30b5587f2c29561869cb958615eea561c0b0b15861a2a8561852ea7983f2c381615cb0c3455b2c36d0d4cb0c2975d2c30af754b0f3c8592c3080144b0dee95e2c3177158b0c7dc5a2c3992148b0c5ec5c2c31e9350b0c320582c31f4112c660586d8360e5eff30c30757cc3ee616f30c34553cc30e3936867b9878d420e5ed730f51859cc34cdf4730e6685ecc3e2615b30d7475acc331634b30c2b35ccc36ae55330cba8d8cc31f774330c5b4df4c30bd35d30c3815b4c30c054d30c7a4dd4c30a535530df29594c30bcf4530c79cde4c317735930c5f2da4c31ffd4930c2db53201e261860ea89872d42c261852e9e23304c30bff7e30c5ffd78c30c7f6e30c29fd38c31e7f7630c36bd58c30b3f3bd57318617fe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3771d8c38dd47630b3761d8c7cdd076308b77ed8c2a4d7b6309356ed8e2ac53b635c3576d8db9ad5b63c9b166d8c25851b63a5b17ad8d34256b6330816ad8cb1052b63099772d8c7b8411ada5b185d2b16c63e7285b19b46be6c6132eb9b18555b66c63dc299b18655ba6c615b6a9b1bd5f8235b9363b6b144d8cc7d5e3630b9758d8c38e5a363aeb148d8c7ce5c363099750d8c2c6583630cb340d8c5acdfd631e935f58c5e4dbd630c734f58e6ac5dd631f1d13566bac68aa2ceb1865ea3ac65fa6f6b1a25087b5b6d630c1d6b58cc2052d6309977358c34e54d630b196358c32cd0d631e937d58c31cd75639ab16d58f56843dad9ab18b9cbaac6ee4eaab18728b2ac6138a0bd8c558ebf443dadf2b18566acac61586d2b185ffa4ac62ffee2b18fffa8ac73e62c2b18616a0ac612bafcb186aeaf2c616badcb18baea72c61446ecb18be3ab2c6104eccb1850ba32c6122ef4b1849bad2c63f5ed4b1870fa52c6117ee4b186bfa92c62efec4b1843fa12c611bef8b1d210ae2c61526d8b1849aa62c61c72e8b1ca10aa2c6b86ac8b1b735a22c78162f0b18fefac2c693d60b3ce858d154521630cbd7058cbf4d416344a10fef702c6183a80b19840bfcc65882bf318bbbb7cc78c4224c2cf98c2b35de630ac35798c2ffd9e6317ff4798c7ffdee63d6315b98c38b5ae6316bd4b98c7af5ce6309bd5398c2ef58e6308234398c249df6630b275d98c7c5db6630c974d98c32ddd663096f5598c227d96630dbf4598c7dfde6630aff5998c59fda66316df4998e9085c6630a935198c24d586630e394198eb4c5fa631f395e98c5ce5ba630cf74e98c5c3dda630cf5260f6b4c78a62cd31853aa34c65d46f53185e9ad4c614a6d5318be5a54c61306e5318512a94c61c4a9e30e298c20050a635c357c98d08d572634b596c98f954532630a5f7498c307552630cf76498c2bd512630d837898c7b2d62630bcb6898c5f2d22631e937098c214d42630a536098c5a4d02631eb37f18c2f4d7c6333456f18e148411319e31853abb8c6c84aae31a78bb38c67b9e8e31860ebd8c6129eb631840295873ac6308f14b18c2b0dcc630bff5318c5ffd8c631fff4318e9745f4630b055d18c5c15b4631f054d18c3215d4630b875518c7e1d94630a674518c799de4630d575918c28bda4630e2f4918c7cbdc46316af5118c26bd846317af4118c31bdf8631e6f5e18c5bc5b8630df14e18c370dd86317c35618c2a4d986309354618e3745e863cfd15a18c38e5a863a4314a18d2d65c863afd10657690c63e72c4318b9ca10c62f6ef8318f7bae0c664dad8318bc9a60c610e6e8318b39aa0c61696c8318465a20c64882f0318548ac0c74062d031a969a40c61966e0318f49b8f4340630bff6018c7ffd00630e1d7fe8c2c757fa317dd6fe8c5b753fa317d977e8c34641ab1afd1853a9337b9fa30c1d47e8e7745efa3d7d15be8d337c195dd7d1ae1aa5f46dcd6e7d1f2a8a9f462f6ec7d1869ca1f4787a2fbd18b9caef463deedbd1a969a6f46a14eebd18659aaf462f26cbd18f49a2f4610e6f3d18b39acf461696d3d19220a4f461522e3d19600a8f4619d25d66e1e8c88042d9983d18600bf7463ea2bdd18408b774615021fe0cee8c29d5dba35c3556e8cb1059ba31f7505976374612c2f5d1eae8ad747678270d0eae8c5b852ba30b2f72e8c2974e1a1a5d18400b1746159a85d185ffbe7462ffeb9d18fffb6747b2a299d18632ba74614caa9d18732b274612ca89d18623bc7461c8eb1d186b3b47462ece91d18fabb8746125ea1d18677b07461bde81d18ff7bfb46143ebed1868fb7b463e3e9ed18700bbb461a02aed185e6b3b4615268ed1849abdb472da2b6d1853ab5b4699be16eecb68d70d5cda36e6b5368f15458da3e5514368c21ddf5a30d395d68fe345b5a30af54d68c7c75d5a308955568c27cd95a30df34568c2fcde5a317f35968c7fcda5a368af4968c7a4dc5a30d935168c5e4d85a308534168c294df9a317d35e68c31cdb9a31fcb4e68c22cdd9a30ad35668c33cd99a30dd34668c2f2de9a309b35a68cfb55a9a31f714a68ccd15c9a308995268c5e0d89a35ed74268c36e414d1f8d18fb7ae3465882d8d1a11aa634663eae8d185d2aa3462e4ac8d18652a23463d4af0d186fbac3466d1ad0d19356a43461556e0d18bc9a83461956c0d18ff5a03463d36ff5185cdafd4615b6df5184e9a7d463e16ef5186e5abd46f57ecf51e6a8a3d4619eaf7518fb8add462ee2d7518518a5d462d62e7518600a9d4611e2c7518561a1d467592fb5186d8aed46ec4adb518467a6d461a62eb518ffcaad465802cb518704a2d4613faf3518f49acd461866d35192c6a4d4614a6e3518448a8d461456c3519f6aa0d461306fd51863eaf5462cfadd518bbca75461246ed518be0ab5467df66d9ee6a8c30051aa316cd7aa8c36856aa30a196aa8c2d052aa31fed1f7a795463e72a5519840933a38aa316e142a8c2b85f2a31f6f5ca8e924410edd9518400a654611e2e95185ffaa5462ffec9518fffa25473b22f1518f68ac54613a2d15186e8a454617a2e1518703a8546154ec1518b33a054616cefe518573af94617cede51840ba79461c2eee51858bab946112ece518549a3946126af651fe28ad947cca2d651b147a59462dc29b90f328c29d54ca3628f6328c5b850ca31f397d28c35c574a308e76d28c5b4d34a30bd37528c297554a31e936528c294d14a331557928c840564a362f16928c5dcd24a3098b7128c7f2d44a317cb6128c301504a33ed565c87f147df22bc51869cb714710a29c51d628bb1468d7af450d628d70d598a36e6b4628f8145e8a308e75a28c7c75a8a30b714a28c2b35c8a316d35228c374d88a30bd34228ca3ddf0a31e935c28c214db0a30a534c28c262dd0a31fcb5428c7acd90a317cb4b486214614eaf051ae1aac146dcd6d051f028a41463eea08e6f028cb10540a331f56028c2e9d00a31e717fc8c5b4d7f2326a36fc8c7a4d3f23098b1f5a7be46134eaf918f9cb3e463ce28f918b69bde4617a6) (ReplayFast.packedGroup 6 0xa9899751b26262da689898f69bc62613a6b18986e9b462681fa91898f49b86261b26a1898bc9b062610a681898fb4bfa262d26be898be9b7a2613169e898729bba261216ae898545b3a2619e68e898f59bda26125ab689bccab5a26df2a96898fa7b9a262e06a6898461b1a277c420df8c344c2b35f51309055d44c2815b513168f4d44c7d3dd5131f315544fe24595131f714544c24b5e51316d35944c7b4da51309d34944c374dc5131f7d5144c7a4d85130d934144c5e4df91308535e44c5a4db91317d34e44c394dd913090b5644c2a2d99130cf34644c7accdf29f4898658ad2261ad21e78ea44e9225291309c77244eac2417bda489cb84b122791128489864bbe22619ceb889842eb622696b298898b9cba2262f4ea88984ba98b3b911309754444e4225e113085d5844ce08da1130b472e1a642262d9ae089fe38a822696b2c08985d2a0226194aff098f52afc26751adf09db84a7c26b86aef099b46abc261556cf09867da3c261186f70995b687ab36e130b276b84d8b3c77e997098fc3b9c263ccea7098597b1c26dcd68709a11abec2610baa270dd84c3455b613a3094d84c23d5f211eb09d938aac2619e2cb098b66a2c262d86f3098706acc26121ad3098544a4c270722e309a8d6838eb46130c116184c281d061317877e84c291d7a1316c76e84c5f1d3a1309277684c89555a136e6b6684d70d51a1308d37a84c2b4d6a1338236a84c7a4d2a1317937284cc7d54a13098b6284c5acd0a135bfd06437e4271212b9098582b64263f0e99098f33ba4261c5ea9098b57b2426175ecef0c484ef825e21308275884c245da2131faf4884c387dc21308bf5084db9ad82135c354084ce08dfc13a27168586f8261802de098678a782769e2ee09d904ab8261082ce098520a38261312f6098593ad826198ed609e504a58267046e6098f9da98261976c6098b95a18261556fa09871dae8263df6da09c0f8a6826174aea09a8e3aa826187a65c6e504d135514130ca57904dc2bc77e9b209e978b482784129209864bb882612dea209844fb3bc384130cf14104c5b0df813e3f15e04c2a15b81309854e04c259dd8130d2f5604f3fc5981352f94604c7dc5e81317715a04f9025a813f3f14a04cf3d50811e409848ea902647c6c409a2b1996bb08130c017c04fcfc5701309f76c04cc7d53013087b7404c31ed5013172b6404c22ad10130b2b7804c7c6d60130ad96804c2365201308917004c364540130ca96004c2d05001308997ff8c34857fe30cb36ff8c5acd3fe31e9377f8c5e4d5fe350bb275773fc6183a8ff19c11bdfc63e76b7f18b95b5fc62e3697f1a97cb9fc63ee2a7f18bb8b1fc7e7e287f184fbbefc62e72bbf1846cb6fc619529bf1844cbafc61966abf18f49b2fc62d268bf18be9b4a83e7e352d359f8d3ff5a7e30cb349f8cc0f5a541e3f18600a8fc619e2c3f1eb78a0fc79de2fdf18418af7c61862ddf18bc0a77c73de2edf1860eab7c63d3acdf19c11a37c63e76f5f1845dad7c61976d5f18b95a57c61156e5f18555a97c61c76c5f18bf5a17c61b36f9f18f7dae7c703e2d9f18f92a67c6134ae9f1850caa7c6a5f2c9f184fca27c63ee2f1f18bb8ac7c618ced1f18474a47c61362e1f185d8a87c63e32c1f19be693abb03e316c37f78c33357de308cd6f78c7c3442419ef1a26abbbc62e72aef1b85785e9b9de36e6b4778d70d5ede338235b78e89c489a9d6f18600a5bc62d9ae6f18b61a9bc61acac6f185b2a1bc62ecafaf18fb3aebc7f842daf1f790a6bc6174aeaf1be88aabc7eb82caf18fb5a2bc67242f2f184d5acbc6187a629ee978c2abd25e31eef7178c28fd45e3fcf16178ce08d05e309e72e1a7f3c689aabcf18b9cb73c62d9a9cf184f3bb3c6101eacf1ae1ab33c6615e8cf1a7febd3c6e90e7402da78c33c5a9e316cd4a78c5b0dc9e30e0d5278c243589e309c74278c5fbdf1e30a895c78e0e45b1e30e3b4c78c5cadd1e30c6b5478c2f6d91e31f3b4478c7ab5e1e3626d05ef6c3c7f8e2d0f1853aa43c79ee2e0f18b63a83c617cec0f18b57a03c61bdeff71845fafdc61b7edf718fdfa7dc61aeeef718b7aabdc6e5f20b9ee7b8e5dc51ee31ed17bb8c381d6ee316676bb8c2d9dc7219771fdb8b9dc6104ea771848bb1dc63f5e8771870fa5083f6e3fc715db8f4dc5b6e30c114db8c7e1dd6e30e4755b8c2c9d96e308a745b8c221de6e316f559b8dcbe4168dd371fe38a4dc7dae2e3718632a8dc6148ec3718717a0dc6113efd718b4faf5c618eedd718b7aa75c6e5f208eef6b8fd5c55ae30da766b8c7edd1ae3afd10f3b7d5c7f8e2b571dcb8b55c6140e95718f33b95c62ecea571864bb15c63d2e85718b7abe5c6e5f20ce6dcb8e65c5b2e3178758e0665c782e2e971e4b8aa5c75fa2b170e4b8ff1c512e3176f78b8c5bd42e5db171f0b8b45c62dea9171fe38824fbc2e3fc7150b8e39c412bdc171ff38a05c6160ae430ff38f79c57ce3092f5b68779c7dce29e71851f9cbe3dce3afd15738c25bd9ce352f9325e639c62dea099efb38c7ffd6ce3fc716b38c5fd52ce30ac77338c7b1d4ce30de76338c5f9d0ce317d77d38c7abd74e30bef6d38c5cfd34e31f3f7538c26fd54e30b5f6538c5efd14e309357938ffec564e35c356938db9ad24e338237138d2d6544e30ba56138c7a9504e331bd1b467f1c61586bc7185ffb71c62ffe9c718fffbb1c61506ac71c7d8b31c62fea8c718711bd1c6158eb4718f63b51c61bce94718bf3b91c61baea4718bebb11c63d5e847184f7be1c617deb871869fb61c62e7e98718f9fba1c6157ea87184dfb21c616be8871d210bc1c61526b071849ab41c700e29071851cb81c63e72a07184bbb01c619ea5566c038efec5ff63afd106ef6fec6b86adfb1a11aa7ec7caa2efb186cfabec612eecfb1869ca08831f6308017bd8c2b356f630bff6bd8c5ffd2f631fff73d8fcac54f630c2963d8c28a50f630e297dd8c24a5776309076dd8c2c1d37630ca775d8c5a9d57630e5765d8c255d1763175779d8c2b5d67630bd769d8c20dd2763))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6a98b81b5aa63fd23ac0cb54c2b35cd5316d35354c7b4d8d5309d34354c7a4df5530d935d54c5e4db55316934d54c254dd55317d35554c262d95530e534554c2b4de5539d295954c24b5a5530cd14954c2395c5530e515154c294585534eaf4154d84bca9f1fca98678af2a62d86dca9fe38a72a7f152eca98706ab2a6121acca984e3a32a63faef4a98bf7ad2a6197ed4a985dfa52a61512e4a98fdfa92a618bac4a985efa12a6f97a7ce0fc54c33c57153fc716c54ec2a5315309897454c209d51530c276454c5c9d115308a77854c5bd4f70db0a98b66b42a62d8690a9fe38b82a75652a0a98456b02a63eba80a9846ebfca61a5abf29867fb7ca6ddbe9f298682bbca618baaf298b7ab3ca610f68f29863dbdca614f6b7298b95b5ca6115697298555b9ca63eb6a72985edb1ca62eb6872986edbeca61436bb29a98eb6ca6f0d69b2984a6baca62daa083ed594c33c5965316c34594ff1c5e653e9295994c2a15a65316854994c2d5dc6530d2f5194c35bd86530c894194c5dbdfa530d055e94c3175ba5364ed3e70674a61002ed298600ab4a61522cd2996a6a34a61902f5298fb4ad4a61a424bb2ea94c20052a530acd7294d163d4a53092d6294c23950a5308957c94c5f9572530c816c94c2a453253173130977a4a7f8e2a929d094b24a63da289298503bc4a6122eb129854bb44a63d2e9129862eb84a62dea66acd094ef8a582530aa74094c2d9dfc53089771c86f8a75c52de298683a78a6148eee298693ac7035c53fc716714ea8a51c5396297b14c5a7d6c530dff6b14c7addfd8196298b66b98a62d86a6298682b18a618ba86298b7abe8a68276ba298bdeb68a63f7a9a299d8d85d0bd45317a904e06a8a6126eca29870fa28a62efe9420f914c7ffd6453f6716914f10a524530a397114c34e5445309a76114c5ddd04530cf77e14c7ddd78530d776e14c369d38530af77614c59dd58530d976614c7c1d18530c777a14c7edd685308876a14c21dd285317b77214c24d548538d715090710a62d8684298fffbe0a7f8e2b829c3e4b60a612ba98298f51ba0a61346a8298fe3b20a6184e8829870bbc0a61a2eb0298bd7b40a6143e90298fbfb80a619bea029867fb00a63eee8029849abff27df92bfc9853ab7f262dea9fc9b97c8217bdf938fc9041f6bf26174acfc99c909f4431f93f1a17be4cabd56f936edf6be4c30752f93085d73e4c5ce54f93085f63e4f27241a1d87c98600bef262d9abbc98fffb6f27f8e29bc9c8e4baf261a82abc98594b2f263e528bc98683bcf262e0eb3c98553b4f263d4e93c986abb8f2616aea3c98fabb0f262dae83c98febbf726126ebdc9865bb7726156e9dc98f5bbb7261b2eadc9849ab3727e3928dc9b735bd7272b92b5c998fab572751121796cae4c3075cb93085d52e4c335d8b9309d742e4ff1c5f39399c95ce4c2e95b39308f5431066727b442e9c9f310aa7262f2ec9c9847aa2726a5f29948f8e4c29d5639316f568e4dcbe419ad91c98b66b87262d86a1c98fffb0727f8e281c9da64bfb262d7abec98bdeb7b263f7a9ec98551bbb262d46aec98693b3b262e4e8ec9844bbdb26152eb6c98f37b5b263e3e96c98bbfb9b263dbea6c986ffb1b2615ee86c9849abeb27d592bac9853ab6b262dea9ac9b97c8397bd5939cc95564c217595930e5f4564f8b25e59309a55964df445a5931f434964cb3d41ad5e2c9871fa8b27bc42c2c98fa1a0b26120afcc98502af3261a9edcc9be99820bb39930b437664c7ded5993172b6664c35ad19937d117a64f78841c7db4c98fffb5327919294c98bafb932611bea4c98b6fb13262e8e84c98fa3be32615ceb8c98f97b6326115e98c98677ba32615dea8c99c09859db9193fc714464c24d5e193b0f15864fdd25a1931ed14864c381dc19316675064c2d9d81930be74064c5a5dfe935c355fa4db9adbe9338234fa4d5ed5de93368d57a4c2aad9e932c0d47a4c7a94408df749fe38add27b692d7498632a5d26188ee7498723a9d262ecec7498497a1d26183efb49854faed27d61216eeeda4ff1c53693e34975a4c5ddd569316f765a4c369d16931f0779a4c31dd66931fb769a4c221d2693eb090f3b78d27f8e2a349d8a4b0d2616de83498fdfbf5263e4ebd498b4fb7526114e9d498f4bbb5262edead49847fb352613fe8d49ae1abd526dcd6b549d4a4b5526183a95499620b952612bea549847ab1527f8e28549a97cbe5273292b9498447b65262e72c3d0cca4c7dc5d293f3f10bb86a5262d9ac9498f56a252722e2f149841e82cf36293bb0968a4eb92522930a4770a4c251d42931f6760a4c34bd029317ef7f24c387d7c9308ef6f24c21753c937e997724d2b7c96b1ae498400b392611e28e498566bd92617feb649fe38b5927989296498608b99261c22a6498488b1926140e86498bc3be9262d8eba498be3b6926124e9a49912aba9261a8eaa49b735b292611a68a498569bc92610bab24998fab49263d2692498bc9b8926190ea2498639b0926131682498b59bf1261c96bc499736b7126b00e9c49844ebb1263cdaac49857487f6398930acd4624c2b0de8930bff5a24c5ffda8931fff4a24ff1c5c893ff895224c357588930b5d4224c5d75f0930a235c24c209db09309174c24c7ebdd09308bf5424c2735909317cd4424c7e7de0936e6b5824c2175a09331f54824c243dc0935aa75024c227580930a4b4024d414c1c95ff898678afe262d86df89ea44a7e26160aef898542abe262d0acf898f42a3e2612cef78984b7ade261612d7898f91a5e262e5ee789842ea9e2612eac789ecc4a1e278712fb898482aee26140adb899df0a6e262d1eeb898fa7aae2663eacb898f98a2e2613eef389c344ace263ee2d3898554a4e263dd2e38986e9a8e2660c60b18e1c4c3005071316cd7ec4c7ab57b131f3b6ec4c5cad3b13166b76c4c7bad5b130a9b66c4c336d1b13087b7ac4c79ed6b131f7b6ac4cc7d52b130cc372c4c7bf54b13f48962c4c7b950b1317957cc4c5f0573130bc10f3c766262cda99898566ba6270d12) (ReplayFast.packedGroup 6 0x929984ccb8a662f32a2998fb4b0a661bda82999702bf2662e822a44de4cc2e35b9330a3d4e4cc340dd9333b59564cc232599331fc5464cce515e9330c135a4cc8315a933172b4a4cc201dc9330c07524cc296d89331e7b424cc7dedf13308ab5c4cc2aadb13308654c4cc5d0dd1331f2b544cc22ed91330dbb444cc7bf5e1330a79584cceb05a1331f69484ccb815c133174114c2682661802c0998b66a02662d86ff198f56afc663e76df19845da7c661976ef198b5dabc662e56cf198455a3c661556f71984d5adc661036d719852da5c663cf6e7198fbda9c662fb6c7198f7da1c663d56fb1986d1aec66171adb19982ca6c661192eb198fe2aac6610cacb19c98ca2c662e86f31984f1acc66d13ad3199f8292ecb26330c01718cc2ffd46331efd618cc29e506330e457e8cc26657a3317996e8cc2c3d3a330da1768cc2d055a331741347c734662d9a8d198b61bd4663f92b519be88b54661a9a9519e574b94663ed6a519982cb14661356851986fdbe4661b46b919851e87ab3b23316cd4c8cc5b0dd2330d23548cc2e8d92331f0d448ce5865e2331fc9588cdf445a2330d4d488cf2ba5c2330d6b508cce19582333059408cc5cadfc331ead5f0cc7badbc331f7b4f0cc59b5dc330ded570cc7bb59c330999470cdfb75ec3317435b0cf5fa5ac330cfd0bb4658671032ba18f30cc23c54c3316d3630cc8f250c331e937d0cc39448d55ba198b66b6867d4329a1999f08206bd4330c01550cc33c5943316cd450cc7ab5e4331f3b590cc22eda4330cbb490cc5aedc433172b510cc22ad84330aab410cc26adf83308eb5e0cc7badb8330a5b4e0cc2d6dd83309db560cc38ed98330bfb460cc316de833176b5a0cc7aada8331f4d4a0ccac9dc8331f63520cc5e3588330865420cc33f5f0330b895c0cc2095b033589d4c0cceca5d0330b41540cc2e45903317e952b4620661586f01985ffac0662cdad019e6f4a4067fbd2e019ebf4a80661332c0198fb4a00663fd2ffe98be7affa676e6dfe98fd8a7fa6158aefe98b69abfa63d26cfe98bb9a3fa63f96f7e98f7cadfa614060922ebf4c2b352fd30bff73f4c5ffd4fd31fff63f4c59a50fd30e4f7df4c7cc577d32ea36df4c5b4d37d31ed375f4c7a4d57d30d9365f4c262d17d30b7379f4c242d67d30a8b69f4c24b527d3f2e971f4c239547d31f7d61f4c5e1507d3170d0f5a7f7a61036bde98b95b77a616569de986b5bb7a610b6ade98f5dbe7a39bd30bff46f4c2c3debd381e95af4c5cadabd30b2b4af4c35adcbd3085b52f4c7aed8bd3f9e942f4e5aa45d45f9e9860dae7a61436d9e99162a67a61156e9e98555aa7a62f1ac9e98675a27a61bb6f1e98bfdac7a6f2b6d1e9872da47a61a76e1e9856aa87a6564ec1e9abde8219303d30acd7f74c2ffd7dd30e3b6f74c7d353dd31e8d7774eeba55dd31fe96774c5f3d1dd33b737b74fe2456dd30ac56b74d00f52dd31ed37374c24b54dd30a916374c33950dd317317d74c21a46c45bae98f75b6ba610369ae985fdbaba74ad2aae986a29dedb95d31fc94574c353476b1f2e985ffacba61952d2e98b34a4ba61c9ee2e98fbe8e86b45d31fff6174fc8a505d309197e74c7ce579d39ce96e74c24d47fc59ce98678bb3a63ffeace9fe38b33a730d28ce9ec74bd3a781d2b4e98608b53a6131294e986c4b93a61c0ea4e98fa3b13a6104e84e98613be3a62e4eb8e9c1348229bb1d30cf14c74c7ffdd1d3fc715474c7b4591d316894474c7a25e1d30a075874c5b9da1d309174874c345dc1d30a975074e09a43d2dc0e98fffa03a7f8e2ff69ebb4afda746d2df698523a7da616ceef698697abda615decf698bf7a3da61c3ef769864fadda704d2169eebb4c5b352ed316c373b4c7ffd4ed3fc7163b4c32b50ed3095d7db4c7d7576d31ea36db4c268d36d31fc775b4c385d56d30a1f65b4c337d16d30cff79b4dbb7d66d3afc969b4c341526d30c5d71b4c38e49ce9a3698b61b0da7f8e28369c634bf5a7ccd2bd698582b75a62cce9d6985abbb5a612dead6986b7b35a63e468d698bb7bd5a61a0ab569862eb55a6e39a95698b97b95a70ad27ce0d2b4dfb758ad3176904cc615a6155ef969841eae5a6197ad969843da65a618f6e969853daa5a62e56c9698455a25a61556f1698595ac5a63e76d1698f5da45a612f6e169850da85a619f6c169db54a05a61986fe698461af9a63e9ede6984fea79a676e6ee698fd8ab9a62da6ce698f49a39a6158af6698f39ad9a62ee6d669857ca59a67e7608b8f334c5b0d4cd3fc716334fa9a50cd30aa37d34c37fd74d30d056d34c317534d3ecc9177a7a9a7e4d2aa69e934b29a6154e8a6985f3b8643e4d30d075934c5b1dc321d269fe38a49a7f8d2e2698feba89a6126ec2698f5ba09a618ba4ce8fe34ff1c578d3ac696e34c317538d330817634c7efcb869ac69f0c8b31a643ea8390c634c7ffde8d30b5f5a34c5d7da8d308df4a34c5b7dc8d31edf5234c5d1d88d30ae74234c5b5df0d31f2f5c34c22bdb0d30cef1d11661a63ffee869fe38aa1a614eac869fe54a21a616bef0698bafac1a611bed069866fa41a62dbee0698f6fa81a62e8ec0698fa3a01a615ceffa98b73afea62daedfa98f97a7ea6115eefa98677abea615decfa984efa3ea61a0af7a9862eadea676c6d7a9f3d4a5ea61272c7a8f3d4c7ffd4f53c9a963d4c7fdd0f530d5f7dd4c840577530abd6dd4c5b353753087b75d4c31ed57530a7b65d4c59ed1753172b79d4c22ad67530aab69d4c5aad27530d6b71d4c246d4753085b61d4c2f6d07531f3b7ed4c7aed7b53086b6ed4c7c6d3b530a1b76d4c256d5b5326fd66d4c21651b531ead7ad4c20f56b5373b36ad4d4ef52b53b6a972d4c33c54b531f5162d4c23650b530ad97cd4c79a57353dae16cd4c7e453353343974d4c242553530b8d0412726a63ffe89a986afbc6a64202b1a98b66b46a63ffe91a9855eb86a610f6a1a9853db06a62e5681a98555bfaa63e76bea98f5db7aa614369ea98f56bbaa62cdaaea9841eb3aa72d528ea99d64bdaa6159e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa055c5cc393db17317cf4c5cc2b35d1731fb1545cc7cc591730975445cc25c5e173f891585cc5b4da1731ed3485cc274dc1730dd3505cc7a4d81730d93405cc5e4dfe7308535f9cc5a4dbe7317d34f9cc394dde73090b579cc2a2d9e730cf3479cc7acdee7329d15b9cc59b5ae73cb2140ac65ce62d9ae739868aa9ce72a72c73984d2a1ce61a0afb399b46aece707a2db39855585eab36730bff759cf54e5567309a5659cc341516730905799cc28156673368d699cc23dd26730e4f719cc5f3d46730aab619cc34e506730cab7e9cc2b6d7a730bff6e9cf34e53a730b43769ce63655a737d33062f734e617fe8d398621bd4e6adfeb539a6638317baa7316cd4a9cc330dca7339b10fa1694e618faec38e29cc2ffd0a73e9397c9cc2c5d72730b376c9cc31bd32730d1f52107a4e6126aa939e91cb24e78c728939cb1cbc4e73c72b139e09cb44e77c7291398582b84e62ccea1398497a908382731ed1409cc799dfc73176752106f8e6b86ade39b735b38e33c730c65771cc2d9d5c730e2f5210738e7f8e28e39e2a8bd8e77472b6398b4bb58e616dea420cb1cc381dcc731f87531cc391d4841c6398553a18e61aaefa398faba9083747338236d1cd5ed53473368d751cc2aad54730cab651cc2b6d14737abf791cc2af564731f392547748e7f8e292398614b88e6160ea2398b53b08e612ae82398babbf0e62d6ebc39ae1ab70e670469c39d2d893423d8730bff561cc5ffd9873fc71461cec0e5e8730c295a1cc2c1da87316a74a1cc255dc8731757521cc20dd88730b37421cc5addf07309355c1cd70d5b0736e6b4c1cce08dd07357b5541ccda359073aeb1441cc2aade0731ea516066c0e62ffed039cbeca40e71fb2e039d174a80e610fec0398b3fa00e61b8effd985e3aff66102edfd9860ba7f66186eefd984d7abf661b5ecfd98ff7a4f631fb30bff7becc2bfd6fb30d1f6becc35fdf7b197d985ffb9f662ffea7d9fe38b1f663dfe87d9d174825fbf7b30bff5decc5ffdb7b3a3d94decc29fdd7b30dc755ecc2f1d97b3081745ecc305de7b30c3759ecc26bda7b30daf49ecc207dc7b30d3f30f968f662d9ac3d985ffa0f6745d2fdd98513af7661c4eddd9858ba77662e2eedd98b9bab76618decdd98537a3766163ef5d9855fad767e9b2d5d9d4eca57674bb2e5d9869cbe7634bb316cd62ecc2ffd0bb3e9d97cecc23dd73b3179d6cecc7ab533b387992e1a7a76611ea72f8d4ecc2ffd93b3b8d944ece1e65e3b30bff58ecf3e65a3b35c3548eccda35c3b30aab50ecf0b6583b308f740ecc3415fdb3ba595f6cc230dbdb317254f6cc2ce5ddb30b0f576cc59d59db30acd476cc5b35edb30bff5b6cc7ab5adb3340d4b6cc59b5cdb31703536cc5f3d8db30c3f436ccef35f5b30e3b5d6cc5cadb5b30afb4d6cc949dd5b30cfd556cc393d95b30b85456cc7cc5e5b32ea3596cfe245a5b31ed3496cc24b5c5b30d93516cc7ea464f1c2d985ffa0b661a72fcd9d66caf366120adcd98502a73661c9eecd9be9985f3b59b308c3666cc5b3519b30bff632c7d36617feb4d9862fb5366a5be94d9d248b93679f32a4d9ae1ab136611ee84d9869cbe36731b2e8d8dc6cc2695b1b30ba561ac66366d5be16ccf46cf236551b3955904617236617fe88d98482bc366140ab0d98727b43662f9e90d98f98b8366159aa0d98bffb03663f6280d984babfd663ce2bf59fc48b7d662da69f598f69bbd6613a6af5986e9b3d663d268f5986c9bdd662f26b7598429b5d662d2697598be9b9d662ee6a7598585b1d662d1687598729bed661216bb598545b6d6619e69b598f59bad66df2aab598496b2d663dd28b598701bcd663e32b3598f7cb4d661ada93598b62b8d663d8aa35986c6831d386b30bff41acee965fab308f75eacc34e5bab3ae594eacc317ddab352df56acc5bd59ab3cf9946acd70d5eab30cc35aacc230daab30c7d4aacc5b35cab3097552accba8d8ab316d342acc7b4df2b309d35cacc374db2b31e934cacc364dd2b3179354acc214d92b3169344acc5f4de2b3098b58acc394da2b3090b48acc2a2dc2b30cf350acc7acd82b31ead40acc2b35fcb30bff5f2cc59b5bcb317034f2cc24b5dcb36f950be76b9679ce2ce5985ffa3966187ef659e630ad9662d9ad65985ffa59679f32e659ae1aa99661186c6598f56a19662e06fa59a66385f3b74b30bff6d2cede6534b3a491752cc317d54b3f799652cd70d514b3cf99792cc330d64b308c3692cc30fd24b38459712ccda3544b33bcd612cc2aad04b30e3b7e2cc37ad78b30a1b6e2cc59d538b3172b762cc2bed58b316cd662cc5b0d18b31ead7a2cc59b568b30d036a2cc5fb528b30da3722cc266548b37edd622cc2e8d6c3184598b66be1662d86b8598fe4b6166fa22985986b5ba1663ed6a8598b95b216613568859840dbc1661bf6b05985bab41673f32905986d1b81661746a0598f86b01663d5a80598b36bfe662fdabf9984ccb7e67afd2bae8cfccc5b0ddf330de357ccc278c76b1cf998fbda3e66a6120cfafbccc2ffd0f31b79985ffb5e6614ea97998b7ab9e6618bea799871cb1e67f7328799e630830fbf7330c015dccc5b35b73316c34dccc2ffdd7330c3f55ccf64659733cd1945cce8265e733166d59ccef265a7330da349ccc2bedc73316fb51ccc7bed87330dfb41ccc5cadfb3308ab5eccc2aadbb3309ab4eccc206ddb330a5b56ccc2d6d9b3309db46ccc38edeb331e7b5accc7dedab330c5b4accc5f6dcb3309bb52ccc32ad8b330cbb42ccc7dadf333be995cccc5d0db3331eed4cccc5fb5d333170354ccdfb75933317cf44ccc2d05e3333b7358ccda275a33396a948ccc2535c333178d50ccc2c3d8333452f40ccc2095fd330b4504326fa663dfade99d34ca7a66129aee998bc6aba668a5ece9984a2a3a6610caf6998412ada663fd2d699db54a5a66fdbae699856a8fc834d330cf1634cc2ffd0d333e217d4cc2e25753308c96d4cf4a6535330a79754cc59a555330865654cc2c3d15330bc5794ce5aa565333ac90be774a662d9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e937782c364d5e0b17936782c5a4d1e0b17d37b82c34cd6e0b1fcb6b82c394d2e0b0e337382c7ecd4e0b2a356382f4c150e0b0af17d82c5e25760b0d316d82c5a45360b54f97582d14bd560b0ce56582c368d160b09c17982c33f5660b17a9072774c1611e29305f30cb8c161c12a3058528b0c162f6216c8c182c5b0dfa0b17435e82c7dedba0b08fb4e82c5cadda0b08ab5682c2bed9a0b17fb7c82634162d86f5058fc1ad417720ad5058f9da54161976e5058b95a94161556c50585fda14163df6f9058fb18368b720b08f16c82cba8d320b16d37482c7a4d520b09536482c5f4d120b9a057882c3825620b17896882c33c5220b16c37082c2e25420b452f6082c35ad020b0da37f02c5cad7c0b0bfb0fb17781660b29e05f7fcbb817840aae059751b381611e28e058b69bd8163d26b6058b49b581612a696058be9b9817340aa60592fcb1816a9f286058704be81769c2ba058b98b68162f12bdf8cd02c23c5d40b16cd5502c2ffd940b0af14502c36c5e40b0e515902f9865a40b17e54902c5a85c40b0de95102cf5b42f9dc20585ffa08162e86fc05863eaf0171ff2dc058727a70163e62ec0585c2ab0165d46cc058b69a30163da6f40584e9ad0161ba6d4058f49a50161b26e4058bc9a901610a6c4058b49a101612a6f8058be9ae01618e6d8058f39a60161316e8058fe5aa0161c66c8058fd9a201616e6f005951aac0162fe6d0058bdca401610f2e005865ca80162f52c00591daa00163f62fff9aa7caffe65c82dff99ce2a7fe61ca22dd8f7fcc33c55ff31f7b67fcc819419f58ff98678bdfe62d9ab7f98b61b5fe619fa97f98f56b9fe7b7f2a7f9ad4fb1fe61b4687f985c4befe615f6bbf990a28f883b7f30cf14dfcc28f5d7f30c1355fcce51597f33cc9040362fe611e2f3f98678acfe61192d3f98484a4fe62f1ae3f9e0fca8fe61c12c3f98698a0fe62d22fdf99751af7e61586ddf98b61a77e617feedf98b69ab7e63da6cdf9aa7ca37e703f2f5f98f49ad7e61b26d5f98ba0a57e619cae5f98686a97e6161ac5f98fe5a17e61ca6f9f98fa6ae7e68a5ed9f98491a67e61382e9f9849daa7e611c6c9f98654a27e62f52f1f98455ac7e61b46d1f98727a47e63cd6e1f98b4da87e619fa606ee0fcc958c2fa581f98b69bfbe63da6bef992fcb7be6a9f29ef98f49bbbe61b26aef98528b3be62e628ef98548bdbe62fa6b6f98699b5be63f9696f98719b9be7cc32a6f9b7c7825238df308f1437cc5b35f5f30bff5d7cc3075b5f30e434d7cc210dd5f3179d557cc7ab595f31f3b457cc22ede5f30cbb597cc2aeda5f3172b497cc22adc5f30aab517cc5aad85f30a9b417cc296df9f30e3b5e7cc366db9f30c5b4e7cc201dd9f3176b567cc7bed99f30c9b467cdf445e9f3da795a7cc30fda9f32ea34a7cc5b4dc9f31ed3527cc274d89f30dd3427cc7a4df1f30d935c7cc5e4db1f308534c7cc5a4dd1f30953547cc5f4d91f30d33447cc262de1f31fcb587cc394da1f30e33487cc22cdc1f31fb3507cc352d81f30ad3407cc33cdfef317f35fbcef5e5bef316b94fbcc5f3ddef31fb157bcf8de59ef3b57947bcc3295eef30b395bbcc2a65aef3f7014bbcc2c3dcef3097953bcc28958ef30e4f43bcc7cc5f6f3cb795dbcc2325b6f30e094dbcd53e5d6f3169155bcc3395d451cb798478a2de619e2f37985c4acde660b2d3798bc4a4de63d1aa390f1bcff5e546f316c361bcc5e3506f31fc518627f5e753523058debcc23c5baf30cf14ebcea5e5daf3b57956bcc33159af30bc546bcc2e25eaf34685182c6d5e62d86d5798432a55e61b0ae5799593a95e61b46c57985c6a15e660b2f9798fa6ae5e61826d9798464a65e61a1ae97986eeb05e352f30bff64bcc5c9512f30b3978bcc326562f30b0f68bcc37e522f36f8f70bcf54a542f31eb9055c705e611e281798b69bf9e63da6be798f49b79e61b269e798b49bb9e62fa6ae7986d9b39e618e68e7984c5bd9e61c66b6798704b59e61a62967984a4b99e611a2a6798b48b19e6192286798fccbe9e65c82ba799ce287f63b4f3dc794d3cf49e5d4f309f3553cc2fcd94f31e93453cc5e4de4f31693593cc2b4d59c1d2798400a49e6159ae279864aa89e6152ac27985f2a09e62fcafc798472af1e619ca3cd4ee3cc5f4d38f30833763cc7a4d58f31793663cc234d18f309f37a3cc2e4d1241b47985ffb51e63ffe94798614b91e6160ea4798b53b11e612ae84798babbe1e615aeb87985ebb61e61c6e9879859bba1e6126a8ab0d43cff1c590f30961443cf16e5e0f3b3b9583cf36e5a0f30a75483cf7ee5c0f38079503cc5add80f316f52647601e617feffb9ec9cafee6126acfb8efdcff1c53f73169777dcc5bd55f7316e1047373ee7cb728fb9fe38bdee7f772b7b9d210b5ee6160a97b985c3b9ee6175ea7b985b7b1ee6e1a287b9862ead743f773fc715ddcc311db773092f4ddcc307dd7730a9f55dccddbd977316f545dcc3175e7731f39209d6cee63ffed3b9846fa4ee615cee3b9856ba8ee63e5ec3b98677a5f0307730bff7edcc225d7b7308b76edcc79bd3b731f1f76dcc5bfd5b73a4215174736e733728db984b0bd6e78b72b5b9e29cb56e617ce95b985ebb96e62d5ea5b986f7a90838b73095d42dcc385df3730e375cdcc5ebdb3730a1f4be0666e617fee9b9c4dcaa6e61c6ec9b9d17482dfb13730bff78dcff1c56373d6b968dcc30a523730b0770dcc5a9d4373095760dcc5d5d03730bd77f5cc2cdd7d7316b76f5ce94e53d730935775cd70d55d736e6b675cf3e651d7338237b5cc330d6d731ea5575875ae617fe96b9d174b9ae72fb2a6b9857fb1ae6144e86b98713beae6162ebab98b8bb6ae62e6e9ab98637baae614deaab9868fb2ae6163e8ab9855fbcae62d7eb2b986bfb4ae74a7292b9fbccb8ae62d9aa2b985ffb0ae6b86a82b9e7ccbf2e73672bcb9c65cb72e614729cb9869cbb2e611eeacb98682b32e7ca72ba58c65cc2ffde97397395a5cc317da973a4914a5ce6365c97308f7525cc2d0d89730cc3425cc2415f173) (ReplayFast.packedGroup 4 0x1af0b0bff4bc2c5ffdcf0b1fff53c2ff1c58f0bbd8543c2d9b7df70b087f5dc2c31fdb70b0a7f4dc2c59fdd70b1e7f55c2c371d970b0bc745c2c205de70b0c1759c2c20dda70b0c3749c2c26bdc70b0daf51c2c7fbd870b081f41c2c34fdfb0b0b3f47426f61617fedd858bffa76172b0aed85ccc2ab616160acd858b33a361612aef5858497ad6161b5ed585d6dc829bb2b0b0bff72c2c5ffd4b0b0be762c2c2f5d0b0b16af7cc2c37bd730b0b3f6cc2eb6e42d7d998585ffba6162ffea9858fffb2617f8e28985db42bc61610feb185863fb461614fe91858b3fb86163cfea18586e3b0616178e8185840bbfa16182ebe85841bb7a16186e9e8584d7bba163fdeae85840fb3a161a7e8e858fafbda16c3e6097edb42c2ffdad0b1fff4b42e0ee5cd0ba8795342f2a158d0ba2e94342c289df50b0e275d42c2c5db50b17174d42c2dfdd50b0adf5542e1e656509ca858fffa2a1615aef285da3ca66e3650b0bff6942c7ffd250ba2e97142e5f65450b0aff6142c5cdd050b0c6f7e42c347d790b0b1f6e42c2afd390b0d7f7642c2b7d590b99b96642c29d5190b16f57a42c317d690b0e396a42f39c5290b08f77242c3415490bc6f96242f0d65090bb8d97c42c5c95710b0ca56c42c2ce5310b0b0f7442c30fd510b8bf96442f7815110b1e8d7842c2535610b0b8d6842e3415210b83057042cba8d410b08f16042c5b0d010b0bff7f82c5b4d7e0b1ed36f82c274d3e0b)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| pos 114 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| pos 114 ||| pos 118) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| pos 114 ||| pos 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b23 : f 23 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = false) (b114 : f 114 = false) (b118 : f 118 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 47, 56, 65, 78, 85, 87, 152, 174, 193, 212, 214, 228, 236] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| pos 114 ||| pos 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 47 ||| 2 ^ 56 ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 214 ||| 2 ^ 228 ||| 2 ^ 236).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h228 : (2 ^ 228 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h236 : (2 ^ 236 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h47, h56, h65, h78, h85, h87, h152, h174, h193, h212, h214, h228, h236]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 228/2=114 by decide, show 228%2=0 by decide] at ek; simp [b114] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b114 : CertH5.Sinz.extAssign p w 114 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, false, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b23 b28 b32 b39 b42 b43 b76 b87 b96 b106 b107 b114 b118
