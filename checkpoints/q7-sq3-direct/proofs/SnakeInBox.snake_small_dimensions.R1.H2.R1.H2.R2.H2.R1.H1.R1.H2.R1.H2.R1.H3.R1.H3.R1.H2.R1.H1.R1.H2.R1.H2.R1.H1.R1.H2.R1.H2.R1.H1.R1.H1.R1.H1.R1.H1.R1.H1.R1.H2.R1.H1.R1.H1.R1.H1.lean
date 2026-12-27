import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43432789794823)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114908697043081))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077))) (.fork (leaf 117108525670533) (.fork (leaf 122108149311589196837830788) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 18143619768329) (.fork (leaf 18143619751945) (leaf 48929945329673)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181))) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540137479)))) (.fork (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 128104447402121)))) (.fork (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130303739125901))) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751783057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 33538661834773) (leaf 64325524299827))) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 34638307680279))) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258023)))))) (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 65425170161703)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288604825) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 55530505150469)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 48933166964745)))))) (.fork (.fork (.fork (.fork (leaf 48933166948361) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 119311039013063))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 51132458688525) (leaf 51132727140421)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306960662733)) (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 52232238784583) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 61028197556239)) (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 117112149942421))) (.fork (leaf 119311307415701) (.fork (leaf 134704738771093) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254295))) (.fork (leaf 65426780905495) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068499) (leaf 118211661586583)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882121)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 119311441764505))) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 123709622493385)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 123709622395033) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196))))) (.fork (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 52232641437727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))) (.fork (leaf 123710025179345) (.fork (leaf 141302345490641) (leaf 123709890961617))))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 141302345474257)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 128108608430249) (leaf 128108474212521)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627415068771))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))))) (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084202605)) (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 62129856913457)))) (.fork (.fork (leaf 62129722695729) (.fork (leaf 62129722499121) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104664461525)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)))))) (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 68727731888189)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985967) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4227345))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4227361) (leaf 4325665))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4276581) (.fork (leaf 4309349) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))) (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4424145) (leaf 4456913)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4506065)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4456935) (leaf 4473319)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 117659287601196)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))))) (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 117661435084876) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 15772254284) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 16309125196) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163))))) (.fork (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 37850546188) (leaf 38119047188))) (.fork (leaf 38253281302) (.fork (leaf 38521847846) (leaf 38924746820))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39058980934) (leaf 39730249820)) (.fork (leaf 40401535092) (.fork (leaf 5046837) (leaf 5128809)))) (.fork (.fork (leaf 5210681) (.fork (leaf 5210739) (leaf 42820592185))) (.fork (leaf 5292603) (.fork (leaf 43491762747) (leaf 43625996859))))) (.fork (.fork (.fork (leaf 5374599) (leaf 5390985)) (.fork (leaf 5407371) (.fork (leaf 44834103871) (leaf 44968337983)))) (.fork (.fork (leaf 45102572095) (.fork (leaf 5554845) (leaf 5571231))) (.fork (leaf 5587617) (.fork (leaf 5636775) (leaf 5653161)))))) (.fork (.fork (.fork (.fork (leaf 5669547) (leaf 46981849669)) (.fork (leaf 5735091) (.fork (leaf 47116083781) (leaf 5751477)))) (.fork (.fork (leaf 47787254343) (.fork (leaf 47921488455) (leaf 5915337))) (.fork (leaf 5931723) (.fork (leaf 5997267) (leaf 6013653))))) (.fork (.fork (.fork (leaf 6079197) (.fork (leaf 6095583) (leaf 6161127))) (.fork (leaf 6177513) (.fork (leaf 51277341265) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x10011ffe636d440b013041dd6077a077ba3beca085760e08008fff31b1210281d140e9f03ab03abd0eb450422e11875287ff98d610ee80f5703d603d981ece8f6b2dba215bae11c3ffcc4c885a831a921dd8a5d81df21ffe634e473516c8c39e43ffcc690875003ac22d7ca0843a9a1ffe634243df03eada0840b5f0f910fff319b23d6c0f808f8703e317ac109f804c02856215b8111740be173c8c7647ff989a4c64a861e061f030fc0c4205d103ed37ac113f60a86053d829fc75d818e21ffe62af07d903ed81cee07b407bf83ffc1376616603e4b8c60629f8bde1ffe0a370523014840ed287a8479fa1980bb1089fa02a1029d880848c5e047b98c093b7a86a258aca33280d00068aa67304005df00f6107b28a6e3448da357908e40cc7040ba1a25ecac10051ffe0660315aa27e80a840a7b053f98ad01e568f16444595758a8bedc5c313a235d8452a0aeb06d30372c0dd00de6071781c681c7c07ce42d881da5c5a039e4453782a790a580947445d8119908a409da93cb04004200a3ffc0a94566203d423cfdadb0094744ad822ecabec8466436f2226808a406b80415a1b00108e04d82b3d810c177c03d841eca223be9a043ffef09c3ffc13f40f2b444595185d6141001173ce272473383d680f820f8a020201748bd6084fc04fd027ec150c0a7f03c8a1e1909805cbd42b70c3a9121c0c764300989f09ffa628027f883ddd1e6e858e02d6121fd1ef48d264693a34a9198e0cca066701a101acc0cfe068701ac4396c9def295304311a24ad3c40b243dde0a9805210e51226590cfc8cc7069b816b2e5d57170abac52ca0b605042313697ac1bca41db216be07ca03e6030dede3c3ffc0f840fb3682102d7c7cb42e7d18ee8fff30ec98919177e05e00605019240c940e7e075b81f080fb80fb3710d03b5912fe504207cb22c9811140a460281124f8b8e889fa079721e315e7052ca1ffe6240473b03ab81dec07bebe4d0fff3117239580e8c0eea03bb01df10f025ec4710d013f013f40ebf476f21300148c0444245e52938200b889510540750075d98868a0840ea66e1b5a5387ff988640fb40f7f03e0188680ed2e16607ff969d111141f26121d86aa080288bf026018839104e0e6a03a09883da0845b081cdd61d41c9f040145cfa26ec0a045f14020022e79bca661f442a8015441eb407c407c5010100ba407ba6f58227e8150c0a7f03c8a1e19be0e8a4630db8ecab0f9341087af58779146e054c054581520148c61e02f58227e80a840a86053b029ecbd3061a003b501d990c0336a60c3c61a00ed961dc682107ccaf58227e8a0857c2e0e520734039d039ecbca749a608008b9e47ff986a9153e055002a8839a80ea0077607ad01ef81efe87c207c5010100ba45e8c427e027e813f60a86053f81e450f0c84c02f2981ee9be0e854c030082d5891748996467f233281a4e487f45732163808623afa1eef04016fbda28dc152c0a9702a602a2c0a905fad2f61810051ffe61984413812880e788e7e03a15b21845f83ffc0a42619147bf03ead1f5d7c9208028b9f47ff98621154e055407ad81f011f0f7c46be3ce17f43db03db81ee65e826821027e8a8903d7a173e8c7770b2a30280c0c0c0e030401ea50cc0504207cb2222c164c102564a3035d80d74616a0797227e8a82b7842080284fa445d04d74415c15ba94c54108b5a807ca03e603ce91e96de824330027e80a840a76053d83c991e1ee14e4b5fa13881ae486ba46b9835d81b9e4ffea52d0b9e45cfaebe8777ce0b102c61844d97dacc6c308a235bd1ae486ba46bd21ae01ae60d7606bd836380dbc070c036c0373c1b4c3f640389076f4c2460466445395aa1128e899f026c8170812d68bc7587da23bc0bc84e1c02ec218b828b42e7918ee8458045d916c1128e8b7e02e081290192eaaad43260331c1abc4c0f7ebb60d6c2253f7cc19f040145cfa31dd98d860e430760139909b204d80415a114808cc8d8e46c7a1b250d700d73035e01b441b5e0dce070f835f81b94070e05e3a13c18e288ac604f583068108c8c97423b017049c38094764f39919836f236fdc17a86b806bb017081b5e06c89a7f04e0306ba275c114e04f846e72373d0d700d7306c7036a80e1806d2c0070611c06b0401445d022ec08c8082b426618338186ef31e7ef8e0bd0273227a809e086e446e521b990d700d73035e01b441b1e0e1a06d70251d16e7309e0dbc8dbe46dfa1ae01ae60d760368836ac0d900e1b22d822e2e613c1005173c8b9f463b230bc0bf809c602720fb397ef8cbed42c6131b0bfaedffc3015a17a413b61cbc42f8017d817d60bee301aa1160117408bb0415a1058c07809474368a1b490d700d73038b036681c1c52e2060f21210169c864c05b902d3d16fc603342388826d08008b9e463b231380c2807e2463fa3ff81acc8d67435a21ff8198e0cca033303fec19cc068606af01a6419960ffa050b2286918de881743fe02f3c0a200a1f07fb812310fbc8fbe43fd010980fcc8ff203f022c590fd08fef07eb21fd81fb48fea07ef23f9c992a07f007dfa1fb8165607ec07dda1fa80fc88fcf07e723f2c0fd28fc707eba3f181fb68fba47efa2bda64e431dd09480b7326a8a2df80b821089c06709f649ae04668200a116011742db14415a11e811e4041621070401463bb80390d7006d106d7837380e306016064bafe6416e409f6445d022ec08c8082b44a3a279d08ec35060dcd0c774320017049aa28b7304a3ad459a67734fe1b1c0daa037201c30abf4471442321800d0da48d7306e7b19fa613a251daf924d3f46d9a1af00dd2c67e1ade8d72435d21ae01ae60d7606c701b900e2c0dcf06d30fd90bfda47144232319f85cf22e7d18ee8c2f02f48307913b61cbc43200193008cc85f0187da1160117605d845bf0251d189c04a41556a43e1faed7f391ade8d72435c035cc0dc80dcf02782119027c57ef809e286e446e521b990d700d73035e01b441b9c0d8f070d036b8984e84f845b993e085cfa30bc0bd21cbc45f5827c91b9c8dcf435c035cc1b1c0daa038601c580da40c1e45b94c278200a2e7d18ee8fff0617813101314098b072b01d181dd40ef603be21df81dfc078205db97b1113f409fb027f03b791db6d0420777acad0164c10325e70125181aec04f846df822ec09cc85fc1e82a16a81de6cb5f02352229c128e86d1435c01b900e1807160278b5f402e743ffcbe0c84fc04fd17dbd1cac0746077503bd80ef88efe03c152ea85cfa31dd1ffe5f2a45df81818181c06080324819281cfc0eb705d9817701f668f2e43c62b3b509800d76035d036fc1c54477e4b5f97d001f2c8b260f60852c91b1c8d8f435c035cc0da20dce06e517d15151e054a04f921384278d7cf83d8e84fa429604080866430bc0adc181215140a6e1d0417cc10d700d8e0372157e809e28947427081b493e908d731b9f06d106e70251d3e9088a70270d02e87ff97c851cec0eae07bf03ead0fb05475282107c887ff97c680f80504207ff969d111161f260802deb82d9481005173edf0e4553815501eb607c62a3ea15ba85654108b5a80f5e03e603c991e1e84c027fed291af6217bf8be008c0a039f03adaf41d79510bf97bf61f5d7ad60802defa44155ec185cfa31dd1ffe5ed245df830380c10064a073f03ecd0cc05042029003e59a82a07a96f7182c98bd80088b028117b79231240961536054e05930222cbdac0401696ba1b211aec0dbf06f98273d868c403a1ae48d7306e78c7a9c6243ffcbd98073c0330141080a41761e080286602821014800c045d5647372209ed6a41dfa995c20a809400eb7bd6f0401454d151251aec06ba06df837cc6237074a105450422d6a0ea687ff839d81d5c0fab43ec17a9d0e74075603bd01ef81efc07d607d79410aec4c1001bd3a881603a203bac1dfe5042077736c20bca43afa173cde9542eb03e2cbd2e50421f2f056e0f1ad46b820037a31101e0409039a141080e6c86602ec9ddfc85cf37a091756075907c317a0c0ed4d0422d8407caa8215e52af3ea15b8a4c850424300de55820021251bcc6840a046b811b01d3e0807040581d49bca8de6e0743216c8925d694e0a4009bb2f34a331c0d4276f60cd40ce62e1c0a6e91236897310ed5e60454f81982ed1579600f7454fa6021a24381376066002905d4caf2b1794aecd572f6d6a4c39af28d7942f27c15bad6a41982ec9c1982ef5c128ade4419801ffe5e43446b03a7c0eac0eaf43ad141080ea4db0814ec5e108200a3ffcbc6a882a02500392c1d160758475b941081d4cdb080743a1482ef5c31ddbc62864911d15e10af1621de81efc50422ec9dd9587ff97841bc468eeb077bb41081ddcdb0802900ebeaf0c378710e683321039b36c200a40393abc345042b869056e2ec9dd9a87ff83ed80f80529842b71764c0ed2888bb8c30fff2f02977ed0e880eeb077ba3beca0840eee6d841764c75f410011ffe080f039a039dd1cf650422ec9949a5b610393abbf28e9fbbd70fff2efa377b1bbd68b5f1d5f0fff2ef5a3a681d5e875a075d14108b62e526407ff97711153e075007ad01ef81efe87c207c501300bb92856e2eeca2c5c61fc0eca650e02919889577290b500b561488a3b29970218fe250e0aaec5066cb5f054b030ac0f0c94b20f230b1a506107ba459301408111630e978f70fff282117688bb608eb707d9a3e59bb745c522e430ed68593176cc1f4e85ae24f4a16303e9f766e0b540b5f1a66c9e987ff976ac1d4c07c943e45d9c87ff976980eb00fab2ec9dd99aed221282e11d764cbb2b76661ffe075103e023e1c1eecdd93b8895d9394ad5023b5cd5c52b8b50fff2e291694db8b570f60fb05c600f910fff048701480bb10873a03bd03df81f5687d603ec172943e4445b01ffe5d82477583bddb8463bba1ffe5d5707db039dc0f6807c003e4a26ecbab48bfe0edea1a851a8c8d4743522331c0ccc0cce0334033980d0c0d1b06af033bc0d680d0b0667844f8bab884312d29a16a00a045d5d429083cfdb9921ea2b96573be80b4dd599fd35c3742d40222ed3a426ecba988731039a01d000e6c84c005930140811160b5f78f70b9f463bb74e50bc206220623819200f98dd3d44b994284ba7007d06d3b2c6c588dc1300164c088b2e5a443082605d3082d4172ed0d4286a442d60331c0cd05c893b775cf22d8c953e90b505c376e5da17f0a82a06a146a32351d0d488cc70333033380cd00ce603430346c1abc0cef035a0342c199e113e2e8a8140ae89c148416be3d2eb9e60f4b479d373d593e604312e7b03c9975a889af0535035d8139e8e3e036f240200d700a9e43750375c0a5005041a702767559c88c560477818e10a10246eb99a31daa3b805ac1f1f088bb9df0f5b07af22d7ed37c31d91ffe5cbd2e1bb72ed0bf80bfe0350a35191a8e86a4466381998199c0668067301a181a360d5e06b5833bc0d680d0b0667844f893d60f3f67f4b73240f50c88246bb173301e56d29521210fff24f4155983e74100109288c7669aa229cc0a6205300ecea31fd126e84180313509b87ff8770c7bfc76f6e1bc1001173c8551055303de98df61e921ffe0b5f1f6d0c7747ff812d8b9588c8f2e110fb687ff972910e74075607b301ef81f568b5faa0b0fff2d29a16a0b93e8b5f0f690fff2e4e21300757c3ffcb9328b5f1ecf0fff0260039dc1efe07694330172280f508a3a079fb70dda6a88a5f1d6135184795d263e4414336c19cc0ccf92e70fff0487171e0b8fe8c0a03eb171187d943ffcb8e88e67074f03d5c1efe87c2b8b50fff07d781f70b88c1f6a18ee8fff2e34171850c920e7b03ad03dac1f6685b22e2021982e1ac31dd1ffe0c8e03a003ae80f705c5a1f6d5c5d439d01d581ecd70f20b63694e1b1cd4533df15c5442d917110b8905a5343df5c4183b403b2ee114c850b86c5c452e2497130b89770e6088c3b2ab8884043aa0b04461dad04a20727a16cad29c11183b6439ac0ea207c6b87f07d8b87946f893d3548542d90ecb82d8876987ff83ab8b5f23eae1fff4b660b516b520a4170b6088c3a1e0b196bda1ffe07c947bb03e580f900ea603e65b808330141087a7635df2e0fb70980f996f1e173edc2142f08222c16bf694eb6300b5fa9f50fff07db01ed00f805298444597045b4e886a146638357880848fff13718f3f82810222cb4e8dc022e0221aa10d548cc7033301ac00c748c7359cec042a021325f2dfcc3ffc152e3ac246d3235d80e220c2b1e2c8eb50795c3ffcb7dc8d6646638357826be1dc203d426b3491048d76b7a1040047ff96f311abc8cc7033b01a24a532dbdf429081ea111ee0c5e1eaba9b9cf8e43ffcb7a28d7606df81c448df43c5903d42273d75a808f7062f0267c7ef23cae1ffe22ac47ff927a0699c1f3a18ec863a4639a673ca54c39fad94d6de81eec0f9607af01f201dde07362dc0213f013f409fb027f01508150c0a76053d829fc1e4c8f0f42600fb39b6ec85c602e5016481f1cceb8420036e8978468521245d23ce91e96bc62423d06799e1ec2e7977808431079d2ef8077d08d76071f01c900b580f8f5371a35791abe8cc7066501a100d12069a069b81a841acc0d0e02ca030980bb09b02062712f5839e88f4b4f03a29a818ac8a82a9f4db76458b816481f1cd023b6213971427f02c7c8892fe5e0b505b73682107aeada4a13f013f409fb027f01508150c0a76053f96d90b6ca3b6b07af01f2adb1cedac7bb4edac3a94100109803b6b077781cd81e4c8f0f675c36d2c0b581dbb6da72f08d0a4248ba479d23d2d78c4a6e3447b8212de73c3ce965fc84313cc7054c1de0cbe6ad9501d481eec0f5e077781f280e6c5b2b4487013000a4005021abe240211c768e3e439021ae01aec0d7b06c701ae80da816bf09e20faa46d060f26484416c407c74198275c422fddb5c10051ffe0826041381cf1b636d04205af8e6ead8f22c98a08439baa0840e6e4445da11a82116b5073743dd916bf5216b4a6c92e4593013008e023ece42d50eaa83300c818b60a84a0075b83a99b60c0e8742d90222ad29d6b5ed6a56bf81cdc0f9603e601f20aa0adad79d715ae62d7616bdd1f5c07d803b4216caa82d010cb4de5aef476b225fc11140b262d2dda6baa7c3694d11141db209440e7e03a10393d0b64088ab43d49dd2d6b96b5818eeda6f2d6d154150c9204c004459696c0a056b3e18ee8c8f0445da2082d45ad38251039f81117694e0a400c7342d608920eddc2e7d18eeda786d3e230380c1006490325141081f2c8b262d35a44f80a4038c4427a07b04b5168a8f1a6735448aa222b63035421aa51aac8cc706650333819fe0684035b0347cb54a07a958f5237391b9e86b806b9836381ae47ade09288b9e4cf3aca08140c5a95425202dcc126e96e0649c214c0a5b08b7e05f50a9e1556caa091aec06ba2d46236390d7006d106e70a9f84a3c52c83c6525180b9c8b9b58f502dcc0f52bc6942d503e9d0b8409474368a1ae01b1c18fc0f195a7943ec1410aa82d410ad3b54a610add69d2aa0ada530f990fff07d983ed81f565a1e0f930fff03da23db81ee75f221dacc93e028101e31b4ba86ce46cfa1ae01aec06c80235211a5264c08a76a0f092758f38926851b96960148c3b5a121c052103d0a1ea5a82b4c22173e8c7747ff968790c3c062206230311c0c48064803a001d081d74075e03c001ee01f140fb702ed02ee81f6cda20427f01980b4648b1702c801f41b44484b6054b825fc8dec1db2b45a84b6054b825fcb4461db2b44407d06d122153015364b0403b6225cc16371b460b71124616371bdaa1424b060ed90b260260443087ff95edcb42c8a47039903a6c1eced46ea66f0fff2d08a1d041d76546b0fb50fff2d0621cf81d6c547c1f65066007ff81408b25289fa04fd8150814ec0a7b053f967d80e78075803da03c591e56d7ca46bb01b201b4c3ac21cc5a3f98200b6504b3a8844a044b0225c09420e5b43962233d7ef004c006c72363d0d9086c9435c035cc1aec06bc06e70387c0e300dca06f989af50e1c3c5902bc22bc9151605482caa35f3c5cdd6538098004015e3da235811b60e4b074581d40093c0748474721d51af663f780743b66ac4d7a8d76036401ba01bcc0e17070d811a908d28b9b444d011600b180c776ccd899d417148a9e432e027680e9489f26cd1026bc74bc14840e948e976cb7011a908d2889a022c01630173ed9970755b666d1aec0df30388d422863ba386c1c7c3c5721590494447b816a818bc598246bb0386c21588b9b45b582df8b2b68acf02b4093ed0ccc0cef033d019f0096052da126f0df303888f16415e4857842ab015903e388cc70673034ac0d3c0d5e048da9b8d0c708471030e018985fb02bfe1b1c86c84364a1ae01aec06bc070f837cc0e1c3c5902bc22e6d0ac80b7e25af83aad11ee05aa062f07c710b428cc7034e23578199406a23b850b9f44f92138009b204f145ed0bc7863ba1d38127c064603c823c2daf9484c006bb150d90d903c5958cd94b282bd164f51ccc074e92b504c02c9d0d24e84f4100508940896044b8396d0e58a29546c72363d0d9086b806b9835d81b9c0e1f06e5036fdc0d410051ffe58f2422502258112e04a1039e22068103e58f5454b815300a9058ff4467a2e7d1b1c8d8f436421b250d700d7306bb01af00dec0e1f06db037281b7e0df303870f1640b9c8af242bc3618415740b06056da279817ed2502119e8d8f4364a35cc0d780dca071701c380b9ca4c20e5908cf4364235dabfa43ffcaf8a586f075781d601dee07b407bf95f291aec06c806d316240932e0fff03e73637c0ed2c662a55905201d6116350b1ae85fc07ff96324b1541ea21ffe49d420cc87d2889f219d919de86784663819980cd006a806a3035a83b7b5f461ffe589203e9216a8699a8bfe0edea1a850d448d4646a3a1a91198e0cca0333033380cd00ce6068d81a401a5606ac06af035ac0d380cef035a034d8199e529942ca589f85cfb4b5da8f68d6f46bd215780d700d7b036f01be00e2551e2080088f7062f15084123685a0431c22cfda67e882f058782ad8161cc23e1ffe542993350fff051b82a5c0a420a462bdd23cfd0f5087696c39217f017fc1dbd4350a3519198e0666068d835ac19de06b4089f15085886a05aa03e931980a8520f2b6a158f1687ff9276c93a81f4a0802d7d3446b0236c08dc093f074581d4010360410049d01278b0b849360ea90b9f6468235d81be6071192b1057a02601613520108e3b438f21ae01ae60d8606c70362c08d484694457afde045f4be30b094058cb00f0400424a2180817f40bfe0edea1a850d448d4646a3a331c199406660667033980cfc0686068d835781ad606800345033bc0d680d0b2c10229180a420e8743a523a5d227c443529aa2151118d405292330024dda84088f205052ab1863b231ddafe88d76036201b180d900e1b071f042b108d4846945cda2dc8115e88be464bb5ecc195605c10743a31fd1d5685aa0ef7874a9f9b15f841d0e913e280f0f67d0d528d564665033380d6c0d1f2bfba14840e94c9ae1d2f57f446bb038fabf5c2e7d1b7e0df303888f1640af08af244e7a1579e2d431dd1c3610ac45cda2dc8192e8cab02e083aad0b547b6e092292494367236791b3e86b806b9835d81b140d870364022bd08d2d7b3117d57c82a373c7b82c630e486538c1e85cfa31dd185e065c05f90c2e835d57bc8dda8c77874d03b9c1eb554161ffe0e4b0398839dda13c546e1930111250bf94cd21be60711aa070fff2a8281ed24efc3ffc162e57b245930758852354fd87ff956a509f809fa02a102a1814ec0a7b053f95428ab540b2607d9039dc0e780eaf077b81ed01efe0f2b478b216440f9cd5f0448703cfd1ffe566e454b8153015160548029081ea1ae4a8d6f46b921ae91af486b806b9835d81af60d8e0365036a80dbc06e4038201c841b340dcf0707038980e320e4706d3038f80e243c592ba9811991134045204539407c128e895b2bb415aa1173c8b9f426c9587c5e3c2e7d18ec8c774350a3519198e06660679033bc0d68106842388253d16d605b6063fa32ac192ead2b529e8275dfaf41160117608ba02320251d090804a42b62a2e7d131c099a05e3a17c0ae720c3705cf23ffc33ce86b44cf3219980b540d4603e921761189cfdd618ee8fff03260305c0c4c0c976b95a331c0cec2aad483422df816fe28930fa5068606b5872a90ca088df05b5895a8200b5bc11b1c8d8f436421ae01ae60d760368836bc1b9c06f6070f838ec1afc0dca070501c241c5c0dbf06f98f164ae0e88bb045d0251d1056d09d4266027a82734c67d08028b9f463ba138009b204d805e3a20ad157e045216cc2211915ded2e2060d02b6d192e847604a3a16f8170e48dc0b3104016b6c15b110da286d246d321ae01ae60d76036f01b901b9e07111e2c95b7408cc84520415a1362b5441005117404640415a1332b62c1005114e0466445d020ad099856cf055f011d842341af91afc8d7f435c035cc1aec0e1f06df0372c78b2100709cd040147ff8251d12b608bb02332226808a4082b426c159ecad4e99e642d501f4915ac0906021821b010d8286c2435c035cc1aec06de038801ba078b2500709f10b9e463bb5a0833ce864c03088309813ec85d846e72373d0dd085e4035c035cc1aec06ca0384038d80e20071e071395a2111dc05be03150f164192e8ad705fba18c222642e7d1b7e07111e2c82f1d1334139a18ec86a146a32331c0ccc0cf20677d672863b276f50d428d4646638199819e40cef035a041a108e2094f42db13cc935eb57581aec06c806d301b581b9606e806f3038bc1c7c3ac2ac6f0c774535026bcac9686402b28a22ec128e852c2afd2aa955a5a865a036f21ae00dd40dd72bcd0c774233227d97a328cb604ed48b98200a2e7d18ee8c2f064baae1114b406512afd0b660128e882b445d957d9090409f6436f230b90d700bf249f90c766b081588d0d428d464663819981ad60cef09e621005182e0626032822dac0b6c106844ad8251d0a59308e173cd61e04a3b58010bc84bae08028c774537022ec08cc84520415a136013ec84f844ed02a79196c3f43192f040145cf21ad10ccc0d460308830980bb085e42b000251d14dc08bb04fb2119909b0aafa18ee8c2f0296157e9554a8651183d040142960229c5b30b3ba08028a6e045d8119908a42d4d73cd0b9e47ff81da5148c321344bf035d81b4c0db2079fb56d4ab7a07d26aeb1575c0f508c5e2aea235990d688cc70333035781a8c4c0f18df52b9a9930d7a64e04668863b2317827988494460b81898ab768c6f46638357d0cec0cf6034d033280d6c065042ca016d8126e847c05bf812c10b1494124a1e3c59aad70fff069d0357818de863a462f0b578200a17f08cd046fe0493a249911d409474475829b812cc4dda1fff569e1ffe55a645930f6787ff95428164c0fb2073b81cf01d5e0ef703da03dfc0b22066003e73544446080c7647ff90169aa8885fc0edea1a851a8c85020663819981a360d5e06b5833bcaacc076944bf029182798849447ff8305c0a5406260328230ac0b6c0f2b449baeb5112b60d7606d30251d11d40927436721b410d7006bc06b78387c0dc1265a6426c6fe2334035d81b4cd93618ec8fff089f030ac1e56d55e02a2214a89e6431d91ffe443503d421484910489af04e7a35d80dbc8e3e035c01ba81bae05041a702315827988c7747ff819300c4c0c97431c218c80b541f4a0800849445cf231d952ca1f4f28118d339659286a84354a3559198e0cca0667019a40d080d5b068701ad81a3e5514489f016a8aa2a8a73221a872b4aa2e5508463faa1f10c4c05b60637a2859126e8c5f56710245c0838095f05f5017d00854205e18ec863c55514ba90a890fff29698769830151d586b321ad1198e06660354035183b7ad33a1ffe0b260fb50c7646870359dfc3d53e9a8ea1f2278b25336457922a587a908abf53af092743673514e37f553e1a9243d7a0cc054c7458b82c9845ea04c02a6fa2a3c0a94054c054d8198820108e3b438f238f90d700d7306bb01b780dc8071606e781ae81856f98aa9b80766452354b58487152d50a420f3a47a5b50540b240f8e680f0d339a04634ee035421aa51aac8cc70665033381acd403e124ed2dd124d54914487152480a4054b407c7213000a04313825d085afc7ef836831f6724020a82a52dc42908f4b894e5291826001408a94885fc2a0a83d2d0a4252dc4804238ed1c7c86b806bb01b780d74071193d93ece5fbe263f82d7e3f902811844f87ef8d49a4f402ab2a96e32d7c0a420469479d23d2da5f24fee1e4d0c2ba8d3548d454b825fca8da1d9aa66e0766452314b7108880502249f0495190941005173e8fff0553815501eb60f7e03e021301e52c1edaa2542bc9a5ae901b0df10bc744e7a2fd82bc431dd16cc0b67026002c98a83cd454172f0a97054d0f556a24c3dc81f5f512aa8c68f5b07bf0f468111604c0a15354480445d45c86d3235d80d7407111e2cbad3863bb514516cc0b672062951487fd0d41e4386288e1e2cc2c998e154cdd152e0a9a0832a36991aec0b2661dd04c0a66f054e641b0c7744a3024f80c8c079044ff0cafc09800b260785b50d978b28e1f438921ae01af60d8e06bd14b2aa15a35bd1ae4c668435c035cc0a98070c070b02e6da8522e2a296490b7a66d0b9f46b7a35e90d700d7b037c01c4988f4f16588f510d69aa428a954f2145211160b260281124e10e188e1b435c035d81adf4cda0928d3a242d4018083b7a8bfa05ff016a818d60c6a0350a1a891a8c8d474663833280ccc0cce067301a181a360d6b034001a2819de06b40685844f8a78053dc4477811e811e404890974824dda7bc3d9e02a22286c142c53e3026014f9d0f98888ba6f153e468562222e33ad4cdc79d42e7d177e0f9e47cb31be24a8429cc0a524bf20800d3d44539828a90a2caa9d04d5a212c2464100109288c7642a2214c40a600c7f449bb4f2108e2048c56b6bdbd820021251140c220b44d5a212c091884a6a6ad0a5f0281076f517fc0c6a0350a1a891a8c8d474663833280ccc0cce068d81a2819de0d0b02a231980140c1095426001e841e8c53a54445942a699bc125111e44719126f0400424a276f517fc06a14351235191a8e86a44663833280ccc0cce03340339819e40d1b0356035781ad6068a067781ad01a160ccf089f14da508f408f2040ba24dda6fe054469aa0295a99fc31d914e6053102890674118fe8c9b0c710b9f463ba17840c440c460623818900bb40bba0320819101f5487cc42d602c9a17c4100109288c76448f2246d105e0817442594d5514e605310298031fd126e847102530281844168634030c0650895fa125118ec9dbd4350a1a891a8c8cc706650199819cc0d1b06af01a2819de06b402a2240600a520c7f4edb09379373091b863b231fd0c500c5a0c710d8f483ead989eca84ba4eff4222df9bc1005a65c2e7e08028b9f4445840c91aec06ba06df837cc0e22f1ca08028b9f47ff8131013140e5603a303ba81dec077c477f01e08a62885fc282103bbd16be52ea454b02a5c65682296484e04e6a97608c2c0cc050420777b4bb9a5ded2ea429081dc10ee4858c1a771408c699c86a84354a3559198e0cca0667035980d6c0d1f221a8ca087e48c4ca7e1086a84354a3559198e0cca066701ad81a3e328223ed3d7fa5c70ebf452352eaa82102d7c777d4b9515360662033094109f25c1300629d4a46926c1de2173e8c774617819480bd8307a45b610061d4c0502a5230471129f04460ed308f249ff046a4234a732564ed050a1ffe090e2958a2c5c0b2207ce5f9b0222812fc4101028114b04a588c6fa695caa6887ff81ea1827c3cfe09288fff0252024dda57407a842984721928321b390da086b8035e035bc1c3e06e01e2cbf1aa94f02918088c2f380281011a908d2d2a60493a249982da4ef60d9c86d0435c01af01ade0e1f037d0f1660a1519891b4c8d76035d0a6024cc444fa8ee43ffca0841f26641aa6420a54062639b90ebf4222509aa8e3a10c4a3ae528947ab81eb0a08451da0f5d0400433014a09102c0eeb28211476877742e79a4f885d607c594108a3b43e5e173cd27645d583e18a08451da0f95088b285614990a4d2526a2937b49b47bbd4108a4d83e3a0b24d12e0b70059268d7057aa4cd040042049410839b5498509fd47a60800840a2821075284dd949651cce07ba4222018041d948b5668db0b9e45cfb41080e6c0752022205afd0ecc8d6f46b921ae91af48520035c035cc1aec0d7b037881c300db00dcf06d3038f87aa6871202c602328a40e3ece42d50fdf1a42289fa02a1029d814f60f2663be03d2d1e74bf64290da35991ace8cc70665035781ad606a0030a147a8620606110613017610bc80c4e05e3afd7509b204a4153b89f6a063a35ad0d6c8cc70665019d819ce50af42e0829be8034fcd8699cb4ee03542331c1acc2ab263be03d2da02e3cea17fc1dbd4350a35191a8e86a4466381998199c06680673019f80d0c0d1b06b5833bc0d680d0b0667844f8a3b80f8f68f60aac91e1ed16f68b68f3a853d9031c79d4189a3a842c7862243dd14edea1a851a8c86a44663819980cd00cdb06778333dea5416a8676e247e164c30ed48c4bd5383bb1410995a4d339a03c058c14b2879240d5086a9638b0331c19940cff06ad833f80d2d2666a3848776282103bbd164cf7ce0800d1bc440b03baca08446fc1ddd040045cf342a8a15808bf28cc215400aa207c403dd219800c025199429002d58a33a89fa03c8a1e199fe20f77479ba16380ae28d2646952331c199c0d6603588a03c31d4c3f90f0c858e1d7c0f77a2e48eca8330141080f94073603a903e5c0f5c514a1559213d075f43bbe6856a14801376058c0787a3ce9a2ca85fc05ff076f575a886a146a32351d1aec0cc70333033381bcc0e3e033f01a181a360d6b067781ad01a16113e28b6815118e5142be18ec8a5e0539910d42d649cad06558465937442e7d7d9cb4ce5a771408c7ef886a84354a3559198e0cca066701a301acc06b6068f9453114bc44351f8aa3d2d1aec09af1d6a2fe7553ec15110a54961a173e89fa02a1029d814f60a7f07932eef91e1ebafa079d342b5a1903ece5fbe216a897da858c286e144b88fb68d6f46bd21ae01af606de03890b160274543a8a20a8d6646b3a1ad1198e0cca033301a181abc0d6b035001ab819960614020021005173c86110613017610bc80c4e0637a317da2168d76035d036fc7f78898e0266028691056847271eb0da6070d8ebd98ea0310302523f5d863b231dda1f08d7606f30185018fe864c064ba29bc153c861102963af6835d036fc1c1e0711030a031d918ee8c7f43260325d173c861106130d4123c6c2e7d1c76871e471f21ae01ae60d7606c701b781b9e06ba038891e7826871ea618ec86a146a32331c0ccc0d5e06b581ad0818e8d76035d036fc75a88614063fa19300c4c0c6f43088315a3dc431d90bf81dbd5d6a21a851a8c8d4746bb0331c0ccc0cce070d838f80cfc068606af035ac0d680d0b2857a32ac7e7c0c7f47c7afdf0ef7c31d959ba31dea1161d9a153e50421eed056ea14f040168520b9f8200a2e7d8df88aa702aa0aab8933413f8163c09738d7f057a92b504cc0455b64c8238bdbd85cf3422d1756077e07c303edc548ed04202fe01f2993d4bad446bb036988cd11bfe0800d083440b013041dd6078018849410877754138a0f48a9f03bb0ebe862120f7743dd2163988641005173ed06944c50262c0bbc128f46dfa1b811aec06bc03680249d11d410161546229be820d4158548e85fc1d6a235d80d900da606d9037180dd00de6070b8386c0e340e3e177f9177490f6cfe79ff7040145cfa2a9c0aa8081e282103dd9555cf286173e8c7742f0817880c440c460623818900e800f8a02ed02eea350c15ba7f341005173e898a04c581044251e86de437021ae00d7806cc0368837380da004f858db289f81176121a555c744647e0c71446bb037291b7e0d7304e52363c0de4046644f78a9e833c2fcd90cd00d6a24ef04a811dd06a146a32331c0ccc06a8035a049dda674d3390d5086a946ab2331c19940cce035081ad81a3e0b9e461308f910bb0852a0627bd9e84eb84e6824a316c112b608bb049ba25ad08e208ef091908ca633f10085a2f4be6854f214b0128e88bb27f42119908a404ee2092a49d02744164868a01ec16f271d06045d82e6d0b9c85c19be3051e59d52cde28130a6e4d1d040045cf23ffc0cc0060127db213040984098604c381ca00e540e8b077303b9c1dd6077a077ba3be81df60eff03c0013009f8a0ebe429002d580a040eda5869a153066a64be62311090e27e002c68942613b0910104fc04fd029fc0888076e476d229182950cbe602d445c985cf231d91ffe4f97430f030f8187e0c7e073f81d040eb80ebb03c083dc81f160faf03ee01f699f360ed744bf93e7476d685a827c2a848827f02c7e5094148016ac358a02603ece87ff93e0d1814073e075b01df80f6c0f8603eb03edc1f64cf8a275c876a84bf822fc76d685a81423328708b8f1c0a1ffe4eb9275e13afc9d84cf7b425013ae03ac431dd1ffe4ef445b302d9c0b680c96039d039d81dec0f7e07d5a3eb80fb00c860645825fc117e3b6b42d4016a40fa28b1a277f83e6d0a040b9f6796227e81e54878a4222029188bce05cc4547815289e808d6f46b921ae01ae606ce036f037a80e080e3606f7038381c7409264240812009e848bb20889314ee45ec319c15b42d2a0802a8334367236790da086b806b981af01b9c0e1f038c037281c5c06e01696926595b303f990415a22ea0cb4fcd8148c34ce435421aa51aac8cc706650333808880d66035b0347c8bce2ec942e62152847144f044367236790da086b806b981af01ade06c003710387c1b940e2e03700b4b49e0e403f6091310d479f413d009d446260f150926424083d3d1e7cc4358e43059205cba1c311c3686b806bb035bc1b3e2abb1419a2a5993a43ffc9d700fb307db039dc0e78077c03da01f009d6c3b6b44bf016a00b5207d2428101110148c2284179c10fd10d9c8d9e46cfa1ae01ae60d76036881b881b56070007ff88ab1185e13c44593b3b2808cc88bb24f22251d0a94999e080288a6045501150105684e904a3a29b96ab43ffc0ed287689d710fff07b313ae07b3c3ffc0eac4eb81d5f08bf8df34a5642604eb5827f4711863bb39f5148e052605270293c0e620e66074d01d381dd40f5b07b703dcc1276093e0643819180ec885b018b5822fc72e285a903d921110173ece7f42a602c688c8c89fa03c823c2d5aac4e8446b7a35c91af486b806b9835ec0dbc06e406e781c485a62899a133204f18200aa0cd10568d9e483ead1d8523118fd67942e7d18eecbd2427e027e809fc0542053b029ec14fe4e5f2727a17840bc4062206230311c0c48074003a101d780f7005da05dd01db172e28f1b4222016a0148d1a82173e8c7745df817800c0c0c0e0304039f81d6e0bb302ee03b5972e2844402d40291970cc1005173e8c7766f722a9c0aa80aab073581d440f580bb605dd83b2d76d687924787216a0148c044422872b6c094c44a6026fb138590b700b7205b981ef1192e8a6f02e081e719c384e28113f2251d117608fe294d06d14369236990d700d7306bb01b381c1c2a8558db22d29133ef7ba0d12868a4663833281ad60d677e7d0c774617817310b8205c2064ba2968153c8a6a07a5337dc128e86d1435c01b380dbc0704038a0249d0b308604046f8312809d0879c44c7028690d0c8cc703448359a53ec229ded4c38ed0e4086b806bd81b3a531c31dd16e40b7324414a5826f1937949bce4777072703a1a6dc422380e4d36e20e520e8a9b710401446d811b811bc081b020803a1d0e908e8e5c202e5c596f28a460367236791b3e85a902c901ae01ae60d760755a1bd80e0c0e3b0723037ac1c14072206f3040209b7e8a8a0b59217045127197218ee8a9e45378325d16e4253d056385998200a2e7d9b52898a072b02edc0bbc0ebf5f6722918088805a90947aaa15959c3bce08028b9f66c9a1128112c08970727a396d0e588a460222011991b1c8d8f436421ae01ae60d7606e70387c1b940dbf5dbd3ece66bfa10c4088816bf43b0a7b7d65908d72435d22c5c11940d7306bb0373c1c7c1008242fa2a2c09c4c67e8e040ec703b0a1d813dbecbec42a602a2c0a9005211e42aebe80ec48b1a076732fb598bc4c6c26b02331919968ccf4663819980cd00d5e06b581ad00d483f424943cc4e863b330fd15be057026a9a1a851a8c8cc70333035ac0d684c12260bcd0285cf3303e69f417310e188e1a438721ae01ae606bc0368836bc1b9406c9269f8251d114e364c42332401c13dd320a98541006173c8b9f6681231580c5c05d842f2134b116e40b8b1b3da18441976cc794723a13641ae60710178f0b9f6685a35bd1ae486ba46bd21ae01ae60d7606bd836a80e180dcf06d301c480b988bc745bf017040b8404d91b3da251d0c2209f6432601290114e095a422c0b6c511be0510142d4d01470fa1c450d700d7606c7036a80e180da6984f269797ab04004200a1251173c8b9f463b231dd18ac062e062d017610bc80c1605e3a13640c224c7926410173116fc05c102e10d9ed0c980c7f46b32359d198e0cca06a501a280bd0898e02650205d108e084b02120212810568fbe4513ab6c508a4050602520251d0da286d2435c035cc0dbc06e406cd0383809ccc714424202fb80ca40b4e43ef21f810fc487e647ff01fa10ffc0fd647fd83f691ff40fde43fe03fdc0ff40ff207f781fd81fd40fe703f801fb80fd807ea07e7932541f7e8b2b07dda1f911f960fce47e381fa51f8c0fd747dd23f6d129c0fdf43f0a1fc91fec07f447f983fad0ff03fba092887f147f301fd11fbe0feb47ed83fb91fae07f843f483fcd1f9c0ff607e501f851f8e094e07e30fba8200a1c311c3486b806b981b441b9c0dab1fd209f685b902dcc1716367b465da391d1c948d73035e01b480dd20947445d89f68200a38ed0e3c8e3e439021ae01ae60d7606bd836381b54070c036c01aea617c10050d0c8d0e4687a331c199406660350835981abe0d6e2063a35d80d740711261c82e79173e8c766609031bd18ac062e062d0176118fe85e4032602f1d6cf686168f674c3c46bb038fa611410050d744c22471da1c790e4086b806b9835ec1b1c0daa038601b600da84c2745b982e2c128e88bb04b5b1f38233410050b9885c204a3a229cb7bc31d9982286a146a32331c0ccc0d5e06b581ad098240c6f462b0316818fe864c0308c7b39f708c7685cf33039189c4bae186c0c7643088185097f88d264693a34a9198e0cca0667035980d6c06b1063fa31bd0c980c568f67040045cf230980bb08aae02b9215980b1008174265028690bd0841a035324928848d2d7cc7e52f98163448660f280497c3b747972151e054a0331040211c76871e471f2fde80d700d7306bb01b780dc8071606e781ae9ca2431780800bd9516b70817a5cf039381d0c076c072783b1c1dac0ebf074383b2c94b03ece4f6fa2c687f2e4ba307672fcd80a044ba82503228dc790a87625a6721aa10d528d56466383328199c0d66035b0347c886a0c2b209125afd0d748d762063a14a91f2440211c7c8d76035d05afdfddc1648627005020b5f8da3dfc14100596ee4b58420a020a811ac08db02370392c1d360eb703af02c680b603f9725bca16480ea8b4ce435421aa5198e0cca05230e1010888050203508352e314c31dd0d9c8d9f4830a1ae01aec05c1071d9f1a85230111238841005104c0827022502258112e0e7e03a102e7d0a040a460222011991b1c8d8f436421ae01ae60d7606e70387c1b940dbf0615aee0863ba36390d9286b8035e038ec0e1cf16296324b1f25a912ca11d3e07ac96a30b1a8893040145cfb2ca10aa80aab05e303e1c103c041205db02eec8e223b6b42d411439148c0c2f02810111094c04a620819235d81b3e0db706dd836fc1c542a85513f224990c0806d44240813a11af609ba44cf21c805b60154c3cb90b1a252ba16a008028b9f45231196d13140efe21510b9f42f0817880b600444045fc43085cfa31dd162e4a072581217840bc4062206230311c0c480eba03dc0176817743f971cb8a16a008880a46028146a182a602a6e350d2bb095c8854c0804217281c7687205f6721ae01af605a9036701b5095de840145cfa2a9c15560bb6918945e54779a111113f42e7d177e05e003ad03dac7f2e397142d4465ba57021dd00f5805b08cb7040145cfb2b250988098a074502edc0bbc3f971cb8a16a00b520ef3452301408088809ca5542a1b811aec06bc06d301b4113f41005173eca594553815501556041205db02eec94b485a82287216480f78b4ce55b181aa10d528cc70665035980d6c0a4602810111094c04a622546213d0954086d14369236990d700d7306bb01b381b742a854493212044dd430bc44fc86ce46cf21b410d700d73035e01b700e0c0e0a0370038ac0c0809cf44dd21204169c8b4b45c5c59b83c921e71147c0f0e65372297814d40a6e053783d2994fa86ce435c01b4454d5233218ec8c774493289f911de0da6436a235d81af62a8543900267c192e851643261420863ba2a790a500a5a1f9f05ac9192e8d7603902367c1af606d444fd06f1652f0de683862386d0d700d7603688367d13f416c1f675196d0b5008bf72e30752039b01d991f2c0ea6077783dd80f980f5e073701eb812fe4a36427f128ec25384a42117a922dd0b51287e162e4713421882918548ea2f502d448b78804238f91aec06ba0a453ed682811288c944e854c0804238ed1c7c8720435c035d81af606ce035d01b505576f856148c48b442d401111883c2c5c943285a8250e02918548eaac17aa710085f6b2ab0471f411107d5410080787afaa16c78de4e0b51196694140c6e46af21ac1271a8cc70333010da2f1416a016ac465b1daf465a0e6d0601237c8e5c50b50465b0f6fb21dc7aa6b2c806bb0fe081d9cb4ce435421aa5198e0cca03508352e39241bc51bcc86b806bb035bc1c3e0dbf0b5fbf1a85afc6fca43dc87da4a80f9e82c89cf7862b04dc44b5cb53427c41005117408bb0415b26544a3c3ffc932e1f3a163c09738d7b0fff0523014840ed287a8479fa16a995043ffc937c07694281127188202250f1ea4a1be10df486b8035e01b440da0d9361ade86b8036710404124cc16d124f0d7b03893c5987ff81630699cb4ee1f9b01aa51aac8cca066701ad81a3e050224d6a14840f508f3f594123e485cfac3b91aec06c806d31266d1ade8d7a435c035ec0dbc06f803890f16409d08578457922f7d29d43ffc27888ab27e0ad366152f264e92dd264a13fce7160b7804764b610a9a9321315024c6ac3b91aec0da6758530ee46bb01b2092c2c95c46bd21ae01af606de037c01c48173ebc590579215e1139e8aba78b5113e42d5019d9198e0d5e031d231cd0c580c5b311d05aa088e0a58d6910bd3325610a96054b9258d1ade8d7a435c035ec0df007121e2c815705794c6751aec06c806d30100508d2b1dd4c6504695a84a632a4aaa251a49b42bc90af08aba4a754953454d31caa4a88c60d8de42a6d8e542e7d18ee8fff03030303c0c92064a07d9ac7a4928324fe1b9c8dcf435c035cc0da506221536d29a133c139a0b7111f61adea20804932249d824e8a9b82db0b9742a70b96a496a1d441eb6088b233aaf47d0a9c1264641b04461d0d0c77648122938149e074e0775024f80c8c04c0195f814086996854c1877235d80d8c06c8070b8386c4c6484694453124390d7006f802dc01570172e8aee5a609084c45f410051ade0e1f2482220ad78b20df6442d035ec0dc2273e1ade0e1f6251040145cfb23690988098a03a301038176e05b802ae0222c91e4854e054b82a683cbcc83663388d7606cb836fc18ee850204e521530148c05ce4386238690d700d7306fb837ec1c5c0af31b2ea889524ce065291b70b4712d708ee23e148d7246b013018de523550980d24e6272854e1906a35d80d74c46e18ee8e1b071f0fdf88564249d1b3c8d730705038dc0b328b3645b9062a8331040210b920e3b435c01c101c6c062a0b3106610331318782a61ca2863ba8bd2441522c9911a48b32021bece85230e878200a2e7d9126882a046d811b811bc0e8b0743b22341d4c85b2024921b391b3c86b806b981c181c3e0e0a058d9223818e6863a462b0892018940b3642af03aad49a22f1e91163ece6446122340b601d9a16367d3e163ef6da0add221208008b9e426102618130e0eeb24400ebe9f67216c8f0e41ae86236fc66148c52a208009edd173d044602d92a478300921e10b643c3e8df83c3e8cb44776427e027e809fc0a86053d829fc0c023ece45ab121a590cec8681daf076062e3aa47a4313218c90c2afff0ed52fff1d0d2fff0ec34817421882e7d0b2416bf42220232c11940ece46b7a35c90d748d7a476381ae01ae60d7606bd836a80dbc0dcf06d3038f80e24483e241da1790182c0aae05e3a13641396898e03b12313a3f342e79138e483790750b9e4613017617ec81d8a173e8c76463ba1790182c0aae05e3a2fac13ec8a8a0537029bc8b608947464ba2e2c0c98095a43b12237c7ec80c4e11f5213280c280c7f46b32331c0cd80d2606958b5ac2b9410010802aa470763816481d9c876263efa1790182c0aae062711fb88fb69cbc63f8a35d81b7e3fbc44c70133047d485e84415a35291a9686a644238331c1994066606630349c1a5c08174417810685b6815ca0e4839e442e0aba086b7a1ae90d700d76036f038f87f78898e02f4235290d4c8cc70333035981adcfd0a173cc7dc63d606baa3e6810058efc9ef806bb036c81c3639e442e0916c10b9888bb0233316b908a51eb6173c8c764308830980c2805d84350a3519198e066606af035ac0d680c7f43260189818de8c562063a35d81b7e47b3471db1ea50d7007165a5b0c77464bb1d410b820a6f134d070c8483082b86bb038f87ec84bae1c76871e439021ae01ae60d7b06c701b901b9e06d423ca21005173e9112426c82fac0998082b445d0c5b913ae119a08028b9f4e5e2a9f517ae04d8155f471882e0829bc08028b9f45e3afef117dc05f60874a1330169e8e4a4415a1af00dd24f1e0d7416bf8cd30a6a054f2507c128e88bb8e3f04448e054720232d91c681c9c0ec703b503b5c0cc006011f67216481d9c85021f9b0d3390d5086a946ab2331c19940cce034601a841acc0d4b035b0347c8e488d7606d3036c81bcc0e1b071f11d2d14f4063611f2231dd0c980c17064bb1c9432851ccc1d8cc740453b830ac0ec2c122453502328153cc71f4473473a02a2214a0153c8a6a06158761863b229787e2a8a66063fa305c7f34fc868e4e0c774613030ac0c2823e44dbd81d850c983d9e464ba14a09f2414f87e841d8a16d68f520d740dbf0b5fc01d8615c1228300c71c82e10241c8b5c173288920b567d9d465b1d0d05291e7509e75a250466834127d34683414044f3c1d480f5cf7aa163efe5e08028c77446d811b81d4c89274992a48ed725e86ce42d481ae01d568e3b78ad3ed68b9304c00c7f30ed967421b398cda1b420980ee6611ee4d1e0d74fc660c0310c61f2c85901f3d0c7746470323c8de0c6a6236007d0878da10018d8007d0428011b790a780a7e02a0849dd25ce06b446b5219980cd00ccb033c04471eead1b490b500520236a276f50d4286a44663819a052b8f4ae6bbe111c7c5546a55f93a17f03b7a86a143522c76d198e066806bb0336c199e06fc037f04470118e889a02ae10fba35911aec3b7a2c75088e3d7d8350a35190d488cc70333019a019b60cef0667c6a7829e029f80a821277497381ad11ad4866603340332c0cf0111c61c3059003e62fe5d10e445e125330f1b634ca2c5c8d38469a0fa1058e20bc07cc858dc43ea33ba15e8117e04014617910c1164c07cc43008c1090b520faa61fa28a100d9c8d9e436821ae01ae606bc0383037ac1c1406e0071581810139e84e84266114ec10568598421702e2c2d341f41117f10fa08028b9f4553815501efc0f8703de2f7bc7bb41ae00d780e1f0370465f8f73040186b7a35e90d700d7b036f01c4a32fc25d812f4251e20304732173ea53b0e6a04e8856d0b4ba32ca1806224c31dd8bca8a47029302938149e0e9a077381ed81edc0f72049d824f8190e064603300180408880a46231d917a80f60b04242d481ec925028de65297a35d811d696c615363f971cb8a16a40f64c5f642bd0d3390d5086a94663833280d420d4b230da1ae01ade2833436821af00dc1007608028b9f568e813c513cc882b44cd0119009000bc744dba4d686c3036380d9c06de037201c58506689264493ab4b41ae48d7a4240023ac1ae60d7b06c58373c0e3207122300a30ac0f20ad2b423202798785c2e7d08d484694457a22f909e2899a05e3a1364139ebf9913e507b042c90d9848bda8d6f435c0363808d488aa1e1704014415ab559c68c16e08b3aa3b243862b45070dd16a808883ed68bbd0cc67f0d06a146a331658352418062e4c95a44a1e43f45487236791b3e86d045b9823a84cb0941f06b9835d80d780451045388acd1b6c07220370253e852301409523caaed8b828d72435d263f90b8316d618eeaabb46b7a1ae931fc86b806bb0232c1b540da6071f110f064bc35cc1aec08ca036c042141b4c0e1b887b0b7205c588f15151425ae173e8c77460501818181e075a077d83dac0fb80bb302ee01908191516420af405b88a0b05cc42e102d18128e88ea0b330cc70333019a019b60cef0667c4ed83009149c1f3cb04242d483e9d088804014617829185e70228421fa21b391b3c8d9f436821ae01ae60d76035e01b441b5e06dc06ef81c180e380dab06db01bb81bd60e0a071b837981c3606e00715818108aa08b731ddd0251d11fc05c222ac0140809d089cf62ada259c14d626cc229e09ba84b5a2a79223ed41e08028a8f054d8172412d6846a5a83a20f8274514e5151e054a054d9151808d28b97425a0251d3e221e32171c45410274314ec0c54167211d408eb11520251d6a0e25ae10be2d3e08028422158f05cc42810170809d089cf44a3a23a88a580a9e44ad24949399204d814e50401429607c88133c84220b3905b82289314788888854c054d81648450831e687e90592155da35bd0d7486b806bb037e80e180da602c322e5d08a848861f4e85a91cb8a8e89edb42a7c0e680eeb07ad83df81f0e0f7b4300816a5f67513790bf845014300c4918200b13f10894044c0300c4b785cfa31dd89ec85e003248192a22241005173ec4ea4553815501eb60f7e2276018047bb44906270c1640250a15da0c0244e422732c60c3e4512901ebd11ae1ddebd7f0223314684632994008b4c58e18eec4492261a2d9c1cec075603bd03bd81ecc07be07bf01f581f5c0faf03ec01f450b98870c470da1ae01aec0d6f06f991314894c1f220b20298063f50401625a2112808980726039501cc81cd4073e03a0839cd894c0e6e42ae0164085ad1269148e0e9a077383ba81eb40f5b03db03db81ee40f7303d9312901ebcbf9702d4bb6b82c8017390e188e1b435c035d81ade0e1f06f98a601895c1005173ec477223e9124489148aa702aa0f7c47bb42e7d18ee8622062381f316276859085ed040145cfb11ad081c041102ef03bbd7afe055c0856235d81bde0adb79430b9f463ba1818181e0f9642c834cc85cfa15b888e685e08889446f426083bac0f0111ae88c68a9f03bb03e280b243b556223835d868d28d9f054b0f6e4493d11500b243b5542e72c4e01aec070c470d2367c1c1606b806b981b441bf60e2e6bfd061e075d01ee01f6e0faa42d48e5c54678f6da1c0c0e0b0595059a873d039fd62ac16485576a4fd0b9d0b9f463ba2efc0c0c0c0f02c9362482c94430891a85cc863ba190016e430fb42e10251d14b6950618ec8a7702988ca0863fc2d59d7442e7d18ee861e031103118188e0624064701d001d74078003dc03e281f6e05da05dd019040c8843ef03e630ff8882405020812a35d80c020d9f1db5a2d58636c1db20802854c054d8180476d68b5602d481db11f54892651c6abce00d9c85c20234a11a90d70070609292216c5a74140882ca06011db5a2d580b52076c47d530fcd0a9822845067102546bb01ae8148ca0ce0adc417803b630be111de434521e821be11be686b806bb036280da206c8070d90f70850a8947454d93428200a127087a8842c1c3ea2339153609570b9d12520467211a913fe22fa874c43c94281040953e140d760705c1baa1e0a12c412cc0b9b438721af00d92050208d3040144a3a1b450da48da6435c035cc1aec0d8606c701c301b3406ba05cda17398754840c042f010b070fa8aee44672140617bc10051214882b42d2122f832f02a3c0a94054c054d81480871c86b806c701c1008d2846a5c3e812c4871e09474369235cc1b160d9a03760121169c222fa095106ea08028d6f036601b440db806e206e70375c0e0c071821bc0251d86f6082b4929011a91b1e8d730705422b8617830b8278ee2ce0800849444ad812c412cc046946c7a1b211ae60d7606e5038281c5c0dbf21aca211c120c048207d523d590b54135f5ec203579198e0cc6033b0205d227c09374238091b8200a20ad868cc3530485ad385c59c2d29120e0aea189d81005185e0c1e059b2b660084004e904e52b4ac4dd508b4200c10050bf8432542a602a6c8672849c025890a1408d2c24121493452a197a1be11be686b806bb035bc1b1406d1036404f109dbc1005848242920415a35bd262a06b8036d01b78133c13a20802c30f424e10c400af0885e218ca1ae01b1c070c02e72255e188c1b3024a4090a42d202e6d0e1c86bc036481408235504b46f9d0c350a050a1608028af242bc22178860086b8038602e6d12cc05a404a3a242923541b4a08028d6f036881bd8105689476109020fc876c140a17ac2c1c457cd23870550b311ade8d72435d21ae01ae60d7606c701be00e1806ec06f7038381b4c10254234a11a90cbc0a8f02a6014681eac9f51216e2229c78dc4f88128e8798422e012d013f405a605cba3ea915b605aa0577215e1160e05fc1e3487d08200a30bc8444865e0547815280a980520213c10a148540082b612090aac0fa0c25f46c721ae00da20daf06e70375c0e30350704a3a1468185c096b60cc017081eac8faa42d53c698200b0a8408d2a2951a83a21680d7006da036f026784e54c6d06c7c10050818428d455d8229815dc846a46c721ae00da206f603830251d47662b6e080285fc0579220fc08447b86185e420946c7a35cc1b940e2e060f0b66078dc10050df08df246f9a1ae01ae60d76070501b2008d2846a5a83a20fe0e0c100509384264437c237cd0d700d7606c501b440e0c070a03640386c278804694235222f910b6095705a7416e8200b08e81056c241212e811a51174e2ce1b1c8d8f4364a1ae01ae606bc06eb81c180e140e0a0387014681eacb13b20dd22dcc0fa088df05cba3d1984260b4e07d5216a811ee3d8419502150848dc10050bf80578442d8217c08d291a2139f0c2f0228811a91b1c8d8f435c035cc1bee0dca0705038b884500c1e84530af2421104e8855f02dcc2cc508960dd42dd815760af324d5040142100279c78dc40951aec0d9706df837681bde0df307058383c8398066002901075083c041ca84110ad617150d8e4364a1ae00d7806d103870251d173685c2832b13261e370401589d81f4183e60469423530801157d07060802882b5a83a216808b808ba035c028d8139489474991a361809dc22be08028c2f06c721b250d7006bc0368837380e30070e04a3a30b8173685c2025a025a81f54c19520e4b4cd8200a16a81f5485a645a722b580b84082b455f02cd93e14041e2095040142fe02bc90af089cf42742217c084420ae146e0a8b83911f0a83754198105741c04368a1ae01b1c0c2b03cc263f078dc107859b506210d700dce038c1062883728b733e65040146178251d185c41924364a1af00e1c0b9b45bf0170809680faa60ca820ad8330313b03e8306690bf8057842b2014840b541dbd47ab21a8911ee0c5e066501a702d0c19800b54d33613f40798426c09f68200a103015b648be0802846942352d41d0968045c041f816998ba47c28830c251e1b1c070c2045040160bf21c390d7806c90234a11a9083cd41e173685c20477210050818042162e9090e0523104f10cbc0a8f054d9057182ca092760b6b1e785c50b9786b7a1ae90d700d7606c70369808d2bead08d506ce46cfa1ae01aec06c80234a11a970fa04b124a5092643672367d0da086b806bb01af01ade06d106eb81b200df431e6028d04f1008d2846a43e823d590f30858c051d827e8828485fc209f0f468200a2bc90af0883f639b32061f75bc69a09d01409015d049c825c092760958249d0a0413bd4f8501b25128e86bc04b31c8386cfa35d80a0440960da286b806c7014089dec35bd2118c6b608028d6f0368a9979a67216303c923edc035421aa51aacbf3613188331c19940cce067b01a100d420d5b06b3019c41a1c069606a581ad81a3e0502206222a5c0a9805482063216a08202c0ff4523076887ff829183b4cfcdc148c076143b32f2153dbe852103b128f9108008401424a22e79173e8c2f03260305c0a54062603283031d18de85b606bb031580c5c0937435d0366c1b7e0e0f03888176112b605e4055702f1d0bd08760426c82638099404e6440ba2fb8108e04840415a2d3d08a43ede471da1ae00dc80716060f09e7871f3f429e34bc8484ff0f2a87ff902240a88c0b92023902f112fc04c00ed340a351f2214a879f4100109288b9e463b2d3350c280c7f460b829580c9c0c9f049ba31bd16fe0c5b059d812c10bb088b7040ba156459722bfe1ffe408c5fed83cad0fa4a569204801ea114d423e4463b231dd0c78064c03270325d18de863211be0c5f87ff8f1a580f2856e16af0c7649e6214a83b1431d9096c053e2023901dd0adc36a142d4901e080f2402911f2218f0594a0c6f46130c5f9fedc00da014c03f87ff9013980e08fab43e42ffa1164cbb1e1ffe3fdb03e4a3cad80d034cd03e92943e02c4100118ecc0595ffe872b40c280c7f602d2a1f10c4c13b542db028590838239a1ffe3cfe1ffe2d5e1ffe3c59201481ea1135e048104e7a24990dc086bc0da10fff03b4a1d850ed00766459307a018f5c16a0699a36a12021216c0f0e43ffc0f928b5a0fa50fff07d5a3ca90ed08f4f44d7829a8806885a805af0d3343e8d00850adc34eb42d481f45090231b65e83a1b390d7006ea0a090fff1e34a16a07fb4bffa200923ead803c07c85ff422c998cf415b8173c8c26030a08f910bb09b7b060b81790155c05e844c73fbc9fffa15b80b52400d5fddb10787ff830bc0fa48f2b579c08a10506686ce46cfa1ae01aec06d1038002c9c9e243ffc16ae8c5e030a0309952d43ffc0dbc8dbf437021ae01aec06bc06b781b441c3606d004932249d7fc23fe81f7583cfd7c8a3cea18ee8fff05b302d9c1f5687c845930b9782d48ff7950661f461ffe22a403e92fb59883c2e791ffe076943b40fcdc0eccbfbb0f6fa30980c2823e442ec26dec0c980c1702f202ab80bd0bdbb44c702dac7f7886de46dfa1ae01aec0e3b070d88acd283ec45e2224d7b2151e054a02a602a6c201086621f6b038ed0e3c8e3e435c035cc1aec06ce036f01b900e2c0dcf035d0fe4916ac05921696bf9e8232022ec117409474415a11d84ad430adfce417d8b5741d8560a21d82184c6dee173e8c2f7c7131ab09208ac303fe210807bd10b560615bf84858b8fe2d15361008458d3ea9858d014080b183ba81f1d13b518ff0cef0920bda88ed30c8483b0c31dd3ca0363c1a34a2e6d0b74495a16ac05aa1f1f05923d010a5f0a2d054c080424a0935ec2e79173e8c76430881850184c0c7f42ec235990bc80cc705e3a35780ad404d90637a31585fbc1a851a8c8cc70333035ac0d68fd0a26e4139a09288b9e463b23ffc18de8c5a0317031fd1acc86b446b52331c0ccc06680336034ac0d3c0d46033c02dbc0bb08937460b023c8556e85894cc32cdc18ed0c76463ba386c59ba8c7646558170418fe85cc460b818989d8c2c99f9acf71063b4fcc51aec0e3e080429908200a2e7d0d740df303888f1640af08af242af02af988fcac303fe2111c7bd10c7642a2219391f24125118ec8a73029902998126eb0eb18ff2aa709d10dbf0388852dd78b2aa9e1b4c0de6070d838f8153c941f02940251d0a88895b02e1014d11956c3ee18768c16060b91cc8200231d90b542a7614b4030ac137c89bf5f7008f910c780c171f7a21008134c0997462faa628200231d9102e89ae441d820d8455a0aff464d8c6f863b23ffc4c6234ce45aba1aa118bc0cc70637a35980c4c4f320800a96c173d0c7742e0a5d786632333d198e0668035401a91ecfc153020108e3b471f21c810d700d7606bdb0449e8c21978151e054a02a602a6c201086610331038ed0e3c8e3e439021ae01ae60d7606bd81b380dbc06e4037c01c581b740dcf070701ae80e2206d41f53a2c5c16363e571f263eac82541f0b8b5f8c53476d6368302c60f8e85cf231d97d008c3e061f818f818fc075c03c083e2c0ba20c7a0637235790d6086b1466381998199c0cc6033b019b81a543e8d1db58ee647cbc13f8248226f91edaa3e5d0862111c076baf164124eb9c504e7a4101b2cc10010928be6d446b811b011b4049a074503a7c0eb2080704058a9497cdebe700a450e8684b9bd579db58c3b43a94f9a10efc0f86045f8edaddddcf95513f404fe1f2b8f96c75d00f26477783c3d2d7e1da65828a1649696c15b87cb0b2b4251f311b7c6f04015f280b9f8200a2e7d7c663e361f26a2a9c0aa83b6b794b3e4a5db58cad18c3c5afc7c88890e1db58f855164cc8ba7c823b6b1f1b876682900d77c7c74913a14d78831d41f489267c6e1f4f77430beb185d0b26629b077403d60edadddfcf8ad0ee807ac181903b1d12e605201ed0bd5e9f12bdea82900d77c7a56bd6f0663b1a182188f8307c263d961ef90f855251e3e1b076721641894495a44734320742c801e99635c3e6a1dde2d110ecd040145cfa2a9c0aa807bc5ef7883e47bb4b35c58ea3206088e0c61c18563dff1f0081d810ecca6bd0ec33df513140f3a8200a2e7d0aa80aab1e8fa2e3841e80c735a66831596d9cc8b44c501e3a3cbcf54e3fe242020f78844602c83191847783158135e05161e952b0c1eb801001173c88c6422d022d862c63dd8466381aa03e408c2606b5217610cd02ca3033c3dd28200233180cecf74a118c845a045b0f4f840bcb1d47b8e8a87093ba35991ad48cc703340336c0cf0c38618ecbd7d4920a19d90cf0aa6f0663819a00d500d6a3e25067e03431379882ba182952a416e054d699db0b9d06603ef10d5e46afa1ac1198e0cca0333033180cec0d4f033701aa861c241fa11d499620800866e06778231908b4081753283d3e868dac731eb4c79085cf4125118ec85444298014c4126e8c7f42db26918ff8911c936a04008200212517b08091f448f211e811e408174238024dd0cec8cc706af031cd0c74862e36d10ceb433401ac818e6bd3f0c750eef42c80778863b2b1d47ae48cc7066d81aa061c28c3b433c2a9bc182e452a0cec0d667a5d31ab248306aa46aba19980cd00674066fbd60868da34791a3e8cc7033303338198c0674066f024797ab6247e09288c76452512fa82002231d118c841a243505201e9d891b86bb01ae9ea5c37981c3610ac45cda31dd61c490dc465d1460988db0ee8920b0e19e2cb1fe8200a1ae81b7e0df303888ad001056bc591a6d09ce83171c2f824a224dd1636418e19cc8ceb4e540331c0cd006b2031d2728cdbdc10010928894a023804868230431d961c2ab05252b0400424a2336c19cc08c744632247d123c894a020d02138095c420e08028b9f45538155015dc3dda13fc1e4a13fce45208028b9f445f8edac798e898a04c583a280ee8077e03c083bbd164c3d085c4fa2439933c26ede82c2499247a14620800b2b4028101980452c9e5006bb036fc251e8a8b0523014841d7e877243b827289185619e6076f2f3710a840a76197f2f1891096084a1e158f39c0c74978218e70d5e43592331c0cd0068906758f0b10fdc8a5511540d8f483e84f0863b231dd6540077858b507a2c09f089f2464ba22ec1956065c063fa2e6d0c4c070c431d21ae03e9e86d1154e0947824a2f2ad09340e9f03ac81d700ea48b261e5e03a191114c8be121c29bb1e5c228dddb6c140811163b6d514b235d80d740dbf06f981c443944bc5904c70f1b42bc41005173ebb951e4522a9c0aa82aae07bb214081116499a11140aee493321be11be48df3437d22a580a0206b806b9835d80d7806d1071d8361c0d900e1b085621b40173689274255127e9e0a228dc152c3c5545933c7c82908ec69e3f21630640c32c903b1214883ccc1e990a443b3a1116040145cfa8a591aec06ba06df837cc0e223c590579215e178da842205efb11f8200af18009cc885f105734ce42c6079240d509f33431d2331dd6c4100108304b36173ebc590579215e109cc8abf05fb0bc791f18b9f82e722e6d16e4495a0f5c07ca03300f09408008a46029081d991e968f3a5df00728933cc0c2b07932eef97846b2a0420c0150814ec0a7b040ba11e810963c2b05cf230980bb08c4e031d2185039e88d5e43592bd3d198e066802db033ac2dc08506123706a143512331c19941916034521fb82188aac9148c052103b323d2d1e74b2fe595e01508227ca6e319500c4691f1e8f8e458bb4739dcd0eec109f809fa02a102a1814f63b9903d701f281e4c8f0f5dcb231dd77823bbe479d2cbf977c03be846bb01b201b4c06e806f3038f877ee0c9743261cf4863ba32ac0c800a6f054f214b0128eb117445d82dac08ccaf4f44ed0679872283d2e0d740dbf06eb037681c543ad35def21411dee4332d211ae3c2173cbbce25d70c764350a3519198e066606af01ad00c748c7343130315818feb4e1062d0f4b820021005185e05e4060b031380c08911244c70133023ba882b420cb8f582188cbf879d4ee643d743c991f1c89ff75f53b990f9522841419a1b390d7006d106d78251d14dc08bb02e13ad19dcc81eb80f94066002810ee94774e1eb6556505b868d716bf5dcfaab2858b816481f1cb206031d2900079d41ae91aec30e2486e229bca334ee61164cedb60a4005021671876685cf231d9187c0c3f0310831f81f1605d105d383e5d164c3b6d451b8edc5148c0ed74330031b91abc8d5f466383328198c06760344833f81a1c2968089f014840f5487a2461589ba136040a730a29066006372ec5565781e8a0a04088b61e10b9e463b23ffc0adc3ae8430f030f8187e0620063f039fc0e82075c075d81e041ee40f8b07d781f700fb484c002813b5482c9319c935c010017652865e02a6040211c768e3e439021ae01aec0d7b031d21b380d7406d406af21ac5198e0cce0663034dc1a543b2f1d990ecdc1dae91c6458d3aee955d8c8494ad20b17088707d49ac503b5d5576b44608621181076baec380fa88b5e4ad30660031d235790d628cc70667033181a6e0d2a1d8a0ec2576389181762b0400458d0d1340ae88817441d04718148c3b5e6b140ed745af01f51761c0b1a221d0400458d02b280ae2a0e30b413b05421884604548e3b5e08008b1a06158d1340ae88f2f440ba2abc1f3e85921a25816486270c80a0b2408aa6c9706c806d30379855048947445d829b84ec6119a0ae8b44d22810d5f4665033f81a1c9bda22d80fff1cb883ecc1f6c0e77039e03abc0eb0077c07b381ed00f800fab1d6801981d6b418b818b46dee1ffe23046d4306ba06df81c45ce2c23f84b5c3ffc09f809fa02a102a1814fe0f2b478b2e7c47580843102220d3c470001da612f60977128f0b9f5d5322a380a92097b04bb8251d0da286d246d321ae01ae60d76036f01b901b9e06ba03888c145738a85e90e5e22fbc17d61112427609f287ff8e7ad0af408aa1d35a2a3c0a943a9146b7a1ae90d700d7606c7036a81b4c0466445d8251d7000076942de254186178e9f408cc8d8e46c7a1b213df086b806b9835d81b9c0e1f06e5036fc1c54381a5828a99900c0884ec2225040147ff822ec1174082b42660e97d1aec0da6036b0372c71e8894744f3a160412b4b800023a07698200ae81074523a4e445d822e8105684cc1d2fa35d81b4c30e547e10b9f47ff835fc1b7e0711027422729222409ea05e3ae00022288bd603b4a1b91108c847421bf040145cfa3ffc08cc8d8e46c7a1b210d929ef8435c035cc1aec06bc0371037381c3e0d7e06e5036fc1bce381a454f2275822308f3f4889026bc09b00bc743d4220ad17ac19e604232e3c071e208eb0ed30c7747ff82a2814dc0a6a053781ea173c88d7606df83cfd33cc38f01c7881da57410046646c72363d0d700d730368838ec1b56072204a3a325d094824f7430702dec19548b2e12b50401445d027bc27c620ae18ee8d6f435d21ae01aec0d8e037201bc41b4c0e3e0233222ec128e852c054f229bc09ec0c97430709e687ff829180a420769479fae4603d443ffc0f9cb46d42c7010c5cf0c13e113ae272a0d900da6071f2b8487ff830bc5c66304903b4a2918732239bc4593a37f91bfe87004380a1ae01ae60d76035e035bc0da206e206e70387c1afc0dbf06f383cfd738ab9c3734109cf56b384e8863b231dd1ffe0a6a053781ea17344325e18ec8fff1cc5852c91b1c8d8f436421b253df086b806b9835d80d7806d10371037381c3e0d7e06df8379c1e7eb9a04545029a83e1287a84326067989e641005173e8a9e42960251d1176111856b38136009b2082b45e3a114817ac08eb108d0c2f05478152872fe0b271cc3a1ae9262a8d76024e13e2863ba52c91b1c8d8f436421ae01ae60d7672ef0c7746ff237fd0e0086b806b9835d81ade0dce06e5038b81b7e30514328ad2d82600e4bd162e0592162a8c10871b607bc03e803a9c0ef007b007cf03e6c1ebe07381c9ea1978151e054a02a602a6c0cc4100842e5038ed0e3c8e3e439021ae01ae60d7606bd81b380dbc06e4038b0373c0d7406d41ca1a27e81e4e87884b5f8b4b5828cda850a400a3b076721e992d7ec4a60cc039361b50a28dc0a400ece42812c6e827e027e80a840a7f1c8e8e0005ffe3b3a71b238db1af58d3ac0f7807d0075381de00f600f9e07cd83d7c0e703916451b819806d4285420523014846bac8f3b43d32e3c533cce3c21376050272270a6a24e306601bf98e4280f4c8f3b451f0e378201038ee71df0a3b1c6f040201e7699e61c77a27e80a840f2743c42e3c071e20ece5c7a235d80d740d9f0a59236390d7006d15a230847102f06c809f124338235444e997f4de4863b4cb050ce431dd13f40f2743c4229a8135e1ec7452d014b029940c9749f12251d1aec0b8606df9cc58ed303c9d13f4da861c9634eb0ea9057a1c3da28dc14fe054119908be3042eae34218561e42173e8c775c60a19241cfc0bb302ee0e30c147607a942810e2c818563cba0a4004441dad0b9f463bae2c5191e074202ed02ee80a400a3b03b623d59088805021c59030ac3cc426bda384e275153606610331083d008028c7751c50325d1c7c8d76035d0e2890894089669bb389e422205afd0a403afe6cf8da0e18eeb88d45b302d9c1cec0ef607bf02e690e1886b806b78e23c0ed0851e1e7d2abb028132749c42ae229147c397a147c0444058d014080f349c860a400e8607638393c1634387e4218b5e8828120fe8200a10b08734cc840802b83d1c08a235811b6046e049f812801d360eb703af0e1790cbc0a9b0804238ed0d700d8e03670da850a840e8e44550e10008d48e8743a5210c597f4198070ac38590743ae15db50c1110707c49260a84e0027092843102810d9390a840e8e4455011a90d908d7606cf8e10070003a1e0a0435f042a10e0001d1c8e8744550111024880a460222049084550e8e8200a2098104e044a044b0225c089804a10251039f80e8405020234236391b1e86b806b9837381c3e0e3b06e5037ec0e588b9f463bae070192eb81305e3a30ac1cb68a6f026c84f882dd018382c342e7d70260bc7426c813e162dc8a8b5db50c1b04cd04f28200a2e7d6d4a84fc04fd01508150c37ff455382aa81d3e07ac086f0e0080b7049aa08880ecb458d2ca18200a2e7d6fe284c404c501dd01dd40ef605db817781dbcb7f24218b65a9b2a1cf785cfa31dd6dd237dc430303038181e0608032503cb921a0078c5676a35d80d7416bf02352363d1ae60dfb02dc05869bcd8df016fa88a47074d011100ec8b2fe1e6d16bf4222035bd0d7486b806bb036381b540dfa0386036980df80e3e1be0840206f84ac1f078fb4498785344983dc344985cfa31dd6f4e34501bd023ae80f7005da05dd019040c880798478da73dd1aec06ba06df838a808028c2f1a24018106cf68a460f71aa858200a31dd0a4c0a4e0527819186e921e4268a0363c08040de4c6e7c3c1a0862378a452381ee01e14b4501b1e040201154dd6e198c8ccf4663819a01abc06a4031d276c48cb41005173e8c7746178dd890c900eba02ed02ee80c82064403cc23c6d68a00b1a0e7ba22a81aec046a435d036fc1c540d8e430201ae01b9c071806170dda0105688ba026c0aa15151627da173c84cc0274229186cf6ac92593537021ba803c190f2008aa1a280d8f06c96846a46c72363d0d700d730368837dc1b560dfb0579b70d8200a31dd6e7c852605270293c0c8c0f0b4455011a91b1c8d8f435c035cc1ade0dce038c03729b75c10053d821da60f5f873dd1aec06ba03888552d64048d8e46c7a1ae01ae606d106fb836ac1bf60e2e05798dc380b700b9a5b8fa229808a8082b44a3ad41c09b00a6e69bf040145cfa31dd185e0b0a42c322f68178e8c1f426c819000ac2082b445d016b069be8a6e171508aa02dc031dd16148b9a42c321838192e8b8604a3a14b00b2c256a151e054a03308dbf1115436fa08d50f0647859e808200a31dd1b1c8d8f435c035cc1ade0dce038c038ec1b941008452781e411e16ad2b568e94af8200a2e7d18ee8b6605b382da8192c0f6607d701f601e54878a445502c686d7684310235236391b1e86c84364a1ae01ae60d76035e035bc0dc40dce070f837ec1b7e070e02c322e6918360a8f02a602f1d221a1ef848892136410568beb0276022e84f9cd968173e846a4935236391b1e8556035c035cc0ae88e1f06fd834991a548586466383338183606b105e3a18e90be080b26d40875607b3019806bc0d7c209288c765b452291c0a480a4b03a601dd00f580f6b03dc031ec6d22b5c602220ec79b4722a6c6d0640226b8c0ec75aea829194cccd9550cbc054c054d819840cc435e06cf10e3b4390248ad0d700d7b06c701b51a30c3bf98c3c31dd0ed80ed6192f0c775af323a281d340e9f03ad03ae8192e8e3b471f21c810d700d7606bd836380d9c06ba036a0d9915576d98a2456ad8e19ad8e868453023ac08d490eb124f0c2f05852d1b02c241111a24c1005124ca39a021709ba9af0364986bb036fc1c540c2f0281018102734d751af0caaed153c14b0278411a92458d1a60cc036361b1b8d90c6c84b35b1d9735d46bd3364059ad8ebf82810d1246c7805b80b9d070c438721ae00d7806c96a17335b0ec9090e1b16216c00b7005ce470f235ec0de8050205232cf285cfa31dd6c1a8bbf02f001818181e05b002dc017390e188e1a470da1c390d700d7306bb01af01ade06d106fd8367c0d922abb02c2216195a228561022a02a586a0e11a60b6005b802e721c311c348e1b435c035cc1aec0d6f0368837ec1c140e2e06cf8d7e86bda2abb05232d118200a2e7d154e0aaa055582ed80b088b0a42cc222a887ac2c6866b035b841e3078264cf1cbc09d12c5542c70e6f82d8039381d0c0b1a19ac07fd015ce8acb41e335d5058d207986632333d198e066806af01a9018e6863a4ce791679a758ece82d80ec7824a231d9121c35a042920292c0e60074c077303d5c1ed40f6f063d81eb90cc00b9e458d0d6a46b688cc7066301a846b7005d8563fa46fc1a54b50323ad0b9e42e802b2c60582b9e08008686069301ab01abc05745a26818e9237e11a11652081785cf244e9198c8cc70354035781876863a45e52ca4820022e796b2884c2074583b9c0ef40efb077f81e000cc005022e87116c1ac7a39fc58aa8b1a0e6d0b9e5abe217580eb80f974330094e523020d5e435924719198e06680663019d819d6113e048f2b36da09cd4040f74075207af01f201f2c07cc077783a981eec066002810d5b01f1c85ac1a668f8f82d6016e01f1eb51e1aa50aac908029ec10ed3073dd17348d7605bf01ae80e22082b4aa5a22e81b1c86b806e70d5341e9688f709afa31781abc8cc7034d034dc0b282cfe14d404dc1a3eb4df8200aaac90878082b46b7a35c90d7486b806b9835d81b1c0daa06fd01c300e2c0dcf038c836981b8c06fc05cd2d4c0583e09474274812d1a4141005185e049c022a011a110ac082b46b921ae968b88d7306bb015801c2c06fc0f8702bcc583e744e114c05610220049a908d48d8e435c037dc579c100518ee8d6f0368836bc1c7635070415a251d192e89062109046942352229808a81efa0803095a435e0dae82f205d8866702f2899f4d3cd0868086f1a7d0d3c00800b4ea102f040042050a6ec69ea05ac1d550b1a19ac26bf9a78019819adc15e9a36c19801634c3f6150e113e494434ce82c7304286632332d199e8cc70333019a00d5006b40352346e84d7829a828cc1b881b9ccac21536100856880468842f857882c60b1d450fa86a843552331c0ccc0676033a03418227cc36e0b18a1f60b189b4a691e74020b7005ce43862386d0d700d7606b78387c1be630ed625734b446b7a1ae91af486b806bb035ec0df00dfa037e01c48268c0af33a0104014617820ad2a9688ba06c721b210d700d7606e701c601be604fa49a08c2e85cfa31dd0bc00606060783adc1f2c9d0045af815700b700dfa46fda1ae01ae60d6f06c7837c861dac746080288db046f01d79a46c37ed20f8173a0b700b5f02ae01665234e42b20d428d4646638199819cc0cef23810468422a0251d170c0a6e5a570b9f463ba22a841008c1b030702f1d192e8cba030b09f682d6063f82d7ec80a39ee8d76550b0b1a3e41058e61a108aa183f31380b5f81739236e870c438721ae00d7806d10364811a508d4845c22850e3e46bb2cd886b7a1ae90d700d7606fd036980df8094745bb02bcc933c20ad2036363a1c769da6035c1cfd858d01598573cc4e0b5fc22ed872ccb21a23ccbf87a34cd5c68608a7f029003b281dac076c03b403afc1d7c076a076b85afd65c406ba4767235d8633885ac0767a2c6815941ff415cf0b9e5a0921758175c061e073f81d700f020faf03ee094e51dae96bf46af21ac9238c86ba4663819a01aec0cc6033b033ac1c7c113e048f2402059b6299042d607d4820021251173c8c76463bacd4c67b4855002a8815481cce0e9e03bb01ef80f840f8a0202017481d948ae64b5fa34991a4e8d2a46b7a1ae9198e0cca066701ae01aec0676033881a581ab40cea035881c301b4c0e3e089f0247d0c7490080473a18a10948094a02530193019340947464ba2bf8170c14b31eef33c7076b01db00ed00ebf03b505afd65c406ba4767235d8633885ac0767a2c6815940ae74ffa227e999042e7d18ee8f3e19db2178018140606060785afd65c40d6f47cf21ae00b700dfa08680586966d891e85cf231d9181632e2079dacebc6642ce7208008494446b811b01d140eba14dd25afd19cc8ceb589c2331c0cd005ac035903aa90c748c7343161ece99ada27e80a840f4619bd018e918e68c4a19b781dc02d7e8d6f46bbac4e10d7006bc03820381c0b70336942d6018b018b60b2a0dbda331c19cc0d26048f2247d0b3c08df05732155859bc35790d6491c64663819a0198c067606758247959b6336b4804238f91aec06ba66d5336903b816bf86b7a1ae9627086b806bb016b01b1c0daa06fd01c301b4c06fc03ca2b07c3c4ccd6018e68b1a568b0b1a3e9f0a3e196f8cd30665884c103bd03bec0f000ebe5869acb34b5fc100109288b9e42a8015441cce0e9e03bb01ef80f840f8a076522b992d7e8d26469521ae9198e0cce06bb019d819d40e3e089f02479123e900802388a641126e85ac04798f7a85cf231d9181632e2196c227e80a8432ee59868cc8165fc8b1a58ab0ed603b601da01d7e076043b0a5afd1ade86ba435c035d81b1c0daa06fd01c301b4c06fc071f0402160fc3a280eac075a075d0769d2d7e8ce64675ac4e1198e066802d601a840d641dc21d550c76595e0c5640c7497ee0313031fd39a686b446b52331c0ccc066806730332c0cf0b3aa1d9c8ea703bc01f401cde0f9b07cf0caf02d7ea6e307cd216b0c7f415e80b1c2c5560850b9e42eb02eb81cfe075c129cacaf076bc1001173cb2cc4260813080ef40efb03c003af92d7e9743580886ba88b602c68506090f6480018ea0b500b560f6fa3b580ed80768075faab382810caf9959c222c7af416301116c8c61abc86b24a6c2331c0cd0096e0663033ace85c222c777c3ffc655e84c0654304e909f10fff08fc0ca8d1cd6075107ad83df80f808f8703e3074450b1c1ef21ffe327c02c607ce863b2679833a48494463b235791abe86b043592331c199406660334019d80d080689035b0347819d6113e1941031fd0a620c5a02a2214a4126e88f2048daaa74515412510c4c052a060b819410b6c8c5264f4858c1f3d326559320c9d064b8c9ba1bec8d7b0dc30c7745b302d9c1d5c0ef605232ec9858d016c00b18075403bc01f40640e3e3a0802b230173f326342c607389930a16303aa4c97d0b1839be64b8325b42c60f9b82c607b0992ca16303e8476410a983250192902c680eccb24c39450ea742c7075282b70c8c939449c300e7a210010c4c063a46af21ac50d648cc70667019a0198c0676066b833ac227c1d0b420c021d91094084b048da11c40a0c16e002c6014843d34163076742c687c74262891f41409903cc849884c30bc13fc2adf45478198420108e3b438f238f91c7e86b806b9835d80d7806de06e781c640d7407111909852dd1b8e253b06170b59c882c1118727c291935ec153020109255449327c1871dc31dd1b4c0e1b0832a2d9816ce2e5a148cc68a173c8c7646af2b1a43584c7b93a0c154b58d91eff8200a2e7d15e4a9880af10c7745b302da80b9c855c0386238690d700d73070f837ec268c74022a969c7a4f8510f384ff9eb6853513738832ac74c368cbce09dec10050d9c8d9f435c035d80da206c80235211a508a808a6201b0401435d036fc1be609cf42bc22bc910be8fea0d700dfa3a010aee4200a4d6c08d2885b10570cc70663111c863bac6fd16cc0b6718e10c60d172e854c633d054e054b8c6785cb4c6f1152e318a20cb0b9f58c42c6690a980c060603a97d84bf82918493435cc1c14c4ee16ec173a1ade86b80382313b8fa7935f85cda2598998419d919de86784663819980cd006a806a3035a8f904c53556fc1a841acc7c820c2227da61de386e1be6c5b21c7cc62e24a635ea6282b1380804238ed1c7c86b806bb01be00e22c49615dc86f846f9a1ae01aec0e3b080431168368ac5246d34c4e18b9c31dd1dd40ef603c1230f863ba2d9816ce0ef607d701f601f3685cc42c801c311c3686b806bb035bc1c3ec5be15b62bba629a311654be035d81be6c4a213e6854613ef0711625105001e170dce46e7a1ae01ae6070c036901c7955ec100109288d464352219980cd00cef0667824dd20c6205e0d428d4643522331c0ccc06680673033bc199eb3aa1ffe05001e2d05001db70a9b0804238ed1c7c86b806bb01be1876416e00ab805ce45792499070dc164052f83116589c035d81be6c4960b70055c0b31311b435d247b51aec0da6071f0a668856431d90d5086aa4663819981acc06b04d33055c09a322258291239a85cfac46c47c6040145cfa2bc90af08aba055d8a64c5e3c2bc90af0855e4a7530e8080306764b092331cb084369962b436981c360e3e155e10ac9888214003c34c4181d94844402d80c4240f748601620f0b26154a26ca956fab59987c01ee90cc0c3fa1ffe0b7e02e02173112b648d616ac05200300a830863ba386c1c7c4e4e0adc0b260ee18a6411aec06ba06f98c3b5876440c91aec0df361d9296e08032b40296f05b60ca105b01d95056e3b87087e0443882b851f0f3782960947863b2883461dcaa7886e41001092888c64463a1138113c4bda52d009be44dfa1001123c891f42140107040bc1001173c84c22e87040045cf23ffc61128a9f02a8015440aa40baf073503a780ea0077607ab83d680f7c0f7f43e103e280808080e02e9015d11a4c8d2746952331c19940cce03390359819b40cfe034b034f819d406b1093b8c22d09f809fa04fd813f80a840a7f04cb01300613a854c0523072887654125118ec8c73431d2c231123cb08f063fa18b018b408fa44950227c5fb02bea18ec8c17064d857c97ff8eca863b28834919c1001173c8fff1826a13040984098604c381ca81d160ee6077383bac0ef40ef7477d81e00253e04c01838a28dc0a9806600523306383300c19d2d7e8444035d23af91aec0520071f04020ba1cc19560c44622276014a80ba18ebe8547815280cc41008471da1c791c7c86b806b9835d80dbc06e4038b0373c0d742d2d076d21005173ead981736882b87ff8c1081d5e0f675a2f0c2f071da76990d700dfe164f06ce036a2d11824a231d913762fd3452381cc80e980e9b03ba01eb01ecc0f6b03dc024b818f608bf6063148a5a2304c002810c01860420660604b0b9e4693234a9198e0cce035081ac4e74c2e7958f68d264f23069485cf219806024913a429003319199e8cc7033401aa01abc06a4061da31cd182c4e3a4ce2c0422504402260108cc7066301a844f9e8cce0695034bd7b7c33e81a3672d213f405420543029fc5ff60ec74523011100b602b5943312d0e97f6244e910de0cc64667a331c0cd0066c0693034ac1abc06a416b622e79155c73a65fae05744693a34a919940cce033881a581a7c0cea03588247d0800863a57ec0bf59182c0c4e057fa1068473c3ffc5b7c2ab8173cac7b4ff10d268200212515f5088d6046b811b011b40726074503a681d3e075603ad03ae8100e080b17d5a2438537604c017dda150814f60a7f547b0b9e54df210c444e885d0060b030ed0d5086aa4663819980d4206b00290083cd3b621d261d0c897f05232ca7966b8b45d08622d6502810100509802f7a446d811b811bc075e171983a1d148c049046cf21b411ae606bc0705038dc0dc0066016c3816c05f162079451f074a85cfa29ec14fe0e8e43a52bdf80ae28556059b2166516e4062a44cd26748200210985dae882f5aa12f6e4543049dd58ea0d66435a2331c0ccc0d2606958351841122e7a5e9c8a3705230148408008b9e463b2b61c5d1c2079476321d8914f619e6030a031fd0c4c063a46af2357d198e0cca0350833680d2c0c2602ec22ab80ae2ad6c4417aed793948c7685cfa31dd5df085e102f101888188c0c47064781d080bb40bba16c38ba380ed885b0119e081e513f40a7b03cc2bcc878dc36390d9086b806bb01b441b3eab825e44af261782a1c111c1486b806b9835bc1b3c283307d529b947a3430bc16e605c9178413e28200abbfc5e0a8b73178522e2c5e20057142ab02abc166cad5044758211c1e8c882b514209b947d54159015940faa514202d294412a0ce185e10254f74a35d81c5418123e648598446f815581e8caed70ae30704470521ae01ae60d6f03688367967441005173eaecb44130209c08940896044b839f808cc8d8e46c7a1b210d700d7306bb037381c3e0dca06df83979147c207944fd0396d0e58aed905e3a136413e68beb139f099a133204f2820022e7915bc042605658b541105c0418175581761182c0c4e47d52e8f56c3aebe82d802e5d0e188e1b438721ae01aec06bc06b78367c0d924efe5c66238a020022e7940f28a7b174d22b78084c0acb16a8220bc105c0418175581761182c11dd46270f3e863b21a851a8c8d47466381998199c06860356035780d680d0b16e8231cd0c748c16060badd485cf215c5155c0c2602ec21a85198e0d5e031d273cd0c4c3cfa5c4eba360a40b51608028b9f571983b2c1d7e0ed6173222a3c0a9406620804238ed0e3c8e3e435c035cc1aec06de037201c581b9e06ba16968b9a05aa084160415a7e1040f289fa03b0a1d8109b008ba153ea273d17d627da080288470415ab6603b042e795c8a86a84354a1aa9198e0cca033301a840d2c0d4b034a01ac04dac840045cf231d915bc042605658b5410bb0882e020c030580bd08aff464d8867114fe1cd30ec5040045cf231d950fa8a7b053f8b61c5bd60b9e42b8a2ab8184c05d84350a331c1abc063a56529cf385cf244e910de0cc64667a331c0cd0066c0693034ac0d4826d55ad90b9f463ba24380b602e1245df817800c0c0c0e030402ecc0bb82e1911d1207984fd0b6591e5c878c44758b3b521d4249e08028b9f56faa19882010ad851687238ed0e3c8e3e4390213d00d700d7306bb035ec0d9c0dba036a0249d124c88ea1535a251d08240bb605dd811f81374aa1608008b9e463b2b6c943388a76053d829fc5b0e2dcf421302b2c5aa0882f0417010605ba08c16060b817610d428d4646a3a331c0ccc0cce034301ab01abc06b40685831cd0c748c7f431423168395a14260b10ae7a08008571455702abc5aa0884a042582e79184c05d84350a1a891a8e8cc70665033381abc068a03570342c18e6863a56da873cd0c280626246926e30f39058821230b4a1ef72d85548f06144cc306610804238ed0e3c8e3e439021ae01ae60d7606bd836380d9c0e0e071d0aa150da8092644d7823f818ce094745a52229c171c11aa0998045213cf040144fd03cb90f18aced46bb01ae85a9aaa160802846a4234a117008580947425404909636a29fd630c1005173e84c404c50262c1dec0efe03c102edc0bbc2a8546bb036980dd00e3e08040867113f42a93076f2251d14dc08bb09f1082f020c0a1a82b8a2e79159605d842c42cbe8200aaa805cfc31dd0a4c0a4e0527839980e9c0eea07ad83db81ee60c870260014080cc021755a9908ba026c0120009f0892651040dce8200210e92594205e09b020ae40f289fa03c823c2d5a8a076445232d43889d2b24965742e7d0b602d27435c01b380dbc06e4038b0b46d1ae48d7a46b9835ec1b9e07121696813c513340bc7426c8273d17d627ca185e2664183d0c2f027c213e909b230ba08028d6f06e70b46d1b3c8d7306e50b474105688ba29b304cc022904f0941981ec94dc826e31e6d2cbf4543029fd677c1ae01aec0d6f5a1f05b055c1121c1b1d0d9f5067040145cfa40211c768e3e439021ae01aec0d7b06c701b380dbc0704071b01b50124e928f04750a9ad128e8aa7055582ed80f2488bb0315011a50b92166218ee852605270a9e9630ac7b8a57846686e58aa090a58aa9a123cace2123f040144932249d27acaae2135ea98e0888a91e080084944238811c88bcc29b8f9e4325d0c984f3208008494447b116a835d16bf8200213f858ea108016660b1b4597085744573a2abc109e205e150e127746b3235a9198e0668066d834980cf008c74573a2278089c426e3fe8b1ee09288c16081d24245129c227e106c17a2595e9241433b233bd198e0666069301aa01a8c924a55f6231a173c8cc64667a331c0cd00d5e03521ce98222016c1529418983b14b2645cf493e50c148342173cac92163e2331c19cc0d26164b244e9199e8668035212eb82002247d0ae8883a23750b9e463b21740590a8cc70693035780c748c4b02f3015d10c281b7c22750cc6089d0b1fd1a548cce0358aa338200215d141762b9e3fc22e7a08008b9e42ba22b9d155c0aaf58b520d0460b831d91996a5054333018490794111107342e7918ec8d26434a2331c0ccc06a106b301aa818768c16060b9f808693234a9198e0cce0358831cd455aa8ce0acc0acb208d09cf44cd137291f109478200212511ffe080f020401024111c088f0224824d81c960729039881cd00e740e77473d81d00100c2b7e427e027e8150c0a7b053f839691cae84c0160aa222c2d7e8444039b235bd0d748e4e435c035d81b1c0daa06fd01c301b4c06fc071f04020584685920737a2d595cfcb07c1cdeab9f42d429908455011a111760af304a3a14b016ec095a42e7216585854af810a980a8b02a4029181c9cac0d08ec9dad8200a2e7d18ee8b560e512263857c41da615cf839bd39ee88aa06bb011a90d740dbf0388836391b1e86b806b981b441b9c0df707230372813ce860e060d8325d178e84d9030b0139913ec90e9445d822e853340af308c9a20ad084249aa0b242b9f1cdf2bd455e6a40213b4c859202e5039bd573e85a905ab039c94ad2393a0e6c91d9135ea35d80d9013e25257846a82b70af150b240e6f55cfa16a016ac2b591c9d1da60f608ae24173eab9f0737a73dd11540d760235236fc0e220d8e46c7a7be10d700d730368837dc1c8c0dfb05798aea50c1c0c1b0f84a2f1d13bc444a173e8c7742c322c2d0b74299a05eb0325d178e8a6f21d30c3605cf230980c282b8c55c92331c0d421b7b02ec218e9212291d41abf0c764695835782122063a464d9cf38903215f920386dee0b500b5602e72393916e6a55e18ee8c974b592296814dc2aa5128f04c015890198056c82b6c42d40adc40e6c85b202d7039391ce485204da52b2510ce240210b941da623092b4142b70ad99148c0e4e45ab2b2595a50ad707274140072bc1a250d148cc7066501aa00d440d673e41050215ac040204ccea55e1c768e3e4390295a40d700d7606bd839c90d9c06d402d487d3c4734135f1cbf050215a2230ac1cb4ab433d0129af55fb0b5642e92ac6556aaade959f873695998b9f85cfaacc10a980a9b0804238ed1c7c86b806bb01be0296e91d914eba301c17be2bca0a0411d9114b235d81be6071115918ac9455ce890e02902af0851b890f439742e7d562a8a460727216a855de8e7242f20ab5455d40bc74737a4d050aac916e55cea9d742f22aef82188198055e8ab0345ab011107274336d19be8cc7033401a841acc0d573e410c1715348c7f8222039393e9e052014d7831cd4492a29a55e70cdb433724a55198e0666035081a50fc1c222c39b42e7941c20be624671d900e5d05aa07392aba81cde8c2655cd11b942ae02b589334ab7c72742e790bb086a1466381a403fd0aafe54d6249e4cce9ab20b2411d94737a4245155c0d2b522da331c1acc49de182c0e57497d839bd0b2408aa0235236390d9286b8035e038ec0e1c1008091605ce85cf216481cdea3e4460b9fe486bb01ae955dc2ad922dc1148415c173953342e6e08028877043f882b847529978200215f10afc8837113f18fe2d7f0c2b1e4d048c428b2212c974c2c987bb412510cec0cf6049ba23c8258429d91f24a5844e7c229c4f341005114e23f0423321330a57c136009b2a576290631de1414281a16340eef458b816300ef08b76022a04eb931947c2892ac27e81dbc8edb4947a14b0114e23f31b7f0c2f06d301ba00e3409474617029b84f9430bc1b7e0e2a24d90da603740251d14dc08bb09f50b9f46df81c4439a8272a08f426ae116e26ae14dc251e173ca96804df27c75080089be491d296f833b2a99d198e0c16290b1f1804750947830912d494ca892685cf233bd0ccc0d462ff70a6a0a310b9e463b2a96820ae0c3b463fa2f284bd8359a0d5086aa46638199836f606b018df06a951f306509517a13f013f409fb02a102a1814f60a7f0747aa8f5548c266752b710084ed3295a40b240b26075523a9d0ea4a6e50e931da74673a332819fc0d0e110622e790e929b1b45e70a16863b231cd0c74865636f70b9f550d03a1953762a1b454d8402144e88e3b471f217900a4006b806bb01b780e220bc748892263834b01d26540e89d213762a13432f040214ad20eaa50e026d295038a8410a8289d244e88a7e093ba3599198e0749433f01a18132c6c6e0bc809bb14d70a79953f029ec45cf286e914f429e010fd0a7e5182c08bf437f05921d4f0cbe065f829f80a82127754c223599121c0cc703350349853d60b260ea529e802ba222fc21d42e790bcc993e5392299046bb0a75c0ea486604c4b0bcf05e581798187686a94665034380a181d260a403a1a08028b9f435d036fc1be6071105e3a4d05180c0578456b82fd810568422139d040142188a7080ea48887043f0a700415ca6f9291486ba46bb299087432a6e9537085415309091a42a0048e8673219d119d48cc70333033380d4206aa0695249282902992858b8a6a911160b1a0ea50b1a03a921005173ea99b46bb01ae81be6071105e3a301826828578456b82af8415c140914b4a5c863bc14084cce9b46128e88fb10570d76023f10ee856b882b88df882d48eb431dd1b4c0e1b071f042b117368b7205b9a97082b502b58178e8abf10570a87093ba35992346769e0802843e0443082b85e3a31dd1c3e8711435c035d80e180da6071f042b117368b7602dd042bc4a3c134440bc21e8088220ae131e04c8040ba26982ec4100110ce086e102f24f9460ba0d084b98447048f41005173e89b6026d08b205e3c333c88e49ab052ae8b17136410dc83300a43852a28ee603d72a43c3d8c1001173ca946426102618130e0efa077f83bb91de485a92935283254888a3d913f4293e42d483c9952783c3e0f2887895498229b8128e86d1436921b510d700d7306bd81c301c2c07204d1d292e133811998200aa458128e86d14369236991b4e86b806b9835d80d7806ce036f036681b9e06ba06e38249d124c88eb134a020ad4784042c22311f18445d835d80d9006e84f0b07ba42d48f7a82d4a8328200a31dd4a1e256911420a0cd0d9c8d9f435c035d80da20daf0383039181c3610dc44a3a23f80b84139d02e6225ad16e42898192f0401542b8a2c8128e86d14369236990da886b806b9835d81af60d8e036701b780de2070c06cd01bc01c2c06ba03900249d124ca83304758a1185090102a0415a8f08085826d1146203e391f1e8f3a47a5a317851780a9e463b231dd4d089f4f052d031bd192e86260655a66d82d481e791f34a8bc145f09a2c54f4a2f05168119a4d1c0a72533a832ac0b98a66e45b5814a943f42a7909dc272a08028c774f8c235d81b640e1b071f01c9021b8a8731338214a01514288c528788a1011fc05c21419a25ad0b9886ce45b901ae0192e870614498117008c8082b4475a88f85cfa18c019768bf2169f0b9f45e3a2b18fe64a118509028364b5922968195623e245b58a2041f1ca87e1e7505a907cd21e7950f81fe818770c76435421aa5198e0cca06b301ad818fe8c174b49040145cfa31dd0b70267c11e9a8f890b988926452d032980b8406ce46cf21b410d700d73035e01c081c3e0db6070501b80165405985335a10840ac07cb6147c0a3b14220251d3e308d76133822a28507896b2479d21e650b52047e1339879e87cba16a43ea41f290b523e9a0da28da6435c035d80d9c09274475840a83ccc7c614ce08d7606ef0386c5068078942d48f0f82e12676882a8401938f09c9940f41001173c8c7642a8015441eae07c103dd215c51a4c869446952331c0ccc0cce06b301aa80d62517e08008b9e53b02a0390aa0055102b8a34991a548cc70667035980d62063a479ba189929ac10054f9a8f6a13f7227e81e3e8f0a536883d7d4fee09474368a36990d700d76036701ae8124e89264475820ad205404804fe11f18445d899c11aec2207052d089101e8ea7ab0f630f0a5368810051ebea7da04a3a1b451b4c86b806bb01b380d7409274493223ac1056902a024003d1d4cd01ec63e30a67046bb02a280e4816b24f2482e1818e68c5603088cbb867d8347ce5a49c854da20b9e463b2302c13f4040153d501e391e768f0753da0251d0da28da6435c035d80d9c06ba0493a249911d6082b4815012013d6c7c614ce088bb06bb02968440e224403cca1e794dc84d7e4f049f18533827cd81aec06c806d9037180dd00dde070d81c684f32052e478322dc83e781732080296b245c309e184ec4a284047f04215124ca673022e01b390da0882b435c01af0099806dc03701318845d8119913b4061109f5040144a3a1b450da48da6436a21ae01ae60d7606bd836181b1c06ce037881c301b9e0e16035d01c80124e89264475820ad0900042c021701199115ea7625347013e113b42a7a1e4ea6e50f29040143d701f280f740752079d298d113f40a7b079323c3d4da20f8e539b8251d0da286d246d32369d0da886b806b9835d80d780d7b036701b780de2070c06e7838580d740dc703900249d124c88eb0415a1200085804d84d210c764f8c299c13e6c08bb06bb029682d64a20711f1232ac1e968b6b0cf3031fd182e0626240d0a7f051f01e6845ea8f37020028671100e989e173c8c7642eb030f8187e0621073f81d700ba20f974637235791abe86b1466383328199c0cc60344833f81a1c0d07069509c0514760c2b03d5218444d6e3cbe0800a6f744fd88aac260609be440ba10a4573c13f844f44e364dea26e80f4505280539899c0185609474797a1b450d7006ce0493223bc4d2c0a2a0f5526be08010426041788179371a2b2936ec31d90c748c734ee1218980c584726173c8d5e4358a331c199c06a10695015c5155c4bae1094084b0a2d224844a90592086e280ad24aa90f3456b096b4842a672859308a5924aaa02b46bb01ae81b3e13bd4f818363926a6437e449031ce3bca142a173e8dbf0388852dd4a767352147c1e8a202c0a6a04d78272920608d7606e301ba01bcc09f2488b0a9e8593043711aec06ba06cf837cc124e89264200a23ac3e30082b44a3a21780da28aee435c02cbce7f41ae0c8cc31fd18b431be21ee31be08fc0a6a2333047e04d7853284a3c305c32849a3822302a7a18ee8a6f133a9393863ba9a113e30a67c46bb019501bbc14ba128e86d1436921ae01ae60ddb03860385933d4259843f27c6218ee852e432002dc894344e4829748a8463bc17a8274418c91bc429ac633c28f83cd48f1d16e48f4e18ec8c7f46131f43863ba32980ca8166a3c924d7e093804a40330264b85cfa17a417b613a209288c76463fa359d1ad48cca0334033dc0cf07f42124e8d9e46cfa35cc1aec0dab070d8507c4ad44200945c1d640e929cd04a6d105a9311a12a40958052c052d8249d0d9c8d9e46cfa1ae01ae60d760381038ec1b560deb0705038dc1c36262f5319a507c1654976e3e9e8ffe1ffe3c5a0b2211aa1a749f4d1a770fff13162507c78b43ffc16540f1652c2a3d6851f23ff83ac81d490e928a3e437524f752ea098614a0c86ce46cfa1ae01aec070a070d88bbd2c3c1005173e8fff07d901f681dee0f6707bf81f490b5207c944750249d0d9c8d9e46cfa1ae01ae60d7606b781b880e040e3b06bf037281c140e2e071b81b201bcc0b2a054f297580f9c858c12f5820ad157c0599459b2255c16f4084645ef062a887c0c6f87ff8979113f40f2b478b222e8114e119a18ee8fff12ec2190014de04ea12eda255c49843c5a0b32859a42af062a863ba8f9464bc15700b7816660802a50f12b4896610900048112da82a794a208c77423a0249d0d9c8d9e436821ae01ae606bc06ef81c701b5606e012dd829c9196e96be18ee8a6f064ba968d4adc0b7a12b50de65297a35d808e80d9f124f045612b525a34537894c508e8092743672367d0d700d7606c501b212bc418983284958108e8092746cf21b411ae606bc06d5838280e4406e04aef09264367236791b3e86d0435c035cc1aec06bc06c5036ac1c1407220364037980dc02584153d0b73456723e41f1d08ea3e570b9f463ba23a84afa8cb7064ba2de92b2410054aee8a6f1298a103008a293fa08028b9f463ba325d4ac08b7a04ad294f4107c48da0802883e088902729145e319e1c76a294435c012000d9c249a4a7a0bc742fb017e84e7c100518eea512049321b391b3c86d0435c035cc0d780d6f038301c281c760dab06db038280e4406e00415a325d173ea543047502de84a7a0bc742b6017105a7c2ddc4a8008ea12b504a8045387cb9223c06290b3904d92073056a178f0b9e463b230f8187e31be18ec8f5703e081f109e6431dd196e94b2080286f1481c0de68200a31dd4a24092643672367d0d700d7606b781c180d900de603800386c10568a9e465d02d3d10b60ad6128b22dcc2e6430bc08cc8469422a0b278200a1200450820ae1c3e8711438921ae01aec0d7b0367036981af48a9e11d4249e25bc2e7a09288676069b824dd16fe168a0a6028aa117c119a211835be0d8010c20d020d163e890c76504c8ccb87ff823a8124e86ce46cf2367d0da086b806b9835d80d7806e2070f838ec1b560dca0705038b80e4406c806f301b80153ca4d0453f828f81e7ea3de458b828f80f3407a209d824d582b60430879b81d24433822961e75056a169d040045cf23ffc498a84c204c30261c1dcc0ef7477d03bfca54492ec47f80fff49790b9f463ba30bc13cc84f04653932792168f3f91ef22c5c492a89fa121a290e44878057a125702569495088a71e1508a71caf0c7745bb8325d14de04ea12320f0685cfa30bc12b4a2b34326092580c748c4a0655292641e0c8610492922f6c09b0272a173e89df060d12368e6f8c76922f09160492292023f0630ee1ed4248704ad28acd49140f5f44570f0a8f24818e948941e6a18ee8b7705bb0325d14de04ea12320f0a922682e7918eea47745bb8325d195620f342e823f284ad28acd1134064c0e79a46fc48d2246c42c1032a91894816e1d4e219c114b0f8e87ff83058187686a94665123985cfa30bc16ee09571229a4c9c27842dcc12b488a70f0d0c3b457da4750354c7b350c120f1a52298229c4ad431dd16ee0957064ba279914de13aa0eb2219c114b07ca85cf22e7d18940c4e0655218240b388c3b488f01aa1178e8cc702f8110f9200205b863ba3cbd486c3c6a18ee8f1743cb229bc114e49fe486410ce12b50c7745bb82dd8192e8a6f1e4f0c7747ff83ec80fb40eaf07b383dfc483689fa0795a3c5914de08a702332325d12b484f6065389e685cf231dd1ffe23ff46af21ac1198e0666035081aa81876a40642e80305841e687ce478b232ac115c0c9745bd895a863ba3ffc39e6907a0326042d8795c1898e7e418e918e68c4e47810b1711ef23f6855d882b87ff827e827883cae1ffe0f164453846a86bb23f0913a08f0112a41b201b960de60233213c109ec2a7a0bd08a1a46a7233383444332835b419303fcc31da180e488a18ee8e1b071f042bc2e6431dd0d9c8d9f4830a1ae01aec0cba071d94828254812b0992c17042e648f2d1aec0d9f0493212c812cc0a9e49a585cc86f30386c153c896a0b9923c546bb1f18863ba37981c7c59160802842e090d0b9f463ba3ffc18ac0a46114d08e79177c05e0032483ecd476222c90f5305c20b4d05920b9d23a111d3886701f2ca3a3462d83e9d0902092651230d9f854788e8d18b623791f4f2249451f07a185af03e9d46381e86467e8a8f02a508d411cc4249d46e6249a18eea38945b3816d0465e22c907a7a8e2d18b607d14240824994412169a44928a3e1e7d040145cfa3ffc46e4898a026301df12010871e5164835cc0ee486ec0a330fff062d81f4909020926436721ae00dd40dd723dd22a520550b9e5164817c8173c8c7647ff81761449286a2451f033280d5c0656062fa2ce81e7e8661080421c791c7c8d7306bb01bb01c7406ba06eb01e65080285040783a5ab926da04da099e882b85cfa31dd1ffe062407db28b241eaca34545af03ea946383d1a467a8c5b07d521204124c923d0a35233b515688925147c3d1a4658a32f119a03ffc460c8c5b05ad87d282d902d7843380f8f518e0f3a87ff83ead16bc8c7a18ee8fff118da2d9816ce0fab42e62386d1aec0d9f049328b241e9e848103e8a3cf9147c892208028b9f518422628098c231211648772849ba14c080c48c290902230c1de70c97471da1ae0ec8c8921147c1dc2124c923d146d2303115683ffc44928a3e1e7f0b9e463b28ab40bb086a146a3a331c199c068606858195845e2219c1124a28f879d435d81bcc0e3e249b22ed116a8926863ba190094548b5945920c764503831fd4492864c051f08b6445ba86d146d321ae01aec06de0388a2d38200a1e6508fc08ff454506ba46bb08b1c3ccc249d1b3e8d76452d0b9f463b231fd4492a2be051f02f1d180c09cf44db0799851da28584cd882b863ba36981bcc0e3e064ba11f80a6c094742548a9e8200a301c09d089cf44c70266c276a082b426d079986bb01ae89dec31dd1bcc0e1b071f02a79216417320be42e7a18563cae0800843802ba220ec4dfc249d4548249a08fc8a1a080284804511228610570cba17150c76463ba18440cac0cbb08448c7f85cf21ad10ccc0d46271d0b2620650591275f0401471da38f90e4086b806bb035ec0d9c06ba036a0249d124c882b447f011d04a3c18b9124c35bd0d7486b806bb01b381b4c09274493223a811fc251e080084360573a15d10b14083708c30400424a23ffc11ae08da024c81d581d5e875a075d0201c1016092b10fc01d4916be225e451b82e79449421d308dd8c73911ba40211c7686b803670893d124ca1c01124a894c3e9e31ce0c5c0c5b074b2120475542e791d0c85200fa7831cd0be421d218ed0c5b031620f38593035d8812c31dd1b4c0db206f30386c1c7c0c97453781704210a0a9e4a0f8947835c0e1f85cf231d9443885f2032b017610d428d464663819980d5006b4061da31fd0c120c170753a16400b70055c02e721c311c3486b806b9837dc1bf64656441c0c3b510b02e7925d6a09a18ed0b9e463b23268184c05d84350a331c1abc31ba3fc62e7a0c2883d621141d26145c853a14570706435c06ce8535026bc20608d7606e301ba01bcc04f8454f213a50a58101622310a3a144f051e0e9310b00b9921c7461302e7918ec85d84350a3519198e066603360336c0d200d2606af01ad041f6854010eda841943b80c6e432b031fd182e0450055b811890b1415c643b231da18eca1d8464d13cc863b231b90cac0c7f460b9f7e851ba1d09079a18f0e79c31d939e6960f064d018e91abe8cca0687028583a4c2e79187686a8466381a840bb0a1b2451f0749861da47590d54843a43330cd6863b286c841e6863c0e79a7d3c0c748c4e0e930b9e463b2174039e6a1a2460b832680c748d5f4358a3328199c0691069502adc17cc15c6187686aa433301ac00c7486260e930b9e463ba85d10a4c0a4e052781cc40f6c0a9e433001bc91ae60dca10ba886310ba0861618eca0f3431e073cd430c2079418f205c173d21750e79a85f50c120c1703d823c2d1154279a173c8c3b4355219980d600c7342fa081e4919c28f879b4100109288b9e507f2223c08900449039a039e81cf607400403020280cc0214d42e808544187686a94355233280ccc0691034b01a500d60214305cf231d939e68c73431d2326c0be8057e230f0c7650a1873cd1934816e173ca14210a3017610d428cc710a1a0fb905a84759237e8a3e0e5d2134094a830ed0d548666066b01ac0426c85400290028fc08c410ea18ec915341e70b9e430488485425405d84350a331c19b6046242a020fb85cf22f2c0c140bca0fa784f480c748a3b030a200285cf2841917960c16030502f281cde8e5742c9022a808d48d8e46c7a1ae01ae60df706fd87d3c27a40af3031d239c90b0c852005bb0393916bc43ce173c85d84350a331c0cd420fb4290028fc21d483991f0c066041f3161039e720d641c31f4f0613083c541e881e6182e31fe147c1e72409a815e0d6831fe0c2820eb05cf248cd15cea0b5401f0aca1063a803541ac0a3b40af0b9e463b2302d065421280832205e173c8c7645f3017c80c240ae7463fa34a919340cce03588c6e86b321ad1198e0666069303518fc1c331919968cc7033301aa025d430ee117e208a105d01001173c8660061da48cd23ac86a84663833180d420acb02ec2156093842e7918eca0970330082c1173c860a05e582f283ffc15d20bb086a146a32331c0ccc0d260356035780d680ae75050a18f02c208a3b0565200d863b231fd39e68656051f018a0637417611a8c8666035a13cc85cf231d90c32061202f902f9815ce8d2646952331c199c0d6603589ff5902220798975a1001182c0aae02b8a1620084c0afb441708178235236391b1e86b806b9837dc1bf64d5208008b9e43300818d0ba01cf345f3017c818e68d5f435821ac519940666066701a440d540d2a061da15c5182e0419156f0c7650268815d0c781cf345cf2816917941f4f0c750c76461da585035542e7918ec8c7f4b082331c0d421b7b02ec218e921fa415e173c8d66435a2331c0ccc06a806af03518228e30ee0a820a7a0ff9028ec08008b9e5014830ed0d5086a943552331c1994066603508352c0d281fe0420c810600ae28acb02ec217a10c286dee204a90ea124d040045cf231d94030841905e587f811a4c8d274663833280d420d66034881761156e8c173eff0b9e4fa7830980c28200d49e922b280c14057142ec243f869342e7918eca00202ec21a891a8c8cca033301ab80d680c5f3feb0b9e430502f2823cc31ba18ec8d2646952331c199c0d660358831fd0cac31ba227631ba1a4c9f4d0d29113a46632332d199e8cc70333019a00d5006b403521f20863b2305c184c06143f0b0c3b43542331c0d424bae08008a3e051d828fc3f308cc7066301a681a6e06a106ad83598102e8594021307f3c2b8c12c049bc7e110b600c263f75040145cfa249d0d9c8d9e46cfa1ae01ae60d7606b78387c1afc06ee06f3020ad178e8a9e488a884685cf231d91ffe05d8455702f2c0bcc0c3b4354a1aa919940666069f01ad80d600c6e432b031fd18be8650482722dac16dc8b7e0252017310e188e1b435c035d80da20dbf04a3a4a3cf8c41001173c8c76433501a400d5006ac06af010e91876842602b8a2f2c156e8c170314031b90cac05f20fa18c7f851f076285cf215d125362b9e0bb0861218ff0b9e42ba22b9d156e8be6087f86908faca10d83ee48cc7033b04904fb7c34982c20105139e70b9e463b21a843ec605744695233380d620c73431d219580be46dee08008b9e48df820dc0bb088c74337219980d280be615cf0b9e463b24e34270c063a461da3268179473ce0a400a3b1d8d0d5e43582331c0ccc06a106b301aa8f9042e7d18ee8c0e030409f384d5851685cf235990d688cc7033301aa01a8c438a173e8c2f05c3012d02d6404e92ba5096a09cea29b8797428ec639c2e7d18ee86220623859a85cfa2f1d133c444a08028b9f42cd216650bdc1f2204ad220fc0b002b1e18ee8ca60c550b9e463b218509bc413482ec41a681a6e72a621588b72192f0401435d0367c124c8927447d90528f820c7f8453823a816e6467618ee864005bb92688258894782541ccb863ba7698216c7b1e0d700d8e277b0c17187712554493212a4277a8c774364a43110d78065421df0d6f0368900d8200a2e7d1b1c86c8435c035d81ade0e1f06df8273d09d0899a026602f1d136e20ae080293e246bb01ae81b7e09cf427421360a35413a1234411aa16ac05a91d9f055002a88571863b21aa10d548cc70333035980d600c7f431d231cd0c4c0f3703cf2316cdbdc2e7918ec8c3e061f831c90cc046ee295c0a9e4954a379d117406bc3999070c480d9d06870b27af11ae635ca0e148e16435c035cc1b1c06d227891032492f879401aec06ba06df831dd3ce21e9d064ba29bc153c9ea1470d21c391ae606bc037701b240a5c895608d505ce45cda12b0170c79ca08028c774f4584a3c3a0c05ce432a073ed16ee0a9e4368a1ae01b0c0d8e0234a11a913de1316115f05ba02e721c310e1c86b8035e01b440d9204694235222ec8a141005173e8c2f0547819842010871e4ed3235cc1314098b02ef0373c0e3249be3ba4251e3cd4928f0e83052c90b9c8d8e48239cfb863ba325d14de0a9e429604310251e52ca3b5a1e404777a2d7c20648d7606df928f863ba325d14de05c1054f22e6d0a58070c486201ae008d286d127c10e3b439021ae01af60d8e038601b5081142e791abc86b04663819980d4206aa061da3058975c769820101de342d8016b03b781dbb4ee1878713c6a06603c690b5f1f2f1dfc46af2357d0d648cc70665019a0198c0676067b01a100d12069a069b81a841a1c0ceb089f016503b7a1d9044fd829d814f6786e16be1d9a0800849445cf2742d3bfa862606130176136041e07462f0281c276a8a164265011c409100817449ba109093ac10013bfc0a0709daa285909940488040ba10982d0423dc28b41850ee7c31d93b8486a146a32351d198e06660667019f80d0c06b4068584f310800852a0313018e90c70860205ff03178140e13b5450b210704cb431dd2064925f0edd035d8192e86ba053787418153c85ce45cda12b0170c10c404a3a52c80da2852e435c0ddb863b216b03b769dbc063fa35990d688cc70333035781a8c1dc245af87ba85cf276f40c748c73462710fc8ed78b9e85af87ca85af8f8f8819235d80d741d062a990c5a0479018e112368a0e14550b9e4bf722ff817f417620e520736472ba769816be100839091c4c1d0d0e3b471f21c810d700d7606bd836380d7406d427890494463b215113b2a0c7f42988299c140e59220c4c13b5431c21438503c1b78947c31d918561cf4431e019300a540626031d235791abe86b043592331c199406660334033180cec068c0350834381a3c06aa0675873403ae88c1702c60c3b824a2754c0ec28e5a0793a44f83a168544489d029781e4c8f064455011a91b1c86c9435c01af00da20e3b06f384020153c852c04a3a431112b605ae049ba14d10f288471047b891b8200a2e79173e8c2602ec217900c141057490322c6816d61d43455382aa80f7890de24d51d3303bc03e393a6e8d8e4364a1ae00d780e3b03870402016be173a08d288bb03c424c54a59473dd1aec06ba0e96811a93a24552e18ee8c2f06c72363d0d9286b806b981af00da20df7071d81bb81bf60e2e06f381c3815e61008064ba2e6914de0b86054f2251d3a1a052c060f858684550edb8200a2e7d154e055439bd08aa022a052e820024719123c94d842391273838621c390d7006bc036881b249e2415700b7016120e18173a22883c1a189c73ce18ee8b77032a052b84a3c1b2027c4845408d51ce205cf231d939d00c7f46b321ad1198e066606af03518271c31ce173c8c764309019580bb09cb518e70c764627018e9279c357a1eec8b5f24cd0494489f0151114be05320503824dd08e2285a13342f1e18ec86a106b319dc82002125111ae08da142d06c908d304aa09d7046a8200a13a1139e883e201d0b9f44e52273d17ae1cbc4318843a52d5c8d760e490b9f461782f1d0c088e1f435c0714851f0c73887c06a1824a231d91ffe0a4a04970126009744bea09288c7645258a0783130a1a82ca05a085cf233ad0cd005f203590c7388ab0c76820022e7918ec8a8b0d37271491cce0e9e03e0820380ba81c86489f219d919dc86784663833280cd00d5e0340035a80c748c734e002316818fe86261e6f1c82029087a48c8118fc83870b9b8e2f071ec0c748d5e4663833fc137670fe137671d22a968d8f4879a35cc16ec045428b50c76479ba189838ca8a5f0e368479c639c31d918b40a26063fa3599198e0ce6068d9b0d863b226ad360406804639a332818b4450618ec89fa04fd826ad36040680431d231cd19940f37462d0359c8cb470e80c748d5e4663819d819fe712208008494446b811b048dc2e79387c0be704dd87104227c0c2b360504004405030ac4d5c1001092888d7046d1a5982002125136161b754e0e2235c08d808da03ac870a43a4c1630753c339919d68cc7033406ded0d645b9218ec86260d40014250a7c091b4673233ad198e06680350835980d64677237d0116c020026fd80e5c1bff0e07a44f919de92f243330212c10dc4a0208009c0a4425810a0253c26fe08009c01466381a082034886e09820205d25c026ba19fe0c2b135d040045cf22fa8230609a60639a205d0d62886e259f040045cf21898189c1a62080d2212c17ce0b9e42ec21a891994068008e609ae82688134009a4116c0df0a1898189c6c6637688a77025c025b837a88cc703410406910dc1083439481cd03796396a0d0806890dbda281818b40c73451521ac509144b3e18ee868206af0406926be043104398395d1ce4873648ec816b831f88d8e4364a1ae00d7806d1071d81c38173685ce42e112c2820021251173c8c764dc9a2018092c1ba00639a289818b405110dbda331c19cc0d1b048da151123a6064e26f70c7646af2357d0d608cc706650199836f68d17068f018f00a620a570a8904004dc5031cd1abc86b1466383338198c0d0736ef0400463b2289818b405110dbda331c19cc0d1b048f2151110dc064e040ba4a2463fc2e7918ec86a106b31886840ba21b880d46d0c0e5c1acd43a481e80173c9b67489f219d9198e0d5e0639a2fa818b4623a173c9b5745f50289818b40c2b0200231d935b48c4b063fa45791ace884b066501a004d5c2e7918e68d5e46afa1ac1198e0cca0333035981ab40d1e0da4a297c17ce6c0a18ec85444327031fd357691450c5106260627045b035001b190d99845d008008b9e42ec21a891994068004d5213591096486608008b9e429f06c6c36428cc706af031cd17d405d8435123519199406660340033bc09ac880a227d0400433b033fc227c880a08e404d4820026c3c24a42e7918ec99e6063fa316818e68d5e466381a8422e8176211ae08da0a1305444507891b85cf231d913f409fb02a1029d814f61a7806059afa8200235790d648cc70334033fc19d61a8613570400424a22e7918ec9acf43130312c1936072e0d66a6b6818e68d5e46afa1ac9198e0cca0334033180cec0684034481a8419e60ceb050301761145489a704790205d33a024de08008b9e45f5028980bb086a143512331c19940ce603401abd8d5586b300a421e6608008b9e463b26aec18fe8d6646b3a331c19940ce606af01a0018e68bea0513026ad1096247a173c8c5a0639a35791abe8cc70665033fc0d08068906ad028181454847a04d5a1740314431d9353c0c7f4d4fa316818e686b24334033ac352c8a1e0507091b8d4a0b9e85cf2359d33cc0cca0d4701a0018e68bea13550b9e4d4206a3818e697ee45f501a8925be26aa08008d5e43592331c0cd00cff06758135110960428123d0b9e462d031cd17ce60ce18ec868646872331c199406a106b30357ccee41001092888d702360236812368ce743a4a33281a1c1426080084944d2ba102811b407590d2d01d250a420e964bf48679882d431d90d048d074663833380d420d66035899dc89ea874989e58749862713cb820021251339a840904478112008920e7a040302028092c092f0ceea1cb9173c8c7647ff8676433b419e60cf3a18f027aa86260295018e91abc8d5f435821ac50d648cc7066501998199c0668034481a480d300d3f0350819c41a1c0691034b034f80d6c066e068f01aa819ae0d2a06758286934048a760d0d231780c5c05c00d0585d885cf23ffc0a2c88f7024401700341605d8461b047410b180b9e457da2f9815ce2ada173c85d0030504775240c91d0455702bdc0ad22c5a33f8860a082ba4775240c8af723a10b9e42ec218b833d20544450d8247933e00c3b48e821638163c21da173c8c17055b8186817cc046202b88876853b8243c28b44f3063b42e791acc86b44663819981abc0d46031d25df8639c148472fc5fb863fc4230368c27ec26f431d90d048d074663833381acc06b1031d2640c639c62cc20042e7918964e3a173c8c7644dd8148431ec916c0cdb01e651e6e0a064342234291a168cc70333033381abc06b406a3818e918e6862e062d1886824a26440227c19a54505828280a52063a449ba35790d648cc7033401a1019d60a074479091b820021251173c996a4cb923168322c85310639a331c1abe86b04358a1a240d420cca0333033380a2c8d0e068f0335c1a5408f2023d023dc0a8889374a6c227e809fc04a40238810c414348c4e0cb9a2a7c0aa0055103bb010101ef4879143c3221d90b580571458b863e8c7e45fec5cf41e90140e86844685a331c199c0d5e06a397ee863b26580140e868446852331c0ccc0d5e035a0465831d4100109288b9e463b26459198e0cc6067b01a240d420d66063fa19300c4c063a46afa1ac10d6286b2466501998199c06680338834381a7c06b6068f0335c1a540ceb050d211c408e409374298023c820308516448f213f818ac0c5e0317064b10aa005510407021d90ae2858e061d11d0820022e79102e913a02ec210900c1404b0490322df816d606110c8ca1ae00e180b9a42e6216b0164c3e3e18ee8e3b072314aa8673035780c748c7345070144048dc31d90cec8cef433c2331c0ccc066806af034281ad4063a4639a281d0c4c50820d9298fa435e02dcc877c4c350b8447b6204a9189296506c9486221af016e443be173c8c764c10a27e80a840a76053d8302c08008b9e4c28062140f32877003ce03cdc26028f0743c7218b818bc079e4c66818e91abc86b24663819a0198c06a106ad85091258a8ceb02ec246980c1411dd440ba10641074247e173c988e0c632331c0d421424462585d8820021251173c8c764673033c8316005d8435123519257e8cca033301a280d6812f4063fa24dd1936047004a7a20b848fc100109288c764625831fd1ace86b442d6033280ccc068a03570332c25e80a27449ba4698102e8470048fa10c42274082e079d2253d164c0b6b0812a17391aec070e435d01af00d9252ca173c8c764677a19e10ccc066806a3035a8224017620800849445cf231d927aa0c7f46b32359d0d688d6a4663833280ccc0668067301a181abc0cf703450332c1a8c067802852142518e68c4e0238811c82f04093744ad84bd01e9407a4078f21e110bb08817462d811e01e9c891e42d6010c42274042407a5a12c1164c0b7e098682e6d24d652ca08008494463b218f02fd207a403cca60a9195c0c570c1985fb90d4286a246a321a91198e0cca0333019a019cc0686067b833bc199e05094238811c82fe424de173c8d5e46afa331c199406a1068701761189c142a173c8c7346af2357d198e0cca0350834382ff8142a09288c7648b605f990c7817e903d201e652dc28cc70663019d819ec06a1089f05fb91abe86b04359233280ccc066806870347819d618030284a151108e20a67126f049445cf229cc0a5209374bfd04f2d189c06120bb10400463b211c8102e8478048f210900cb012c2102e8478048f2109025842e790c748c7346270315c2ec414c418b4104228490b9e463b25f21198e0cc603508359818fe93d503cca3cdc2dc08a560975a100109288c4b0305018e923ba920646afa46fd15ee04a60665047190d22113a020c855a85cf231d919cc0686068d81aa00d580d5e031d231cd189417a4462584f540c9c161043cca3cdc162e117709af817610f3c8d4642d60199819de113e02a22144812368b1a02c60237c1e7491f01e770494463b231fd1ace86b446b5233280ccc066803450332c1a140d46033c044f82f041749049ba5e300f32974b4294811c4201615122f0e05444b33830ac2ef81e3a14be05120bbe0246d08e21e3a173c877603b821dc9189c062e0bb10400424a22e792e920937425205d2d26be062e0bb0015110a24091b448f220bc08e20431031421e790f380f3705e50205d18768847058b846e40b183cee09288b9e4b338252c0f380f37048fa17610862113a05e503ce918768b5f0593040950b180d76079da1ae821e6552e29a685290f330b9e497a01e900f328c4e08bb85d8820021251173c8c76426082618130e072803a203bac1df40ba605d505b710948172e429081dc51dbe96e049ea96f48aa88462128b20b9f463b25bf0153c86f146f321ae01aec06ea06eb8387c1b7e05040b84831fd2dc28cc7033b05b80227c077144d785ab90a308c560477831cd0d648668067582479086209ca4a6e09cf824a235991ace8d6a4663833280cd00d5e0345019e018e68937462b15cf824a231d914d416e90b78077184ad2119908ec52be198e0d5e0639a316818fe8d6746b5233280cd0068a033c16dd8b71a29a8198e077146af03168639c553c23ec1dba2c3e31da09288676034484bd049bc5a0513f40a76053d81db91db496920aa882e7d18ec96be4663835982848154f063fa1dc5195609af0b59235d80d740dbf038885afc139489cf4b5722668a6dc424c200c1a181abc0c73462b05ab119560c5a03b8a26bc14d416b246bb16ae863ba37981c7c149b153d0dd606ed15cc824a231d918fe962e46b3a35a908620cca033401a280cf00edf4284a11c40910093745138256c0ee2894744d7829a80da294ca035c01bc454f431d90a420771476fa4f5428488cc70343035780a128c73462d031fd2c5c8d67424403328960431d92c8c95510b37214f814e6167146638596818fe8d6a4290819a00ee28edf433c1667863b235982cba31fe2cac0c76463fa5969198e165b42989657824a229cc0a521424449ba331c11e40ce606af0486c48dc5969198e14242caf0d5e0639a31680a421dc609288d6646b3a35a9198e0cca033401a180d140678029081dc51dbe92f40284a11c449bc590c8c44325d0a702a7a09e816114aa2a10c42aa2162e4b0f214a02c6e0c734316016b0779412511abc91c646638252c0cec154f049ba4f7c54f431d918fe8d6646b3a35a9198e0cca0334033981abc068a033c018e918e6913e2bd70d5e22a70c764b09044f82bbc8cc706b3031fd2bbe0544468f219980d60454e2bc831da2aa25832293031da18ec8c9e032711bc824a257950a5016054663819d82a9e57de09288c7646af031cd0cac0c7f46b3a35a919940668034501ab80cf015f1054f21bc50d7006d104a3a256caf6c125127da0c5f497a024dd0a523b7e092891f4048f224dd25e847de14d457362ba6563e0cec86784663819a01abc570a0cb231da09288c7646730346c1abc091e42a2231cd12bc0512032b14d3854515cb827d213e117e630ba25e815460ee309af02820519863b23b7d2b80913e44b7055280cf094d80334031cd1ad4457e09288c76476d229682b468cc7067301a181a36050942a2211c40cb20c7f46b3a35a9199406680345019e0126e895b097a02578128e8771448f226bc0862532a09288c76463ba19d81acc0c7f46558325d0e408d7b036a0251d12b609374238814251a1c8cca03470357c9d6431d91dbe9589466383578229c559a18ec867606b3031fd195615504200a125118ee86f1437921bd10d700d7306bd81b440e040e3b06cb038281c3c0947464ba256c16e4093742e6211c40b8413cb4595031280b348598421088ee824a231d90d0c0d1b06af014250a888c73423882978195e0a9e463fa1bc51ad486b8033401b440cf0094744ad893789ea8edf854f2297814d414240ee30b720b9d14eb0803113e448b019d927701426135e1466296814ff45c78462109e8150f0a9021ae00da206ea06eb8387c1c76094744ad854c4153c8de646bb036fca74431d918ee8528076d229681dbe8c9749ea816b019560ef2463fa50001ad494d34334019e089f436380dbc06f1054f23b691dbe93d502d603bc92800077144d782729299404ee04a3a22ec233431dd14bc0a8a0537029bc14d4094743b8a1b450da886b806bd81c840e400c974326142c8200a462127c48d76035d036fc1bac0dda0388853a114dc09474368a1ae01b1c04694235222e813de1316105704694235222e8911c2e7d1dbe850409ea816b01de4940003b8a26bc139489cf428ca2f5c0bec2f1e2770359a09b013e209288d5e48e32331c08e24b2218ec8c7f46b32359d198e0cca068d834680a681512173e86d14369236990d700d7306bb01b781b9e06ec06eb01c441394850404cd027580a328bc742fc09f285cfa36fc0e2248ca16be4eca0b702e6a080284694993022e8415c29b811760a9e49a48469865d8c9783160c7f8a4a01110a4d431dd0d9c8d9f435c035d81b5e0e3b06f3025ad153c8b86052d0c9788c4216c0a0dc1aa01abc0c3b464d063a824e0521920108e3b471f21ae01aec06ce035d0521d08028442043d882b82d813ea894f948483540c3b8a409188871f0492c8564100528d2044402d8050f8124c86ce46cf2367d0d700d7306bb035bc1b9406c8076d214b0114e0466454f213d8117404f04266082b847784f940888516e1ade86ba435c035d80de210ac42560a9e861da18e918e68656227705b028b10dab12b5052c1db5143e063ba3b7d27aa1438054f212a409580a5b02960249d0d9c8d9f435c035d80d9806e206e7038ec1c3604e9064ba507c0b98865c09b984868378a37990d700d7606b78367c9f5431d914bc0a6a03b8a5091144e8cc703452357819940c7346b3915f8a122331c0d500d5e061da18e90c120c4a19550c764344835980a288c5a18ff0c7742560296c24ac173227600edf49ea84fe0124c86ce435c01b441b5e06ea06eb81c70128e85040537050201de485c2045d896b863b22ce828000771428d24db518ac0cab22e10c76462f04d7d1abc8cc703448359825ea1452080288ef09f284e90128e86d146d321ae01aec06ce035d13d7852f029a827221dc6080289264493a4f9408e820ae11fe4f7614de2a7a0998272a0d900da624dd08bb128f06f144ad90df83b8a120014760ef24477823fc9d0c20ad11d6249e0c4c13b549e4863a863b22b280ae28d264663835980c2831fe0c748a1746afa332868741005085c042c13ed04014234a11a9117408bb249f09264493a100508d2846a421601078415c331c3434100521d811a6147c06260295050a858d0eee85b58650851f0edf8455046a8364a48b42e7431d9147c0529031d231cd0a88862606578c7f847f011f81de4877149afa317821ee28ae18ee84b2029c024990d9c8d9f435c035d81c760e1b064ba2dc82e644d7d18bc12c61abd05f20bb1040046af21ac10d628cc70333033389b4410010d5086aa46aba331c0ccc06680663019d80d280cdf26c90c7f484705d884cb0a1a863fa415c975c20ad11f6045e12d709af13e504d9178f08ef025881459133e27da173e847e028d214610bf4319a198c06760337034a8102e9080092082b9d109e231a14760c5e18e713580f1910a91b1d08a602c32465023544c9908a40d8f483e89e685798586886e235d81b3e092644b3012c817368a9e470f235ec37a4379d0d781b2618bc1682173e8af249a0817a45e3c25985cdc2e7d15dc8bee15e506b10c751008471da1c810d700d7b0367036a80da809474455811d012b485c8124f0d6f435d21ae01aec06ce038603698124e92c70b9d0bdb183d045208d50927487510ac863ba1b450da486b806b981bc40e1806f0054f22e6d197429ca139491121375083e13950d6f435d21ae01aec0d8e06d3011a9114e251e18ee86ba48f6a35d80b820da6071f042b12496251e24c6100208008438259d0c7346af2331c0d0806890503051482808e57824a231d90a4806600a891296102f053118ff08f202980a27833b233bd198e0666034103518256426fe184c17620d6849de173c85f113570cdb466f2331c199c0d66068f849dc2a24199119941a02198c8ccb4667a331c0ccc0668035401ad00d48127721c50b9e466da4a55198e0c16221f10f9137f086a102f0400440ba21d9198c8cc70cd50676126f04aa128f10f60a290684034482818513c251d0b82492e0d14289e080086a246a3a1a9119940cce033401a281a160ccf040ba281808f4289e173c85fe250904944350a3519198e06660673033bc95142a790de28de7435c01af024a406c908d50937489f023cc48f4140076d4341d24e4247a0a003c3e17960be60bb10b9e45ff82fec2ec4116449bc336d19be8cc70334035981aae4a0e08028b9f4262026284e5422d846342ddc9434420435a4471c33b435d8388c2e282e644990856418002ec449dc61dc35d871f4140854f4332c40bc492c4ad431dd128e84b405c302339192e85ba115f0c76465f107b85bf84b0835c06de823c081786670cea84d784f882b30817861709f284a3a22ec234c18104e7c48b4364c11a923282c2a17142e6a08a82c2a20648aee46bb0df384370219c23fa9183102f06f146f3a1bd10d7006bc06bd81b440d920e1e204505c1192f09274875103286bd87128200a35bc0da2082b42288947854f214d864bc2ddc64bc19986974100511b6046e0248a14081b3e8d760364046a824a225c812de24de148c42a20d9c86b81baf1061124d04c9137f0696069f02dbc57fc44485e3c2dcc4a3c28188c2c439461dc13a122240c07178f0b5f055f0aee835e070e85bb10f38200a38ed1c7c86b806bb036380d74046a4453082b86030bc782e1094784a3a325d0da88d7b0e4106b81c770a0f0c75084e102f040045cf231d9080c080e060582e790bb0913f0350a1a89123c8cc70665023d808f40d5e0357030a88d2c31d90c748d5e46afa331c19940d66035b0194063fc1001173c8c76440ba302c89bc16307bbc23cc8f3431d91acc424219cc06ac048fa11c4314415700b7047860a08146a1ade86ba435c035d80e180e3e20b70c2a22df0c76463fa317d1ace8cca0d5d059c48d4a1c11208e41960c7485e846afa33286a5c3ffc0e6c8b261cef057448720c3b86650696833803578229018ea1ffe08e745b7014a8328431d91854107a48470c7f8350907a866386a886af21ac9198e0668033b033ac227c247e173c85e605e5818e921fa30ee0d202ade0b7005ac0200a42b11aec06ba0415a229808d48d8e4364a1ae00d780e3b038710aa86b98d9a8856216711aec382e08f4469218be31ce11ec317e198e339a21381b220800883a041d81424314411a912b48d8f46b98dab84a3a2a7921621b460c4c31fe15e616122166363e0a0208aa0235236391b1e86b806b981b441b561186128f0d760d750c2b0edd0ab70ae30b7612b50a2718bf0c2b1cb50cc64663917785cf231d9187c075c031d244e91abc8cc7198d0817423c093785cf235780be431ce173c8c7642f90184818e68c7f46af2331c6b342e79181631da102e88f302380937863b2331919968cc70333035780d680c73432b0c7f863b24549198e067606b3044f818fe891e4675a19a00d64065618e70c76467303578123c8c73489f219580cf08c7f43340d6a862708e7831d22f282ec4448463b422a81b1c11aa08a8251e1ace31fe1074205e184e44b2092884b804b70937864d0c7f8200210d010de205e173c8c7646632332d199e8cc70333019a01abc06b40352112385cf231d919cc8ceb4663819a00d420d660359017610c748c2a06258c7f8266052e85cfa2f6888cc10010864086b102f05ee195509ca427c22758274c13382974306c099c13ca173e84e845f789ca835085d885650ae785cfa4410178e84d904e52273d09980beb027489f285cfa158813360b0b42f484e882ec2331c350c43803584316c2ec416e015e62c2a199c341e198e357a1abc8cc70d130c774617908b8364a43110d7805ba038705ce86d30947825888ce821608be8364235d86cfc2e7d0bec0beb1977085708d30ae743552199834a41761182c30ee0ccc1aaa208e251e0f7888aa1e1d0c7746d3037981c360e3e08562251d1736896a05c302a790ca8325e0f1888aa1f3d08a7022a0788885c811a91b1c86c9435c01af00da2070e215d0c7746c721b250d7006bc0368838ec0e1c0947464ba2e185cdc100510ac424a1aec1b2214de325e0b9c908f16150d731bf70cba192f06b80de30d761c370b86192f0947425a0b9b870d838f82010173a0d70373a08028b9f4262039580e8c0eea077b03afd0a0404440819227291aec36fe08008494440ba24dd109e096f118d0a5f051d0a2a821e01100415c2ab857dc30a863fc41f06fdc35190ccc1ad20d701c320ca4307e132c14260c98325e173c8c7646059077847f014e04b5c1001200a12520ccc332e08008866209f060c18770d731b950d731c350cbf18ff0b9e463b2302c834c2e7918ec86764677a19e1198e0666033401aa01a8c0d6a0615031fd20ae0c270bb1049447ff83d9c49bc12f0097c251e12e4089b118f06ce46cfa1ae01aec0e3b070d840205cdc125118ec849a18ff0cbf03050c3b84932249d090008eb1057043602ac0574821b0817820022b38167c884a15cf046a44a3a36390d701b460bb088174352219a0667c331c1abc31ce08028b9f44db82fbc1056842009d10c160af90c06139f06b806bb035bc1b3e082b42400926871f04020812c10051b3e0dbf08152249d0840272a080286ba06cf820ad11fe249a0d900da6070d811a908d28b9b42e7212d012ae251e198e34ae0d7035be147e0602137f052a028e0544836f21b810d7006bc036881b40128e847e124d04da10570947422e082b852f814e8140e1426200831de08cc89ea09e11002102f066103310c978665a199819de24de

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21368 25463 == pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21368 25463 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 3 (by decide))⟩⟩, ⟨(sz.holeEC 4 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 10 (by decide)), (sz.holeEC 15 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 3 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scIncC 3 1 (by decide))⟩⟩, ⟨(sz.scStep1C 4 (by decide)), ⟨(sz.scIncC 4 1 (by decide)), (sz.scIncC 4 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 3 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩, ⟨(sz.scPropC 7 3 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 8 3 (by decide)), (sz.scIncC 9 2 (by decide))⟩, ⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scIncC 9 3 (by decide)), (sz.scPropC 9 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 4 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 12 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩, ⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124)) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 79, 84, 90, 111, 113, 121, 145, 155, 169, 180, 193, 206, 213, 248] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b42 b45 b55 b56 b60 b72 b77 b84 b90 b96 b103 b106 b124
