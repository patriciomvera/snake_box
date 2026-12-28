import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 18143619768329) (.fork (leaf 48929945346057) (leaf 18143619751945))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 59927477723179)))) (.fork (.fork (leaf 59926403964941) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 130303739125925) (leaf 103915460010125)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362477601)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 55530236715013)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926090784102505085681668) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 56630687899719)))))) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 98531217821735768226848834) (leaf 98530627489893313900199942)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232238784583))) (.fork (leaf 52232238784527) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 122609439694991)) (.fork (leaf 122609439662223) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 62127843434569) (.fork (leaf 101553310987325458780586000) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834326425623) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 1794139))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726983244)))) (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 1826911) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 122609976598687)) (.fork (leaf 140202699514015) (.fork (leaf 141302345490653) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 1974385) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856716849)) (.fork (leaf 70926084186193) (.fork (leaf 62129722499121) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833403) (leaf 8255332443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599027) (leaf 17114816755)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 154751987681179281534091488))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4227337)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4211023) (leaf 4227409)))) (.fork (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4211031))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))) (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))) (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 4538781)) (.fork (leaf 4407711) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4555261)))))) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4489727)) (.fork (leaf 4522497) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))))) (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 117657408552976) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 117657945423896)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362894422) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 15772336214) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa129854cd50418d520a9860d87f444d212f2985088306c2f2127298bc88eca6182208489594c585418860d529194c5854188609c30ebc832ac72530c3304854a4a66a821fca9894c20043fe224290628859443ec61dab06198772c2bda1e2d0aeb4b0a614860b4d0ee1490a610021ff11ab88a1c42de21ef112a0830cc12961fcb0635859743ec60bab0bd587eac2c6609330699875ac189608cb1ec44bb263ffe1f1705f38785c122e0b170b0b8591c19ce1de70bf38345c2e2e17670f7388dc45d123fb114388f5246ae236491aa08dfc27a9309730eb985dcc186609330b99832ac3b560c2b04b58d6c26c9308010ff885bc43de217511204876ac175617ab0fd5830cc2c6609330699825cc12961fcb0635875ac189608cb0b2e8f62664e21e890498858c42b0216c118c4c2834101a0b4d0eba4ba26193a1f8314b88d5c475e23c891144ccdc450e13c898b7887bc42ea220890419830cc3b5624089044cd5043fe21ff3048589024175617ab0fd5858cc12660d330f258312c2d5608cb04e18c8243d120a150be48295474131d791504c78e42fb13209840087d442b021f35045082032481308e30f11855b4794217cd0f0e8848411f537f184b987f2c18d635710b2e85bc43de21f630ff882eac2f5616330499875ac189632710f44824c456e13af184008a5c46ae23371143885bc43de21f630fd5834cc119615ed050b82cc43f6a27718ac085b0410192b718af68285a66e33541041948dc63ce61733043587d8a6ae31ff10b5482aa43d1129719aa0825ca62e30a930509485c610e62e310f398fac42e6617dd04358238a64e31ff10b248792414aa161505098248c74212871840087e8414c215809fd8c20cc3c660b330619824cc2e660cab0ed5859ac2c5635b1847185974736317dd04918270c43630c4305094fac610e60a730f39830cc126617330fe5831ac2d56086b0b2e8270c11c60c431858c248c142520b1844e882843c863a309b98c34cc11952731860082d0c1a9a08d30ad082cb413e92d318b6c833e4157208389c98c227417b20c7d0b6c484c615ea1f2c9f18c2fe43dcd2e318b2e830cc3f9526319b4885eaa7463167d04694a8c619e209330539488c62b5a1e610fb18e0c419b12431869982fca70630bf3069987eaa60630c330ed5480c63b560c3304c54bf4613c61743145049f463c3632110af585db447a30bfb0f8e4f746180228d10fb68b3843e3a1eeb0afd82fec2dd60c9b0575857ac3f361e1b0f6485b4412820991055082fc249a31eeb0acd8212251a32d5114e085c7417e209fb05fd823ac2bd61e9b0f0d821247aa31e2904c84b54613c63a51042487a6c173608eb05f5827ec3b0e36518f8e899462eda38909d28c5ca41a52099105f88586c58a31eeb064d4d146113a1fbd0bde8234a50a309e30f4d82e6c11d60beb045d827ec3b0e0bd50f8e85c742eda29e096c8c7ca463c20bd50bb687aec3e3a0beb0bfd4fa462d5609330fa54da46126616aa9348cb50410913a91842487a6c173608eb05f5827ec3b0e171d1c48c5fb41125289185cf82844169d209184f18566c15761dfb04c38b3841092171d0f948207417aa351184298224a4a2316cf050887cfa52231791060d8786c11d615eb0f4d82fec45c13a1184418764a542327e105ea4c84613c60c1b0f0d823ac2bd61e9b0b4382fec10920893040e85c725fc317d90ebc4df863dd6161a93f0c7c5411253be1860082274186a163505cf87db43e3a26a10b464e78615d6167a94f0c7d4c112531e184f1820743e52089305ea85a1c11d608ba9570c7bac3bf532e1840e8224a45c308490b9485c7259c31dfb04c38938650021f1c9c70c23ac17b528e18f75878ea61c317d31530483862c36159b1c80876426ec30945051d878ec11d61eeb0b6d8776c5ac30c3904dc4d5861802089d0eb482b1c2b2e17f7044787814470226618b6c8e9863dd608da9530c3004113a1f1d04fd857ec3bf608eb057587bac3ff608fb044387b8c15c61fbd0eee830d43c6a1ecc91d0c7fc412920d490ec94d6863fca162505624e6862e5a29a184fd823ac15f521a18af6855b479412ea195a08ef043c7d26a19090859ea754316330685825e265430c2b0499859aa79431dd5140082474494316871c50c23ac13f528a18bc98560a61430aeb047d482862fda1e4306a64bc8613c61d83062183534142617ed06498224a7a43161504bc4b4862eca16829a90c79b4169125218ff287894118929218bdc82bac2bb521218575857ea7c433a210b018f08451820a129d10c570c3b860a031110c5b4c14253c218b0187e0c2cb934218ff887ffc2c3e17bf0f444c08618720bb89010c55b412393fc185bf85ab42d7d37c18ff6821224f832ac10f6c4ef062bda171c95e0c5c743e3a23c18ff687db410912dc18ad485ea4109125c1956087b8a73833cc10ff84a7063e360c9b047587bac2d0e1dfb1360ca0042e393ac18551877725583089d05fe827f43bb93cc18ff18204c3d1134c18ff88222419120a129460c5b4c11060bc29060c2b4c18861dc297a0c2fc42fe215b11da0c774412812b418ab687c7266831633055548d062fb209789ea0c306c5a8308eb0f4d4d506186625418ed587d8a72830c01044e8796418fa09410be082f626c8308c90f8e49906113a08db0603877642db21ddd0abe827f410321e3d05bf82c8c3b5d20418afe877627f0308eb0f7587dac193609410ad882fc267031eeb11c0c261c5002318096c0c30042dd60c9b04a0826c417e131818b0d8566c3bf62e818bc882e444d03171d0f8e85ca4159208489140c23ac3ed53c818b9e85b6259030b250b7e8336249030b6505128295251030c010b758326c17e217f104d889c062ba209409d80c2fe43cf12b018b0a8310c16f12301854187d9419712d01852c825026a03159b1280c2e4472030a9104244a4061092171104a04840616f21e790fc185f642cba0c83065c4a8063fca0a95068282612780317f9059c4b0063b5a0a1f063f825fc500309e30ae982f4c1125) (ReplayFast.packedGroup 6 0x160b0f8585a2c2e722a0106a782abc14220ae50f9285e4418361e1b0475857ac2d0e16bb15faca00417a933f58ba88229473ea163305358a7d4142539f585d587d8a53eb1ff10ab98582c3ad61e890b9c8a35411a20d4f0f118aad4155d3cf5840087ffc62aa0a690b34879a412d215690fa38331c2d2e0997067b877dc3fee170f064785a3c3d1e1d8f05c787c0418d23cb50fb14f9d63d360a5b042487fb4152208a8953ac7db43d9132758ff8859243d261e8504f0891d63e720ce49c3ac7a54155235710ab9858cc2b660d0b05888ec02776b0c01050882b94103220e11bb087bac106216eb046d8250414b216d89f5ac7acc11e6160b05a485ce42bc12ab5850882b94103237609e5ac7fc413c61dab05d585eac186616330499826cc12e6090b06358582c2d160c4b0b558d5c458521e051aaa8310c14260c931baa8fb542fca0a15064a87f943d12173904fb831243eee0a110bc88838418361eeb0475856ec3d360a5b0abd85a1c108e084914008224c103a0a91045482ec441622f210fd8827d27dab3b01052a8784412ca1f6505b282e443eee16f7060d8286c14220819152c4a3563fe20a15064a87a243c921d929baac7c0c152615930541856143eee16f705088bc526aab1ff10abc825e418520b1098aac20043fe21fff1b628ac5419020b610bb08271c174e16670b008cae43f060c69064e87d8c3b560c330485855e42e321e0519ca4ae566a82090a99cac76ac175617ab0619858cc1266090b0b85831ac2de6168b0b55875e413861615064a87f943e060a13068282a4c15060be90b638561414221dc7178ac5e4415ca081914908286a562b08010ff887ffc75ca1fa118f28851466e228710428831442ca209090bcb88dc43f060cf10f4a87d8c3b5617ab0619824cc13661ff304858772c2f960c6b05b585aac585209c30ee182c4417ea1d790bec824b4150616ed1c324c7963f860b3704718a1c43b560c3304194eb9649ca08010ff88c81410a22ce591b882bc269cb35710b784939610021ff106288a194428a38a5064e8d5044ecb083304b9831ac16d635711e1288dc43de21f630ff882eac2f561fab0b19824cc1a661e4b06258232c64121e890fe4820a414aa15931c32c354c14252865840087f0c2d3a1d9d06978238c3b560bab0bd587eac10d60c330b19824cc1a6617330419825cc12961e4b0b558232c3ce63571161487bc4641239c10498858c43aea27709c52c7fc4428a0c9d12e2895041866083304b98d5c4784a09c311b882aac2d561eab0f78858cc12660d330f2587d2c2f560a4b19048238c3d121e931112c7f2414a93c25840087fc4137a1f6305d587eac10d61633069985ccc3c9608cb0f39820343de216c119048b7162b0216310f4449716453209c305c18c7163ec621c58509876ac5d8b0c3306354db163fe20a030b018780c3f4e1637054e878bc13860cab055585aac186616330499820cc12e6090b0f25829cc3e9628711ab885bc43de232090f4487f24628b17c90ebc48516657209c70bcb891e4560a08e30ed585eac3f56086b0619824cc1a6617330419825cc129608ab06358312c2d5608cb0f398a1c46ae216f10f7888614490a0a130b2182d3451812185840087fc413861dc30fee82d34101a08a10eba8f2162b0209310fa887a22490b08010ff88210c3ca60a550b2487a242c6215810b6089de2560b0801049185f74187a0a3d05918cdc450e232051d028560411422d789702c232c6c0b0d330fd587d8a740b0801050089012640b25410619825cc6ae2340591b885bc2480b32f916fc8d504600b1ff104b98252c6ae21e890fe4824c414aa0c4b049987d2c63112df98b5487d443de208730539830cc12660c6b062585aac14260a550f298270a65f31ff10eca883e42c9209490f788270418e616330459483e672f20bc305a68d5044ef31ff104b98252c3d1209310eba8b5e63ec6080d12bccdcc43f5539798400832ac155616ab0619858cc12661ff30b0585e2c14e61fd9067287bc419821f38923cc7fc42cba1fcb0615858ac186609330b99821cc3f16164b05a5826ac3b561d7305998238c6ae228710b7887bc464121e890fe4829543d261e850b914cae63ffe3d4911b88fec451720ba7061b890a2517308010ff8831a442d2231917cc832042ac21d6105b085d84118e0c270433858041412205905098e0e42cba1fcb061982bcc14161dab04718348c15261e931a74822e43fd1383992548220c11c61dab05d585eac3f560c330b19824cc1a66170b0fe585bcc2c16168b05e5824ac3ad60c4b0b5582fcc7c422e591fac879842fea0b710ab8878f450b208b9052a857a43fca0d050ec24fd663ffe2b5904b68d3a450b21d9295acc336419d208e90fb48771c2d8e0ae50b02828442f220c1b152c8286a5cb31fff162c85bc43b2a3318952cc23ac15d616db0aed8b58258b31e610bfa878f4613228598fb282d942bd120598b0a8310c58d12f99840087fc448520851062885c0418120909067887a543b2a25410619826cc3fe6090b0fe58597461320a1306218d264453316ab1e4cc24cc593317ab0fb14d266585209c305888320c5fc130998fff8248c7e330883047182eac2c660bcb0eb58cc6612da1d92918cc20043fe20c6b0535859ac3cd60c330b19824cc1a6616b30505832ac3b5615b30685830ac18162c290471859742fba0a3d05918d3a44852085106288255c2fae1e370b9b878042e020c0904848215c19e209e10588855b43d2a1d951080832e43c0a0aa5058c8765c1032266116704d3a610021ff10eb085d84184e09a704338799c3e72156d0b638581414221791060d8786c11d615eb0b4382fec50020b1c90b4c278c18da0aed189485584128e0c2704338799c77513c69859182b4258d31d7904858342c186616330655876ac105609c31bd4c238c2fba165c9dd4c278c61522541061982dac3fda17ed10d48224c19262b290509486a62d0e1d87047582fac18360a7b05cd8212418221f6d04c8831342d1924a98bee8248c4652)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e5305d585eac2c6609330b05824ac2d562c290588875d43c5a17310eb78d54c15820ae91e4987bc26aa71e3d13498788c164608cf1a61876ba7ca708e30f11828f42ada39f50b19822cc3d66160b13498bb0c119d2453840087ccc2d6608730505876ac11c61e230bee82c8c147a1daf0f0282a944b26359399b8856024b272693046787784142208190572827042ea237609349c20043e7217390660876543de13c9385cc87a543cf134938fd08298450e208330519878cc16661e050619858cc126617330b598282c17161e2b0655876ac2b660d0b0405858ac13c22c29047182c443c4617dd0591828f43e721daf06728233c154a0a11108685e443ade161b0ff287bac42020b1913204cf8e451237030f4a8f38c73ea163304158597478422e050406876f42f6a1f630ed5830cc1366090b1aaa4f38e10022363040682d2c11960c3306998242c3f9616730b2e8f0842de21e990690855e246c70801063a822842cba16f10fe5830cc10e531638ff887ffc3b4a0ba50bd287e9410ca082705138795c2bee0bf70b778587c123e0d1f0f8f8582416120be30ae7831a47d0639431ed18da0a47470cd10b914f68e193a38c31e918298450e20833051987814186616330b598282c19561dab0ad98342c13c22c290471822e416220b230f27879e4115e0a11040c82c64154a17910b6c88c8e74c2161a9e91c2004572a1f630ed582eac2f561fab0435830cc2c660933069985ccc106609b30f798252c125616ab0465879cc2b022c29040682c443aea1e7916e1878f415820ae9057885cc417312dc38f11828f42ada08b30f598582c2e721e4f1761c77842c0a0a1104e085e442ea20a1b0575823ec2f9934c38f9285814421938c38400828043f422b951fa1c20044d06080d0ba58232c2c660d3305d9859cc3f5608e305918fe0a7287080117c1830f42c7a0d350471876ac1756086b0619858cc2e660833048582ecc2d161e731438856042b0a3f8385688b60a5f072283061982a2c2c9609ab0ed58238c73061f3496c1c2bc41a421f210f3c4e60e100216c10f60826142e453e838f818b40c6d073541114149a0e100217210650879e265070b2104bc48a0e1366090b0fe58597478421d7904bc87a6416221f6313188b0a26e0725410619820cc12161fcb14388a00c5af12d038bee8320c107a08e30f2782eac2c0a0a110b1985e442d160c1b050d8561411d60aeb045785b6c2bb60ae518104a00e2cba3c210ede825e27ffb08010fff8f3d42faa1fd5041a829743c4e0d270bab8235c101e09ef042f8597c12be0d5f0faf8237c1a0208810f4e82e74179e0c691f2e88b744fba2b7d0f81880746a82097306358d5c414261615112e4adf63fe22c3d109e8284c19262cbd0619825cc3fe635710f4485f6418922a7d052a829e476b92a7d8ff88212c18961633049985bcc2c160a730fa585eac101a08e30f308348c155e17e90f0282a941972156d0f70829242f220cf1060d8786c146208eb0af58c6343d360bfb0b2a82d54109231e1058e4b2f62d660af3050587e2c16960cab0ed582034138608e30f30829e41a460a550bf485aa46ae209e105b9832e41a660c0b0bec484f618d6096b061985ccc3f160cab0bb98270c6ae20a79052a4b0f62c2a0c4304e1832ac3d560c330699825cc14963571052a49f763fe22b5d1b6e8a8b43d1217650eb285f645f9a1ff30b19830cc175609ab176ec5c8c11c536dd8f1c85f642d061ff3061985caa45bb09c905548285444ba2b5d1bae87c0c3c720d4f0b02828446a39375d98e28310c76bb229904e14ad763d261f6511aec238c2fb21dab061987fca4abb17910f648286c15d61f9a90aec348c14253e5d97b687c0c4c3a09c905548285458ba225d852a8f26418952c5d84b28564c60ba31c49c2ec2e4450bb08eb060d4c17614a60c4318ce85d447b3a16330f9585a0c2aca399d05574f6763fe20c7306858c51419e1399d84f187f447539319d84f18b2b41a9e156505578d274753b084905cd8fc7417d61d870ad18224a693b0c110fb687b24131a085b0af5825ea7e3b09e30f4d82e6c11d60beb05c38761c500208930bb68314a6a3b1791060d8286c11d60aeb0f4d859ec10921f6d04c6498763fe226ed0b19855cc3e560a6b1ab887a24403a0a130b4185d9447d9201d85418353c5fdb16050508855b42f22098d19f6ce784143523ed8b0a8310c14aa1f8b0525830cc1a6609b3048587aac3af22c29058849bb62b6609f3068585d2c1556080d0ffa8b0a43cc21f4305888d5543af21fe505cc4bdb64eda376d94b88d5c24edb1ff114e6825947f9a09c904048ceb47f5a39f50b1987acc2c160a6b12368278414261f3905b28353c155e160505088b2b4415217909236c5bcc14d60a130fb282d943fd13fad8ff88310c465209c30be48a8c42d5533ad8ff885d444e5a16330f5985bcc2c160a6b04f08b2b41a9e1f650f9c85594142617e91194879842f9232049656c581414221791060d8286c11d60aeb0f4d87e6c54ea08489396c5d2c15560bab04068270c11c61e61062187a4c3d0a0a130635830cc2d660af3050582e2c2fd232749516c25cc2ee60c330b99832ac3b56096b04e18238c605b0c430f498284a7f9b310d17e6c7fc42ae615ab053587a243aca08e505098310c2e4609c313188238a539b1ff11c26829543f16084b06258292c186616330499834cc12e60c6b0f59823cc2de6160b053987d2c2f561eab04068238c13861e610f118310c14261e05069185a4c155e17e9055285ce41a9e15e1050882b941032210d1bb0879bc2ea20cf105a4891363c621e889c26c5f94142a16150ff2879bc4a1a2f0d12468e7d42c6616f30f8585a2c14d617e906828284c1a461d8498c6c30047cea08eb060d85e4417221fe1054882244109209410acd8d2363dd616ea9246cc4343fe215730b7987a2411a217e89786c7984101a1f4b0665824cc2e6616ab0bf98270c2cf208d89286c781467ea3a0d1886c58cc73e9210d850882b9410323bb50fe88dd82741b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32a79f1388a9e5e8e1f629e53c3004113a2ce10f7585bac2f76177b067d8301c12821ecd0eee823343dea090c9993c591c2c2e23c69e93c20042b0208330619876cc10e61dab157587bc27c4f0801047188d1c10d60ac10b998876a644f382716e08b3843dd6177b067d8df1a704f1e9b0acd823ac3dd61f7b0bbd8df1e119a09cc93e3c5f345fe61f7b16a08b702478f08010fff8205c3e2e0ae705f387f9c3c2e0917058b8779c42e23d491fd88d5c42de21ef10ac0828c43ea23abb04988285c16ea15ed12a38305a5e8f1dab0bd5830cc12660c6b0b558e6c2468f08e30f1e82eac2c66092a92a3c2274116a156d1e508787413f61dfb047587bac15f61ffb0bdd82ab43bba1fbd0f064d11e3fe224db102382a242d12201a9023ce2ec2ea232bb1dc388dc4570d3b879ac982002570f08010ff887ffc1a820cc10560833443ea229fb0ed682eb42f5a0c130ad387f5c3e1e0a1f062f85efc18fe1617049f831a45c0e2107168387d8a410f1e4d05c88a1742af5370785a585d2c186616330ff98582c197217d89683c76ac1866170b04c58252c3b962a8a9083c5f741906235c9703c914c186609b30f798242c12961dcb100385f7411c61fab17fd834cc11960a0c9003cb76c3ec62ffb85d587eac2c660d33045987acc2c16092b05f98232c101a2b5b0eba4a7ee3fe21fff1d5d87694174a17a504328289c1aae0bf70f778307c2c3e0d1f0ef385fbc115e0c69112d855b46a8209b3048582c443af21d831cbd85f743e8608e312bc8283272f72e7b0fd5834cc1196387b04064b9ee11c61e231c3d820342e9616330b05822e43c0a0aa5155a8793a70f70c0105da8e7d42c66160b045c8793c2c0a0a1105728c36c128208910ec88306c143608eb057585b6c2af615db061c87934111a0bb89d5dc7fc47a921e88995dc7fc4161217091ea48fec442e224289c5dc20043fe233710ac08350466760b090b8482aa442e21ef0999dc7fc43ec61dab0fd5821ac18660d330b99826cc12e61ef304858252c11961e73040687bc415e21d750654876542d52082d12ed830b4684208651802876b42b4e1fd70f878287c18be3edb0b0b4b76e141a3e9105e14976e10d6291b0b9987a5443b71e730f784fb6e127e1f630ed5830cc3fe6170b04c58252c3b9617d9064189a2a49b70b4d16148fa44141930db8fb585bac11d61eeb0bcd883843fa23f1a95adc78b42e621d6f12ad87bc43d2a291a92adc200415820cd1066c876bc17321f250f028d5543e861e3d0f118964a44b71ff10fff8806c3b4a0ba50bd282194104e0c1f0b0f8347c113e1609058485f8c18d238c3178d85d4441361dab0bd587eac1866093306998252c2b961dcb0be58312c2d5608cb052a8b0a4101a097104f6875d461371f4d0f164826e7b9608e29f8dc5b943d912f1b9aa082004106609b30f798242c12961581148d87d8a6a371e7904bc8290c1621291b8bd587eac10d60933069985ccc2d5608cb0f398b0a4101a0af10588875d47602173105cc82ba44461201b840087fc43ffe3fb11ea4885c448520b610bb08580414122059177587bc43b2a30a912548fc6414252eeb9975830cc3b661dab1575cf1a411c532eb8635892a4142608e3044182eac2c660bb305e5875ac7ed71fff0568825b416ca1d929db5c310c784232a1050948dae12161fcb1e10875e26ad70c330655495ae3b56086b061985ccc12e61e7311354b9ae10021ff104288314459c92a6b94b888dc444d735710f784f1ae3b5617ab0619824cc12e627650b558f09413853fab861e87f7411c6263105e14eeae3fe21fff17648c58c7ffa1dad05d685eb43d4e15a705eb87f5c161e1f0f050f87e7c18be17bf043f831fc3cfe097f0f0485c243bc60c2f06348dbcc4512274b18158bdcc3f062fcb0fb1876ac2f561fab0435830cc12660d330b99826cc2f66090b0b558232c3ce62c29040682c443f6a1dbd05bc87a543fca0cb10b784c0ae5ee61f831ae58bf2e18ea1e9913e5c7d8c177a1dab061982caa47972fb305d54f72e3c46156d17f94d72e10023c73040085b0446e221cb8f7882bc43d2a1f630ed585eac1866093304d985ecc12161dcb0b558b0a43b860b110efa82de45e970a2d0b4c832c24e970c9d1225830f42c7a1fdd069a8238c3b560bab0435830cc2c6617330ff987acc1766160b0f3985f6413c20cb90eca8559415a21ef09225cbf4c47160c210f02855b47f170c01167087bac2dd609410ff08902c2f21238b840089504186608330ff985c2c1316094b0ee5856042fb20d411345c27a455153a8b857582c6a55170c010fb182eac2f561fab0b19824cc1a661e05049585aac11961e3d16148270c101a0b23053c831e4176a1d750482878b4198a0a310eb78efcc2f220c1b047587dac3fd6094104488296417413c0b85c885e4415223b289205c306c3c3608eb0af585a1c17f624e097f9cb3842f9a27f38f75833ea77e70c01060887f84631a0d15042487a6c2b3608eb0f758306c2dd63ef385c88bbce112209409b79c94cc7ee630f3143885fd410660b33061985ccc1956162b1e108770a61e734731bb98bdca7ee70d3518d94bdce5252165c9bb9c2004193a22730b6087b0464e61ef10439831cc3ce60c330b1985ccc2e1622830b45856ac10d60c9515008bb7264e71e951b41489ce10023c738ac08e6cc10653473840082804636635b30fc187a644f662fb38b198792c3e6927b38400831cc1a16157904bc834845b671e950b784d6ce2cba1fcb1cd9c30cc5367164b0f9a4c6ce13c60c3d0b1e87f7411c60bab0ab6858cc3d66160b04f087ce4119e1605050885e4418360a1b0f0d823ac15d615eb0b43859ec17f6280104c682c74130638909299ccf8c193a0bdd1a498bf4c446638c31b19c20043d2a2e050406822846809223384008914c1866083304d987bcc1216094b0ee58ef4c2b012fd38f818320c5fda08ce9de9ccb4c101a174b0465858cc1a6608b30f598582c2ce61fab04718788c16460a3d0ed787814154a25929969c8dc41002) (ReplayFast.packedGroup 6 0x3bff919488ffc67ff354111b548ffe193a2c69052188bfc18660c6b12548238c60de0bab0b1982f2c55fd26ff8f8e8928411252aff8fff825b265ff15fd0eee48bfe3ffe1ecb0655876ac178608e3061e8d11c2e9920ff8b8e82fb410912f7f96708a3841289277f8bf685c7276ff09e3068a82c541092089305cd82fac3b0d257f847585a1a72ff08010f34825a43e8e1f011c3a8d5c414863aa10ab94a9fe1002247f048087c04133a179d1bf7491fe6a7e26bf14df8f8fc2c061e03054e856741386319f065585aac18660933053985bc43de21f511a8f4a6fe1002160105808a35c6fde1f831dae49afe10021ff10fff8280c7c7e0b610bb082e9c2c020b01146b8dfbc3f061f630ed5830cc121615790b8c8591c18d21e0519ca8229a6a7f08010fea8340411021e9d05ce8edda7c7f080111b885bc43de22fdf0fa88a35c633e1f8319b8856043e4208a113e54a0fe3fe60c6b0bec82a0c14252fdf84008d17c5ebe2adf1a7b8b0f414262e1f04918bddc19820ac11aa087fcc3f9617d91e10832e4138633410b054ab7e10022b5d12e28cdc4562e15810b608ca9c76d6165d04e18d5ac3f952f5f90838e57c2b261e39150487fcc18660b8b0ed5833943d0a08e29cafc7fc469ee2f9f0619825cc3fe61fcb05b587a242fb23c21050a820a4150638649a2fc8a7c673e34f717cf830cc6a3e088310cf4be7e3f161dab052a8238c2c2a317099cfc564c433e0c3304d5876ac11c61e850bee85c8a633f381f183b4867e3fe2097306358d47c3d120a13064e85f2440b1229f840087fc4763e2a2d0f44858c44a820c3304198d47c2b020c9d0b608b69a763f34f7161e8284c5c3e09231aa08d47e3fe20973048587f2c3d123c21050a8c5125c3f08e30ed582eac2f560c330b19824cc12e61d6b06258a35414a9381f840087c0411022f731ff7c280c2c063b5c9bf7c20043ffe23af0fea824d455de30770f34825a4198e09970efb85c3c191e168f0f4782e3c5f1e244f1e774abbe10021ff105408f5da79df08010ff887ffc60ee16690f34825a4132e170f064785a3c171e2f8f04048c93c2c2a316f11e58238c15260a13176288f5a62df2c6f12b587bc411c608730639830cc2c660c6b050985a4c7d692c6f8ff885d443c92306f0f118ceba60df08e30ed582eac186616330635875ac3b260a1299d7cc75c2c1d23af840087fc43ffe3b770534859a43cd209690fa38331c132e1df70ffb85c3c191e168f0f4782e3c5f1e080906248913c649e17e50b0a87f9413ee3e2f0619821cc14161dab0f788238c2ea208d105248788c2dee3c0105528fd3a7c5f1ff104d985ecc12160c6b05098873c11c60bab0435895ac2c6617330ba8879243ad61e730ec985bc41962160f0fe6855b46b9e21d718e78303a6b9f1f4318e78303c49b6355498e7c22d4644d21cf8f1182a4c1a4616f70f928833c2de20c730b198582c2e721f770b078339c140a0c691dda4833e1462294e9fa7c7ddc15ca0a05040c82514569f0a3b0b1d823ac15d61e9b0b43832ec5b822bf494a7cb26412661e0b0b9c8339c3eee160f0634858146319324f852a87e2c186609b304858d46a489f1ff1064a8592411ca1ef11587821ca5f1f1ff110c78238c3b56086b061985ccc12e6090b0f3987a242de20a150be4879e2431f1ff10f118823c3de208730539830cc126609730485831ac18961e89050a825e4605a0a549047c5d445eee26f704b2832545a1e2b0f86198242c18d621b104bc4b43e3fe20873065585bc4441e0a130535825ac2c661733068585dcc3cf217c90f444883e3fe209e305298310c138609790f818342c2c1e16331f8e855cc5b821e8904e4821243eda0ce7060887b242f360c5b047582fac2d0e1f8714008314c112526f79a7b8284c2c2a0c43052a825e472521f8a9a7bc7fc418d6096b061985ccc3f161773125b4bdde3d260d231d5b82b4276ef08010ff88d1dc2d023d7785b085d843f4e0a090b2e88dc440b21fcb061587bc4186609330ed9876ac2cd608e305098348c15a1347784008c1dc106a2d7919db4c1de1002158104198fec418660a030b01832ac138533b78fff85f541a4e08d704f78217c2cbe095f06af8237c133e28b70f118975c54d53ab78ff8876cc17660c330b19825cc109624b78f448285414a928b78ff88238c3b560bab0bd5821ac4ad60c330b19824cc2e6617510bd9825cc3fe6090b063582ecc189616ab0f3985bc4506e1e89050a85f2414aa383705098310c741209c29c1bc2d9415a128378ff8820242c920a550ff2832c43f9a1d9f045a855b4644d23d78439826ac3de208d10b914975e3b3e175114ebc22d463af156d13e34875e141a2ddb05a587d2c11960a030619824cc1a660c6b0b5587eac4182317104714a35e193a0a9d0b4e87a74133a0bdd17358f45c42e23fb10b7887bc46d2e2257158b88a9c11c61dab05d585eac186616330499831ac3ad60c4b19384895e10021ff10ac08d11c16c21761050488164572e0b23125482b4418d60c330ed94ae5e3ffe08e30ed585eac186609330fe5831ac139616ab1f108284c110633a69b4bc30f43fba08e30ed582eac2f560c330b19824cc18d60bb305e5875ac189616ab19388270c18863f6b05094ac5e10020b010b188eaea7a2f08010ff887ffc3b5a1ea70ad387f5c3e1e0a1f062f85efc18fe097f0f048b39c187a163d0471876ac1756086b0619858cc2e6608330ff98242c2e160bb30b45879cc2b0216f10f7887c841a620d2106828ab9c15a121e78fb585bac11d61eeb04fd8261c4d812ae78ac2832542aca17d91d804b39e7a4e0c210b0b8e39e18d23b6719338320c127e08cf0ab6858147f153b678f3985ccc10d608e30591876bc3c0a0aa506008227447021eeb0b758236c180e09410eee8586472613267840087ffc2de21ef104508b814101a3da7056882c8c11c617ab04998272c2d560bc319d3c270c1486174c9ed3cc43417652da78ff8885c42de21ef10fa88eaec2f9232a70bee8220c420e3aa78471881644389)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9b05f885fc4146258d10ff282312b1a309f70ee88b60291a30c431e905c3462dee0d250eb28261281a308930bf6855b416396f51850885e429ea31e1b246087c72aea309e30485831ac760209790f088760c18860a13064982e4418361e1b0475857ac18f6157b0b4382fec112617ed04a682c743eda1f0ca8a8c300417221791044882f8412816e5186008a0042d0e0987047587bac3e3616eb3528c2fc42fe20ab11da05494618020bf10bf882ac44e015c51851885ac498a309f72828880c42d89645185f485e1288a30c590eee5e146113a16b10be2877143cfa1e62a828c78943ec5605185c887be4ff2338e1060d57e463fc21e8d19f685e42ef230aeb050d55e4618020b91060d823ac3ed60a5b04a082ac4115153918b8e82f54872317fb05f587aeabb23393105ec996442b7175918b5d857ac3c356591849e877728b230d290b8e5e646113a090d043e82c3293231f6b0b75823ac3dd61f1b04fd8566c2fe250110f8e5da462fc21790ab48c5fc458a22ce0a348c7c6c193629c1047587bac2d0e7410a948c278c3d36099b047582bac117609fb0f9d82f542e3a1f53044a5e2462cb26fa10eec5a24615d61f5aa448c7dac2dd608eb0f758306c2b3617910408821229e2309e30b758879c3dd61ded0acd8261c59c267a104245cc46aac20800a988c20042cc26c10a188c7d8c3b560c330b858262cea2309050662554463c62081504625144612e61d730619824cc2be60c2b36f083362c2230a830b9c50446141e1ffd0600822743ad20b690aec998462eb608db066d823ac3dd615eb0b43877ec59c20c8720085f0463d7a1d98ae08c90c419b16c11843085602982309730f445d04689c22ce0aa08c7dac2dd608eb0f7587c6c2b362ce10bf89404611920848b008c7c7480235c610b8e5ff86180a160505275bf861002082b0515858ac2c660d330b998562c19160b330ac0824141a6208c4a1f0c7bf43bfa1ddcaef0c5a8c3bb96de18bbe94b829bc30bd5045d85aec11d615eb38308786c2f2169e185f999d842de171e1847e82df42cb961e18600822743ad20b690b6c5bb862bda0870a770cd5ac12e576e1844e8278c3f460c633d70c224c3bba09870f758301ae5c36d61167054b8619fa165cb170c7bac130d42e18b438224af9c309870449877ec4efd4ce18f1985602e9c3090b06358ac04142544e184768e242f1c30ad31110563861836175b05c885e443bb20bd90f0887b8416321f69323053d864afe0892bbb0c58c42b0157619d488278acec30d330b3951d8611267b61847687c72b6c30849064882e4296c308030eec5cd869ac25361beb08567ac6c348c10f0d50d861822168cbeb0c8e04121a6d618f7585eea9ac315ad11449f982aac30c610bd08d64a8ac308bb0b5d87aec11d615eb05f587a6c3c3617fb17405f986d80217ceaf30c278c3d360b9b047582fac117609fb0ec382f542e3a1ee53930c77b41125526184fd8761c84c336510b8e5f18617a27860ae30c278c3dc616e30fc9951862ea60892b230cac0446020a12bc30c5fc4b0c32c5111c05a1864e620b58a430db68412817061860087dac3d36406184a082f8410915fa1844882e42df431fbd0fe253e863c0a0b90bbd0c2f54162a0892b3d0c23b4112547a1869e87912f74309e30436831b414be0b6f05d782474194a2ae11440576863d4a3560b6d0c7dac2dd608eb0f758306c6a0145a194e0877c2f34329c105f856686100232830ebc526861406160304e1546862e1a084cb0d0c336412661df2bf50c7fc43ffe6c010ed682eb42f5a1fad0f538569c3fae0b0f0f878287c3f3e0c5f0bdf821fc18fe097f0f0485c243bc655c10fff8ed743f060a432110934843bbe5f210b2e977043f955f2185ee8585c18d21fff359085eac126609cb0b559d702d64308e30f1182c8c3b5e093f045a855b453ae08311e53534862bea1617049f8bdcc17ba6921049a8eeaad243080104068811c1696174b046583084140236330619858cc1a6638e7048587acc3f561d951fa18278411c60a3d1b83508862c2e0801063487d8c3b5617ab0619824cc12961dcb0fe585aac78420bc32fe0825d42cea08a10f1657f062bea1df506008d11c127e0c21043a85afc2bda21e704a0876d4775553c185ec8e4c42ffa1ddcbee0c7ad412195dc1861987b2c195675c18ba682f0aab83610117b985af43f0649c106348585a938308013aa08308414021e993060828c411420b310698834842d7e1d6f0b0b943043bbe70c106198242c16f217e50af6824fc3c0a318d1df9954043eda179114008786c163a48c18af582feae1830b4b36a0543063c0a5b40b060c20043ec627cb0ed5821ac2e420c330b998242c3ce62db305bc56d06113a0b7511c087bac2f760c07048683434167a1ddcb6a0ca6cc10194d418fb689f42ea831617222087d8c10021dab0435830cc2e6608330b858262c3ce6158105788350419a2093f0ed7824142ada0aa50f0283004113a35a10eb78b3843dd616eb046d8301c12821ddd052c878642db14441b2408db74e3021f63040087ffc3b560bab0bd5821ac18661633049985ccc106609b30ff98242c2d9608b306258272c2d561e730ac085f6414aa1dc3049c858e412e209c110e585d34ea020b790ede82132e3031fff0f4a87f9410f24a81065887d8c4f9617ab053a87ed48d03093304e585aacd503174d0ee152a06100217b30fd9830cc2c66087304d5876ac14661ef134408238ac9034b01064a87a5491021f62b440c8e8c2b0148818400876ac1756086b0619858cc2e6608330b0587cac3ce615810b4187bc415820cc11e0052c063ec61dab061985ecc12161dcb0fe5825e450062f4aba80c563416215501860085a1c130e08eb0f758306c2dd617912880c7f841281610184008327417ba1fdd0641824fc119e156d05029480418420a01146b832a47f161616a900cd11c3bbe3327045a831a45fa56c01840087fc454fe1e950eca85aa472fe376d0b4082d842ec21fa705808effc67fe0c9d0bee8220c754d) (ReplayFast.packedGroup 6 0x8a504fb8d504dd9152e9bb9490ba2c5d308ed062950ba684d20b6d32b49dda4aed209650ef2827943eee40e90509831ac186616b3050582784167140e984f18294c4dfd5f698b43823ac13f61f1cbbb4da62419ed5769844e91ea417aa08bb055d823ac3dd61ffb046d8950418666ec904fb87e64f29216d93b8487762cad30bf90bfc833dc3eee0ce704f28204461520a1305299e1a418020bd53aa4832ec2d761eeb0575857ac2dd61f9b0f0d87b243d2217d12578509a63e0a16e52c3482fe42ff20cf70fbb82064d01278699aa096a22b0d36fa918e287fc44a820c3304b98d5c43d121e15112e5bea63b2a0c9520548294cd75247a99aa096a24a1120cf6b5d4c7fc4113a09e305ea822ec19761ebb047582bac17d616db05ed824ec3ff616870bc385fec112608ed12a0830cc12e60cf334b8942243d1209f7067b87e643ec60bab0bd5858cc1266178b0b558339414720839067c82be43c221d8304e187c0c18a60b1d04d182bb43bba1629053e828c4104940a98509831ac186609ab0ed58bb72ee530c932c5885bdc2dca76290aca832543d261f65047187ddc3b560c333764827dc10327929048a833dcaea20ce6bc94c2f5411760cbb055d823ac15d61eeb0b6d87fec2bb608db34049c222ec531ff1044e8278ccd9245c904fb9b724d7920c3304b98d5c43d1277c9052a85f94142a0bd5067b822ec3f3208eb0b6d82f6c3ff6168704499a02410321e19041c8777412860af8bbe4c212c1896163304998582c2f5673c8b5e4c282c3b5673c9b0888238c3eee1e23040c87f4412896dc984f1828ec569e08eb058a90b828b936ec906198282c3b566111047187ddc3c46081905b687f445efd6ec98ff8825cc131655110f4459b2613c60bf90bfc833dc3eee0ce7040882064d0121f15044985a1c11d6175b04ed826e42ef216d8a264dc52417f217f90b4a833dc3eee46492fa4962c4bc1216f6afa4c22744a820c3306359a5c4b5120a1304fb8294c3f3275490f758236c180e5e090b6c87764f2920a192b845d52613c60abb04c39ddc417a97949861d82cec160a0bc4a4a4cd504d2e17149b0249c124fc920c9523245f92694920a1312a0830ccb4920c153524599263aca1e88a324c950418665a49b4b89a926114a09f6a524c7fc418d60a6b04b5830cc2c66173305458562c2ee608a50552827dc2dee551104c2823443d117049ac5882a942ded6049b344833dcd31258b10b7b96e24192a1e930471876ac18665230adc4c7d8c3b560bab0bd5830cc2c66093304b98582c189635713088829543eee17e5057299c2419cd69899aa094222931308bb0f5d823ac17d61e9b0bfd883fabd130b390b415ba263ca64e898fb1898c43b8556899be085c72cd1320910f7585bace9115a898bf282454d2e209f6b944c224ca5131d6d0f8e58a2650a208490b8a8b644a7216c89a1c885c7299137f0906005d2262c1e27d10ab687c7413f608eb0f4d97cc419cd7089861c90222a113090b063592742811366f1044e5fc26172217910f88944029e13356b0ee15dc262e7a57098fde87772ce130c01044e82f54569e08bb055d85aec11d61eeb0af587dac3d361ffb046d8786c10920b910bc885c4412821dc10ae08e4c417b20945069e87772fc130859067c57826113a09e3057282064d01217150f8a8245410921e9b0acd82e6c11d61eeb05f585d6c14760c3b06038761c7262170504498777413460a44b404c227417aa2b4f045d82aec11d61eeb041d87fec11b616d91c9882f643f321ddd0b829afc61a7a0a44a5f8c7fc43b56256b06198234498217df1844e87a6c1336159b047582bac3dd6175b0bed834ec18760c070b6c82c1414320ab905e28777414fa0af8a778c227411b60c0729e059bc610325d90a378c2244a2017af1860082e44ed224af18f8882502e5e31715064882f54eb220b90be78c234c11255cf18f4d82e6c11d60beb04fd8761c89e3426104f15e3c6b6e257b104f18583cdee208490f4d82e6c11d60beb29305bdc6b8a21fed3cd05ddc62bca0892abb8c32ac3b560bc305498238ab6e3098939b85adc682e26730a5b8c781419cd737184f1950448d227170a1b8c261cfae367a11670575c618320940b6b8c7dac2dd608eb0f75822ec59c279718b6482f52b2e31f9b0f645a5c613160cc4a4b8c7bac2b3571718600929c417e161718b688250282e309e32fd89a9c43e360c9b047587bac2d0e0abb16708a004b8e16a7184e885fc294e317f10b6887b44128216f706929a6c2b8e316c904768a84298e30c0104f193c44128216d10bf895a443e3629c10476823ac3bda42e0a038c30642db17fb1864d85fc2bf6357b135d85bec62c36159b2db05dec619220848abd8ca0043b0e0beb05cd9b94410916bb1b7589c6c49b6216f70692882443dd60c9b34d882fc29b6320910f758326c51020bf104fb87894d3630a3104d893142e3630c01104887bac2dd60c9b3c5882502dd630c01104887bac2dd60c9b0bdd82fc42fe23b41060082ac42b4215b104248243c3d3616ad04758303c13f6090d066687c72f1631dd10bf8562c61a466a3120588238ae16317ed0469542c611c60b852058c2eac2c66168aaf98c3004172217910f888324480c16731867b9a4c4500216870ec3823ac17d61f1b04fd82e6cca6217f0ae98c300417221791055085704128165318b078274410921fed10105a4c613c6443104e49e8c410921e9b05cd823ac17d609fb0ec387c742e3a26510b075e8c619ce09d13c305a8c61a4a0d2305b285612a463090b06359234476020a130f088324c19ce5751190882e4288631ff138e8957443d120c49104887bac19360bf10bf8828c42ea273d105099234412160b0b0619824cc15161d8b36e85cf4618d60a6b0619858cc1516158b36e8c948413ee28813868557462ae617730b1985ccc1a16096b24e8d2344142571d1b36885bdcdda21ed12b4887db42c1d6ed1904887bac19360bd10bf859b463fe20d25069182d942b0a0a8b0619825cc13161e890624882443dd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7505535049614aa0d530ab282bb42d8e7625a45c85c72ac4b08010ff88597410560c2b0b15858cc1266173304f9859ac1666179905098560476d6161505b085d8458d178258eca87dc4130968258f8c82264c58a5fc5069182c8cabf27f84afe2d4f143d2a57c53be2c30cce78957c58b858262c120a1f63056287eac16e25c10b9e2c76aca0a153c5840087fc4ed8a1d610bb0828243ec61dab05d585eac18661633049987f2ce58a160b0bc58312c2cba15e3060a829542fba2474bb62c20043ec61dab0fd5830cc1a66083305f991312e58b1fcb06359ce62c58b08010fd392684195616ab0619824cc10661df32262c560418c22c80ac62d9514c1f27d05297c90314154a1faea062cddb43ec61dab05d585eac186616330499831ac2b560c4b0b559b514182a1fe5050996a14152615bd04e15b51614aa1e9336828e6c42e456545869182c8c7fde55f93fc297114e48a25c50fb1876ac175617ab3e02830cc2c660933063587cac18960a133522c5854948b5185052a5c9162cba082b0b19827cc703e0b98ae22c7a543b2a60451aa0820043fe209730f798d5c416c21761058088dac2b3160458400996143fe17f85840087fc461520a13060a87d8c3b560bab0bd5830cc2c66093304b987f2c2c161f2b0625859744b8a5185052a9e614cb0b0851052882612f30b08010ff88d5c43ac217612f44546162aca1682b0c2c2fe43ff21f950b4a85654cbf25c850ace822943ede50512d42c20043b56086b061985ccc3de61e733c0287662b90b08010ff898c141a4609230b49983e4fa0a1f630ed582eac10d60c330b1985ccc106609730b858262c3f9608f30f39824142cba0ac504cc878c42b026a390f4458c16fc0a6d053e82c2294154a1f2eb682c7d8c3b560bab0619858cc3de6170b04c5856ac120a0ac5069887664193a1722bf02d57e461520a13210287d8c10d617330f39928142e8a1685067852816130a175106689a014840b1f633e02c20043b56086b061985ccc3de61e730acc9e0163c421f210b785a01610021ff10fff87d8c3b565d990619856f413321dbd04198262c2d9617cb05b585604158a0d5305b087d841a1217310b7685e34169a172714eb8229aabf3310d0b45597e610021ff104288314414a20cf10552831cc10ae16330b4582612bdf308010ff898be414a21637257c8229414ae7e1918548d30295f358b1297c5cbe6a16252f985528215ac5f308010ff8928e42d020b610bb087d84118e09270fd38580416020a090684958e481f260f985528771a81f35a393d1c8c2a49f7215e32c588348c16ca08e30ed582eac2f561fab0435830cc2c660933069985ccc1316094b0b6585f2c3f960bb30b458792c17961d6b062585aac156608cb0f3985e14d8f216950fff87b142e6215710f7693d642cba3f6b046185b0c4f961f8d0f9a828343ce96c79a7ac85974bf720a5505a285bc47ed61f35303c87d0c137a1ff504b0581e63b8627cb05fa82582bf731e9504b887b129f731fff05099f864182a1f630ed582eac2f561fab0435830cc2c660933069985ccc1216098b04a585b2c2f961fcb05b585a2c3c961f2b062585aac156608cb0f398ec043d8a09c70b98972e43b2a1f9504b885e141646165d05c189f2c1aa61dc30ec685bb2b97349392e9c83274e1720a550ab285b1c114e156d2bcc8591a9173636136ac5c2e62b2a17850ab899ce411860cc3042188d1c3aea0c0d0b9a59ce63ffe0d530b7694ce43d86234705a685cd2a67316c30fee85e34141a1574ae9cc7ffc2cba0b8313e58354c2dda1d8d0f618770c2ff21682a49cc7ffc164616850b2e87bc4170627cb06a9825842f6a16ecab1cc22942f8d66398b8e918e671421e9abd1cc7fe43eb15a399b0282fcad4736f990400528e6114a0aa52c2c91d64b8725ad90482570e63fe229711ab89bf64190a08850eb28238c3d121dab0435830cc2e66170b0f39834143c620cf0b7ecc7fc4d5b215e33d6c89504182a1f63061982eac2f56083304c5858cc12661ec5047982f2c18961e310698829543d124bf105fc85fe4189208d13b6c85f54101e17e705e78353ceab26d58bb6cc20043ffe158105a08d482f5b30d052d6ccd5042e156ad9a66c834142e16088b0619824cc3b56166b10ae8238a99b31ff112a0830cc13160c6b05098348c11c60bab0b1985a2c2f0a08d10f44820543c621ec4a7acc220c7ed5775984f185a1c108e7cf0a3acc7e74140616030fb787ebcf2b21f951ab893b8413857d59a78882fb443cd6d5998c08d234f5e175598f0d8c8442bd61d6d11e85e56610021ff10fb1876ac175617ab0619858cc1266083304b98262c11e616ab24d085a542b2a0d170f62828c43c620d310f4492fc42b020c49046882d041692166d0f8e827ecf0b308eb1f3a56166e9321f950b4a8565480b249490fb750166c7325399218887cbadf331f5105a482d043de1579998c087c743dd60bfb0b75857ac3c367af0b9cccc2c42cb95399ac588c712c7337e190f37966643e5d5d998ed582eac186616330fe585a2c2cba0b230ac25666610021ff10fb1876ac1756086b0619858cc2e66083304b987f2c1656168b0f3985614130a0b230468833442cba1e890ac082e0c2c620bbd049085bc2e9331ff12f0c9c864fc321e6f0f9789504186609730fe582dac6ae21f6305d585eac10d61633049985ccc2d160c4b0f3990c64130a0a550468878543d1143198ff8832543aca15650f448593c139251192858833c4164608290b2e82e0c1aa551198ba88579c595a156ebf0cc305492915e19a4d087dbc3f5e0cab0555830cc2c666ec90b458759411a20984b90cc20044a820c330419825cc13161fcb06358d5c4142658b10f9787bdc2d5e0aaf376482394c7d2165d0b5e87d8c2d8a086b0b98834c42e6615af0ac0879cc3ea21ef114388279cb6821eaeb1f4c20043fe2092304418238c468e306f05d5879242c66256b0f258a1c411821734b8f4c200414d21e6904b4855a43e8e16970ffb85a3c1202099d226483124a5d2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8304db821dc142241d50bc88a00411260a1b0bb68579415d672f10bc38d474595a16cd06295ba363f72237119b883004113a17592e46830d4146a09270fab9cd842f6d628d8b8585a2c1896650cae46c20043fe267f5064082d842ec208c70b0082c04168e7ea13e8692c3418660cb30ed58258411c615f50591907549e6a4cb514008ef04bc6a0aa6a586c242c18d60a130621858543af17d0d84f18324c114e41d5265a8a00481a1650d8ff88d5c414aa1fe5050a834143d1208d10ec25843614321ddca086d9034193a0b232eba8f52411c60a431ab8876ac2f560c330499831ac189616ab05098270c2c2a2107052a8b1a43aca09111d5d5903676d61f630ed582eac2f560c330b19824cc12e60c6b0f958312c2d56357105099a914138567f58ac69dbd42bea45f52eba8edacabea1f62a9fac278c3d6e41d5265a977d650026df58f8e85c74ebeb1d6d1c48557d63ffe46810bd5517d63ffe15e306918238c3b5617ab0619824cc3f960c6b04e585aac2e9a3e20bb7ac20043fe268f504288314414a21e97056b8325c5cd60cf120ea93cd4996a1d951400957e4f04a1d85051e978d4778215d6b47ad43d43d6e4e350507543d683aa2801279a932d4d36a647528ba975d476d6354104f1831ac16d60a1305298585411260d530576875b416395d758fff82c8c11c61dab0bd5830cc12660c6b04e585aac1426174d1060545d613c64e352d3a82c8c11c61dab0619831ac16d60a1305298310cf8e95a759db58d50413c60c6b05b58284c14a67c758b0a8354c11260aed058e85db410ed64758ff88278c3ffe15e3064982d941a4658b104498238c2fda1dab05d585eac163a0c330b19824cc2cda170b0fe5831ac3ad60c4b04e585aac3b260d051f108220c507e1fe512408cffc2e9a1dc911415a6d610021f690b6c82f6472620b192fea82f74f96a0d233d9a8238c140216e90ed5830cc13661ff3048587f2c2fb23c211aaa5f2d676d678b51de0914d2996b0bfb2c9a857ac112244b58f0d82e42f16b08010fff87edcfd421f410ac082884e9c20c330f65832acd5014f35846d917543dd60a910b0d82e42f66b09e3064982d941a460893047185fb417560b1d0b19859b42de61d6b0ec982a0c17d14535a71a978d418ed593584fd82fec11d615eb0f0d82e442f220a913830578d63ec6303127ea538d650e27ea0bb1ac2324ac6b4f510bc8598d613a208490f4d823acaec24a3584fd94a22e46b08010b34879a412d215690fa385a5cd6e2084eba1ac300417b21dd90ee08b402f06b089d0b6c877642e7a5fd505318d144f2921eeb062357f56113a17433eea53f56113a17430fe582cac2cba3c210b5e87ed4177a0b190b6c877642e7a7dd58eee8200c3ff608eb0b035d75618021fe10608921828bab175b046d823ac3dd61f6b0f4d8586ca2a20848a0eac5a1c130e1d87047587bac17d60c1b0b7582e6cf5ab0b9128a88e402d5ab16913a6a82e442bda0c1b0f0d823ac2bd6168705fd89b02e9ab09e30b4882e44183608eb058385a1c108e096314008224c3e2a70b0bfaac7fc43f4a0d04b7aaded5411614f55848a85a443f3209f91c2e82f6af6ab1ff10ae488892d6ab08010f2a85d54bdf27d950f1385d5c12be08810f4e82e746eda59550452879baf2ab0bfb0b8e56556a72a6c550471876ac175617ab0619858cc12661ef3063587cac189616ab0bac87664154a1fe50557829544902156505098310c2d0609c2b62ac5d64b0a94c55a6448286c4fa20aeb0fb683044b2e15855855282abc1a4643950ff287d8c3b560bab0bd5830cc2c660933063587cac189616ab0509829541886518504e154e5617f21ff921cad6a143ec57d95b1328238c3b560bab0bd5821ac18661633049985ccc106609b304b987bcc3fe6170b056585b2c2b961dcb0be587f2c18d60b6b04798582c2d160bcb049587cac189609cb0b55879ccd12a1fa70b1b856749342357105fc87fe4b5096895bc8a9f454e62a0d053f8a958e4de297f1585fc87fe4f8096f15840092c54fa0a7c05285887ee419a23e3f0f1085602962b66a532d25cc5610021ff104288314419e17d158eca95454c08a0a570f928215aaa2b0d051ab885614a5497915840087fc4d4ca60e5064e856f43b7a169904cc98f94138670150eca8d5c43ac2176104638249cc1f209c70b2382ce42f0a16c70ba8825c43e9a092d05539f564f5e20a1b3aac82bac16da08112cb85c05610021ff13df285604d9ca1741067887d143c620a550f448564c5a417be5b07c9cf9414260c1525225cf9649020d452c5858f962ff21f950aca98794118e0927307c8591c2d8e09c70ac285d143e9a092d0553857b4ec4961e5840087fc43ffe1581367285d0450e20cf10f1885cc43d120d11351c9739414261eed04c987b0ca342174cae72c578cc9c96ce58ff8895ac2de21f5112265939610021ff10fff85d0419e21e310f44879b4d47160e58b2e93d9417f21ff90fca96a129ecb08010bac925946ae25a850fdc82a6460ee1fe51f1f8230414aa17410f1e833c411062a090f188284c40b20c43106082c44171a0d52a4b2c20043fe20b610bb082c04c1f21d990fdc881643fca6c0105098920416ca1f710bc25a99610021ff1042882944e5f16265840087fc43c4661852c629de9410a20c5105289fe9410ae1f25052b88dc419e21e953032ddf1413160ac4bfd2d57e4130a1d9511b8833c2ef4b0801341292e94934262c50b5587884c3414ba5840090a94a54a66a532d28d5c43ae6451104998788418c24ce0b2d2c2004934a1e210f909a78419b149a5a0d2830cc2be67311164050696100208330f79856042f320c610fdc891facd4b080119b8832643ec615810fd583184b82152a58be387c943b8d42a58400822741a460b232d1c957e459021e21063087984b5b20d053c12958942d7a15bd0ede8cdc42e321f630ac08271c3b5617ab04638249c2c8e17270619824cc2b961dcb063582dac189631810fa68284c3dd617bb0603877742d6a090d20928254c145a) (ReplayFast.packedGroup 6 0x848a43ec30042e0e0c870543823ac2bd60beb0fb587fec19b6169b04a09e574f77b17c10bf856ef63ed616eb047587bac3e36159b21dec5fc417e209d10f58821229b7b41d50bb35d6f63dd63180aadec2274180e08870eee85b8c1a7a0ae2a4dec23ac3ff571bd8fba82502a37b15ed215e586f6180208b50ee8824342b420940a75ec227411b60c070443952f455821ddd063185b8a957b09c5054a85b12a57b0afb315ec23ac3e3542bdb31c857b4f34215b10f58931c4109154bd844e9e57455820cbd0f71562f6bbda4cb52278522f6996a1f1cb85ed32d42e3950bda65a8ef02c17b08010f6998cf4193a4e8904de87d8c17561fab0b19834cc3c9608cb0ffa823043e69533d914c91fb2c67b55dd29ee8578cdd122971229e85974dc9a4f090fe5514f610023fab25ee85f741906083d0471876ac175617ab0fd590774186616330499834cc106617b30f7985c2c129615cb0ee585a2c2f160c4b0b558232c50e253110fa68770c41821ff50b29824842b021d750ecc85d043c5a4fdd37aa85e1486214fdd8ff891f7486221f31332451f763fe20d05045882e14e7b94bdd914c82f0ae7bb0809067254f7614265771061987f2ce58a165d0471898c4518155dd8635859ac186609330655876ac185637a905e15477663022c5105f8507763b5617ab0619824cc3f960c6b0b5590b743b8546dd844e8278c1a0617030b7c52b76113a09e304118288c2b9942dd842185e0c142628c10b2e5337696ba08490f4d82e6c11d60beb04fd8761c3e3a171d3cce8278ac1bb1eeb046d98782febb089d31ae8278adebb17073eae89a42eebb089d04f187b8c15c61fbd061185d4c2ac54b5d860085bac19366a50b1aec208c18460ae2beaec221c150e1eeb05f5877ec2d36171d069482fc2f2bb2ac105ec565766c8217f0b4aeca1747ce9495d860d8786c11d615eb0f4d82fecad115e5d844e8278ce4ba5f9d04118308c2ffe17d318c09a97615c61eeb04435c976113a0add0b6e877fc2aee17d318c087bac2dd60c9b05f885fc4ba62751d060d8786c11d615eb0f4d82fec8b220848afcec278cfa3a719d0bdb87b7c2fa623812ef69e1843dd609d1064d8221ceab20bf105c8878a410921e9b0475827ec3e3a171d3ccec75b4159a08930ba982b8ae33b5a9d0be98a0042eee168704c3823ac3dd67861060d87c6c2dd67a9dae9882fc2b53b23810f7585bac193608db3a4e826dcf0c20bf104e89d564ba61749d86009827413ca561d05c885e44ed221eb904a085a842db1609dab8e82044ea3a1791050d82bac16da5970ab8edd5648ac26d5905c882f54165208490f4d94a4411d64a351dbf5f4761802089d05b48d5829a3b1e2904245d4762e927634aa8ec278cfdda27e13df65e47618020b913b488bbca923b0c010abe82f64843a1dd9060c82e442d420940a70ec23ac18365d30ab0ec278c3c3632110af58214c47a16a1d8f758301c5581721d8f4187772a43b1f6b0f4d8a402843b0c01044e8306c2c3608eb0f7587dac3ff608db0eec82f6414320c190eee879641281601d8b758236c3bb25fed85ec82164bae14fed85ec88c8c2f2157ed8ad685ab418ed47edb7268770af7db72f105ea937842d761f110af5912d2c7db09fb11409b9b2fbdb0aeb0675577b62d0e1d87047582fac183609fb05cd8ba02f3db17310f62567b63c621763067885a14158951ed8fb1987b63efa1d7d0b2e5fbb62d0e09870ec3823ac3dd60beb060d85bac17365f30ad76c23ac2eb661e0a576dba3494da0c932a7685f3c15ee082f3676d32d483aa74ed9400913c2a9db0c01044e8278c2d220b91060d8786c11d615eb05ed831ec2af61687042385aec17f6280125d659db6150608b90b9c85ba4474209e0a5b6c3004113a0c35051a94d8286db0a11060882f92badb1ff10fff8559414aa0c150f0a834143d121e6d046882d241a720984a8b6c20044ad616f125f883344eec16e6d84fd82fec11d615eb0f4d8786cbe617a6d845a855b415196a6d97948293a94db09e32a3685f3c15ee41d5265a8a00461520a1305299ca22a8db0c01044e8278c2d220b91060d8286c3c3608eb0575857ac3d360bdb063d855ec2d0e08470bc385aec17f6280131d692eb611264ead0b1a9e8b2c75b08013b16932b4163a0c8105a382bb43fda15ed042482a9c3bca0bd5048a85f1c2e6250510ed5830cc2b961dcb184d53ab613c608930bf687c5416867a2d058e9dd6417aa09f910589a734d5aa1f0d0ae285b2463194cad840087fc4ec5a0b1d057687fb410920c490ef282f542fca091527968314414a26065052b53cb6c19a492d064e82c8c11c61dab0bd5821ac186609330b99820cc12e60c6b05b58312c3ce6357105098354cf05a287112b5892142de1492db726928b418660cab0ed58270c11c61f030f119a8b2ec5b09e304768214ce5e20848bd16c5fb41686094cb516c7794c5d14a2d8ff88278c12e60c6b05b587a2414261e1505298354c11260aed047682c72f05b0c010ff8822743b066e4d05918238c3b5617ab0619824cc12e60c6b06258272c2d56357105098294c10861e53052a825942aca1d650f4482724f39a0a350b1a85f3c2d222086bce6c7ffc2e9a6eccb4e6c3004113a0b690bb482bdc2d220b913fc885be2dd9b0c01044e82f0c3e0642cd0eb485da415ee08f70adc85a442bb6779105c850b3613c641d5265a8a004112668cd05c885e442d2208913aea820bad19b0c1b047587a6cf6c20848b066c5edc3d6e774d0adb57d362c366fb127a6c30442f21774d84f19d934dc9a25410619831ac16d60a130529821dc83aa4cb50b488a00411260b910bb68306c3c360b1d0475857ac15da1fed0f4d85aec1aa608490bf28779417a96e4d98e282e0c5ee5764d86008227417ba0b230471876ac2f560c330499831ac2d560a13052998e343b064f350b4882e44183608eb0fb587fac1a3616db05ed855ec3ff61ddd1c9893d5418b216f904fc8776410721715043e830641a9a09410af6831c41741638d84f18270c3e06))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39310b6c877743f321da322e15e84ef1e271e90b5b5a84e1802089d35719fb8c128162138fb585bac11d61eeb04fd8566c9e45741396e09504e3d36159b05cd823ac3dd60beb0b838301c3b0e48a2b009c26948c454013b448858eaffc74cb50f8e9b56416da7558bbf1d0754afc74cb5267e9c2f28fc70c1b0b0d96f8e11d61eeb0f4d9cf8e193656c2a9f1db78c3bba0c590b7c9778e2f7a1dd8b6f1c2864e5061db8baf1d9d8c13c555e3848e827ec3bf60bfb2cf1c23ac3dd615eb0fb58326c3c367a9d0bf85fb8e10b21f1126e1877642f7a09f8ab71de184ea3a755905c882a44cc696ae3860c85f842f7172e38fa085e12a5c750bd0edf58b8e18024023044e5f38e3f7a0bc4ae71c30042d220b91060d8286c11d60aeb0fb582f6c2bb60cf9307182164128160e3860c85f8413717f63847587bac3ed67762a7b1c95fc18357763864d9460aaec71da30eee59d8ef45a7288a3b1dd6f4110d7b638efd93c8ab6c709e306328299417a9736384f1821b418da088f052f859fc3afe0d1d0efd9558e3dd64a02b2b1d2bc43d2145638eed99f0c13ca081105dc5258e2de256630f785458e3d2261639bf09280a82c716f10f7885d44b4c656632f04829baacc708010ff88234419a22dc4ad31c7fc4189209e505b6820443d121ec90f1887e6c15de0aeb048a832ec17a9646386038ab04aa457863b801877c2b0c717a30ef685cb290c708010ff882cc479096063844e8278c18460a230edf857b473423bc0abd1c278c18ca0a65040f82f542bda6c88a5d1c285c92866a1d249158e8e1802095105a887d9c3bae0ab70634857b42fa63bc114d087cb2b3471707050399a8a9347089d0f4d8566c11d61eeb0bad8301c5582795d0eec8286488a166a3956091c8a8d470a1138515ea8e13c608933aa4857942e2a6823042458a8e3daa42a38aea8a0042d0e09872651c23ac3dd61dbb3251d3bc48947089d23a185ff4157a0b0ca451cab04b64570a38b4887642a14741d514005828e3e3a40a3aaa185c72fe471691067c57c8e2ada15ed0f0e53c8e2e3a17ed0ff697f0c109147238b7192c8c3dc55b238b7190c8c3dc54b23844e8278c2f460863282150c8e113a09e305518228c3bba0ba304495548e113a0c07044385b8c3dc608631d605248e13c649431de087bac13f60887047585b8c3dc616870bd18228c1125462399c09280af44775bd25015688ec4460bd504f1877942d9226feb111c278c11761ebb047582fac2d0e17fb23b05508e18c61fc4b211c5f0412814423a02187762f047173305998a1c2d0470c010408907f43d220c1925785008e10b20c5927c157f0e86e209e2b7e1c221412094fc38ba18236c3c0e4b60b3e1c566c3fb608490b8a832443df14bc38b8382a1c11d60beb0fb587a6c2d36557cb6e1ddc0c50014dc3844e8236c180e610d0b6c5170e18761e3b0b8282912d3875d7d0f485270edefa17f0b8e1ca0042d0e09870ec3823ac3dd60beb0f8d82e6cad8768c30bf859b0e3fda0a913cd08a704156217f1060085c7443ce0bfb04a0857ac2b821e1b04c85d30e3d36159b047587bac2eb6170724615a30e96ba517ca461c301caff970c38402878143dcd60c3a4a187bac193608872ca15bd0ee0060bf10b58893449d796743a1419ee0a8e870c01044e85bac11b617bb060387774f32215fd0686833d412fa09410fe085762aa87424304f15950e3c0a428327415e50e19ea0940aca1c5fc413a24cdca4a1c278c2b361dfb04c38b3842e3a1d6d05b69710a9c870c0704439d10aac8709e30ffd8301c11d61eeb04fd8566c130e2ce10b8e9090e3eda176d2e21ccb8410916c438eee826d4e3797443844e9c10cb4fa1ee3068682c342cfa08bd0eee5c10e87c2089ca821c77743e460892a021c3004113a1659052c93e0ea6fa1ddcbbc1c22742c321e19330187772f70720910f7585bac193617f105f89560c96ba08490f4d823ac11765afd05ea5560e2caa0929042487a6c50a208eb060d974c4182d518397a083002c30708010fea820d4133e2e050ffa53a0e412251dd3c3089f44c6f94683844e8236c180e4ef1358198432e507089d049e87cf417b1428384f192ff43e9216c90ef2833242fe21f1b064d823ac3dd616870b0d877ec11266f030fff85e44122d5f03859e87b8ade0717ed068e53c0e16ea172cbb81c5a1ce4fa08eb0ad887c6c17e15b038fff82cfad6070c59102052c0e180208bb1fc082aeac6071ffb06038281c11d61eeb05f587c6c2b361deb2abe5140e18020941243e9300ad207089d063185b8c18fa1fc4b081c7dac3bd608eb05f585d6c2e0e7802bb01c224c19461644b301c300413d60cdb04a0879643bb14a03846d8301cd005520385ea822ec157608eb0f7587fecb0054c038fb5877ac11d60beb0bad9e00e140e57fcac01c236cd00708872bfe5200e15421e90b801c7c6c1536169b0475857ac17d61ffb066d82a1caffb089d1560952f42dc61dd90f3e8777297fb09d10bf88326c3dd6161b055d997f417a96dfd863582dac70c975fd869182c8ca67965fdaa7e9c7f28bfb0ab504a05e7f63ffe0bf90b1797cc4122d71fd8fff82cfc9e9a0916a0fec586c3bb60abb0f48826e43ef20bd4ab7ec78f42f0a0d2b069987a2ab5fb09e30f4d82e6c11d60beb04fd8761c2e3a1f1d0bf68d44299fb75f50f8e5d3f62ffa32feaa7ec278c3e360c9b14e0823ac3dd61f530b439f5c2a1fb1f4d0b16583f62fe2777d05f85fdf617e252bd04565bdf6a4a21ed104245ddf6c2fa2d80abbec206415ca0a44a3bec2844bafa1790adbec224cb5da1686a5bec2b9410320c44a9bec24641281637d8f7585bacba617d7d956087762bafb0c1b210e823ac3ff62ac0aabec5fc482fa0bf0a2bec3004109216710b6882c6cfbda0940a8bec27441091617d8b589a1f282fb0c010ad89e1f2bcfb089d0fb5877ac11d60beb0b838281c87c216e2ad3ec221cab7a1efd0b715c9f61802168704c38761c11d61eeb05f587c6c2dd60b9b0bf882fc4f0fb09410f589a1f62da2) (ReplayFast.packedGroup 6 0x8fb109895d8c2b9953cb86008278cab96086d06368223c14be41cb058e5572e18026acb0bfb857bc3fde56cb0f4f93e2c103e3bc120e5c27ec17f608eb0af587dac3c363ef2ab65cad042ff60beb0f5d82694b6c56acbb1658783c197e0b9f377958b2e1802089d30a5830d4146a16350f1a82b7c3f020b5d38659632e3dbe7e612465c5a44ca9570cb8ba1855b456825ed30afd87bac15d60cfb0b3d8341c3d9a168d05468228cd6970a110ac152d2e3b220c1b050d823ac15d61e9b0abd85a1c2cf6164d2aa185a32ca974a4b2f699b94cb0961eeb0b2685c6c3fda6ee0b0a5dce2c3f1e156d0f8e973c49c970bfb0af58786c7815664b8b48833e43b221655060898a2294971f1d2e789794aa4971f1d1fc5827ec17f608eb0af587a6c3c36544b85c885e442e223b28bc25c2694dd15584b84fd82fec11d615eb0f4d8786c3b220c11042485c547ce94f8b8fb1876ac10d6256b061985ccc106609730f3992c2ae7174cb528458306c11d61e9b0ab682c743fda758b842483044ac69658b84f185f4c2ba60bd3062785ffce31741d504495462e14227f0b1ea087642fd17094111408306add17477d052797d343dd6668b8b758236c180e795d156098b8c3bb1728b844e8278c104616230bff82cbc3d9e690b2fa6831bc3dd60aa50f1d95df2b11716873f76823acd4d9708b84d291df2a117179105c882244eba97f0ba3518306c143608eb057582f6c2bb609b90b2a82794ef620cf8a585d218c2de1730b8fb1876ac10d6256b061985ccc106609730f399218c69c9650b85a69860c83ba75fd04715a42e66e22a6b19028a5c4acc5610b8f029182a82171dab043592fc4186617330554820cc3ce6516ca305c7ffc94160c69059f5a82e10720cf8a505c767c173e1fff3e0582cfa84171f1b0bf85f02e3e7e4c0aae05c306cd8172d4134795302ee9e666f32c0587fbc8015440b843d82fac15b5580b84f1821b418da083704479802e3d4a55e2a005c3004e7e61e5104a8822dc80661ea5064d8a704ad221eeb0b0e875b4f62573f3844e9c7cc13ba1ea523f185e4417220a9104489c18411d61f1b201985fc4ba62174936d05c7ce47021eeb0b758326c9de650b33779d77b4ade54ef38600952cc113956f3abf18278acde70c0104f18238419c20b890bc48559c13220c1b0f0d823ac2bd6168705fd977d2e9e70ca704eb8229c3fde0d3f065f943cad1e748bd385e9c3ce16da37c0a879d2bb43daa75730f6b9ddcc3f6e697335aa5ddce3c1e0877285e822943c7e156f0b9887d8c3b56086b061985ccc106609730f398a1c469c9757384f1857d4a7ea6b5534b987a5cefc56973aed9961ccb5b255f93c1687d8c10021dab05d585eac10d60c330b19824cc2e66083304b9831ac11e616f305e58312c2d561e731ab88284c1386516d041e87d04bada0be8ac39c20041a4608e30ed587eac10d60c33069985ccc106609730559879cc6ae2516d0fa0825842c421e21067882344150a6ec90452855babb67410d069182d9411c61dab05d585eac186616330499825ccc51971b38ff887ffc1426161506218270cb5661565064182954dbfa0bc927ea85bb2b5671ff10bec85a0c961a59a11a4c828a41aa57cb38632829943cca1dcf2e718253aa9670b692ed0592ce142e1e053676878fab1670b9b2e7882fac3b0e2800a859c7b545002786105f8938742d0d6f3384f18566c3bf62dc10436831b43c397b338b4898142b6670b0d068682ad4e3797333a6999b9b499127dd32b0e5f4ce149a161105e0824329a674c89262a9d4744fa1653396e09c8cc3d357933a3f1974c2b2670c010f8d8326c11d61eeb0f4d8586cfc67179105c8830443fc22900bb19c30042dd608db0bdd877641a1a0b0d0ed0917f2e46708eb053d9e9b2c4670c012fc89f0ce17225c338f5082502d86709e32819821b418da683336a9824743daa71d2b419c77542daa71d30f0e540cea3a616d537a9500ce10d21ea505f857f4e3e360a9b0475857ac3ed61ffb0fdd9524af7a7599325e99cf4c17e14bd3a1e99cf4e11360aeb047d9c64a87a75dd30bf85f74e3eda1f1caee9d86f4e3264dd3985082eeaeba7171d069492642cba71dfb15a05174e2bda4f02bce9c77ec130e74ecb4e9d234c173d49d3845a82c32e3a74f130efd5474eed265ed30f759fb4e2f765c52af69c261cbea56ed38600822743b761fbb043d823ac2bd60beb0fb587fec15360adb04a082fc4134274fd0eec5b34ec7267693140085a1c130e08eb0f75876ec180e4492a469c24343b7617bb047587bac2d0e5f5394009024adea72dc10f4d9328c2b355753854b99d4e2be21ea5064d8a704ad221eeb0bb685874f625635384f185fdc111e1f8f2dbe5b54e13c6086d06368223c2cfe1d7f069f8347413f61dfb047587bac3ed61ffb0bdd9524abca723c10b8e5b94e2af61d7b047582bac13f61e8722785e94e94a62dc0ad29c5be412aa15f8a529c7a6c2b3608eb0f75876ec2dd65c5386039524ad8a717bb2629c7ff43c19745385ed85f6c11d60aeb04fd8266c3d0e60a2a429c7f2c1856162b0619824cc2e6608730eb982ccc92c57793844e8278c154608a33d705ee4e2f764e42adc9c55b4116a1f1d05869b5843bf56393ab219024ced261eeb0bdd9124a9b2709e30f7185b8c11465460a2c9c55b4bed248a2acc9c7dac11d61f7b38c9c55b4116a1eccb0c9c278c3ba609d3044957a4e3dd6098714009250aed2716eb10f387bac2b3609872aa18b382d5277293224952a4e2d4a49c2b949c22742ada08b504869e64416ea1ddd0466834f43d995493844e9d3f489270c01044e82c341a1a0cb5055a9424ef2861ddcb049c318cbbc140938acd877ec130e40a3167053c4e3dd677138bdd9928aae271eeb2a9159c4e10320ae53e895ec4ef9c209e2ad89d7f0c41216b1384fd96f8c3bf573138acd9ed8aa62708010b349c7a4109d7d138fcc8245417aa08bb055d823ac3dd61ffb046d89f02b227089d040c8e4c417b216d90eee87e641a7a45c2af09c22741032)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6b27ea8582c3e5616ab3fad87ba4460172078f0c9afc417b16207be039081ec1b60c00be03c20041802161b0f758326c11b60bf10bf8828c42ea21dd104a08b604184209a10ad8859bc2b0216d9040f87f943ed250510ed582eac2f560c330b19824cc13661ff3048585c2c13160c6b05b593f543e5616ab05629fd6c5e8e0d35048282d94110656fcb0fdc3004113a16913d9982e441a860c1b050d8586c11d60aeb0f7587dac17b61ffb0bf58236c19f21ddd31718216417b20941059e87f843ba20820bc7dc278c9ef6175f056f8224ca1f716870ec3823ac17d60c1b05cd8f02a9ef7577b3bbdc563cc6a5577b844e8278c92f60d030b81825743eba1dff3cbd98deea1167b33060d8586c11d61eeb0f4d8356c1936667b27e15e5ee2aee415b3d99824ba92f741d514009422c1836161b047587bac3d360c9b2b619c5ac16ed667b860082fc4c1fa5a7b84d082d62d4f71f0f050f8317c83aa2c00b13ddb1ec3e1e0a1f062f92f6ad8f709e334dd9deec18ca0a6504ab85fdc2bde171f054f87814b5761e9f0f698cdc450e21db70f529ff6aef770c01044e932ec113a6bdb06008227497b61d6905b487e3c2eba0cdd2f699b6ee3dd608db0f0385d0c3c0a61e104ec82694100569bba85d9faea93777f5d0bff5c6eeb1663dd1060899b0c10917ebb84f19aaec18ca0a650bfb857bc2e3e0a9f0f4f96aee3c0a685ab55dd72ec3c0a089d30a585b74dbb542bb8bc893504a4955cbb86008227499770a350b1a85d7c15be44bbb5cd962ccdca60849054887fb42c9950bb8600822743ac61ed319b8940ecf476633b051a858d43eae175f056f87e042f6e7e6106029232ac6770c01044e92f6c16d217690f4b8563c3f1e1eb7294d9d14ce6160c0506878ef042d220bfb067c857ac3caa1e1b3325538ee13f60bfb0475857ac3c367b5abd1dc2004180209570bfb857bc3b6e730b31ad977ac103e1581060285a4477820c2104fd82fec11d615eb0fb58786ca5b5503ba3ed85fdc2bde77dabfedd6d8c11760abb2cf185aeaefb70c010f0287a9485b547db844e9cf6c15ba6bdb8b6e92f6e3c0a6ddab9edc7814f3b60adf35cd89f44b9e22500b6edd22f4a11670bd0fb68306c3fda2690bceddcb6c1802089d0ba18c6043dd616eb064d8236c3c0e58bd06ae8237410061ea520198776417b217f1256dc2684c84572db8fc793bcaa5b709410ff08764285b75b63045d9a36c2d756cdb86008278c10da0c6d058e8781413f60bfb346dc23ac2bd61f6b0f0d9836e172246f10bc85fd6e1426161506218270c19065ab2abadc30442dca1fd112ae5ed6e172217910ff083044e6b7521d060054d6e2ada5d5ab1adc200414020d412e4d5756e3c0a515ab6adc2274a1165f4d060d87bac11d60c0705ed877741ab20d4304fc5456e996a572b28455056e3f726c00bf2dc7e64122a0bc4b72dc5b6c17b66a0abb2dc77742cb25422b32dc78642d461e44bd2dc2bac3e0d5a5b8f029804ad4b715d5140093d8c3b21525b8ed083432c4b7169105c88306c3c3608eb0af5831ec2af6168705fd87c34ebc5585baf4d9e9b2d0b709a529015216e2ada1f1d04fd857ec3bf608eb057587bac3ed60b7b0ffd823ec2f766a92bdcdc24a410915b9b84d290442d7370c111df052e6e113a09e30b6e8240c16060d37041f9e9b4116a156d053d859ec11d60aeb0fb58286c1776623304865466e18021e5105a8822dc9d355e9b8b3d884843e394e9b8ab6822d4139a27f3167051a6e3f960c2b0619824cc10e61d73113554a6e189e0af70f699b002f9370b7506875726e10021ff13ef58334c3da6099505ca83154f1c20c6b0535859ac3cd6096b0619858cc12660d330b99821cc14160b4b06858352c3c660c2b060585dcc3de216f1066882b043ea20cc10b609218c3d120a0d0406827242f921e3105a682b0c176a1d753e82832e4c7461dbd0f0288404af466beb3e0d82d9c3bfe1edf0bbf8313c2ffe09cf20b185cbaf8370c01044e9818cda56681b0b1a82c9c2ebe1f81246585f3ad0370c0137f58310414ce1ec70ae382f1cce261fc6b7f5c55b43e3a09fb05fd823ac2bd61e9b0f0d89ca2d7d71e0f065f82e7c1a7e0ca70f9f9bbcafbd71e0526f5577ae3d3e6c010ee7537ae1802546b0be98574c17a6526b3b758589c16ae17f70af787a7ce616081f0ab6857b48396091cbb75c300413c642eb2a758238419c2178905338559c3b224f63044950bae14be175f056f87b7ce61621a10bcf553ae180209e32db59c5ac10da0c6d0536820dc111e177f398587afc123a09fb047587dac2af60941044885bd42c995b6b86008227413c616dd068182c0c1a6e1dff3985856fc2ada15ed048e827ec11d61f6b0abd825041122094cb8b5d79ac116e0ab73985886843bad5e6bb2c5855b4e6167a6b0fc78343c8cd715ed1e505e9aee4d61dbf0af6932d41239726bb8c58278aa4d71fef04eb8783c197e0b9f069f8329c3e7e50a2aa35c227413c6406b056e85b742e261f130533834dce7161f3ea035c3004f75608e10670876443c3615eb05fd8ad04194d7babac958d5c412e60c330ed5934ac6eda71ab2b6583004835616410f2087624116e45ab84d29e74c3dd60c0724d5c221c8b2571ab8f4f87b7c156e68aaa0d5c3004113a68ab061a828d42c6a1e350aee8297c15be1f8105ae855b4b19609a518709024c94961ea30f75857ec12360cfb0575827342cf6436106185a2ae965650ab1bb68313aa15740ab1bb685dfa8157156d359593cac11223f8aa795c2e44996a572b860d82c7411d61fed0f4d9d62ad6571f630bff52cae113a6d2b219582774e715432bb9c582694c1ba4092b695c2694e6c54d2b8ff78275c3c1e0cbf05cf834fcdde5592b860094f2c2c821e410f288254416a215890ec4822dc13ae482b044e8278c2ada2b411670827ec3dd608eb067d8301c110e16870ae690c8c154608a30eee8224c2fda1e433bac879548b25482b844e82adcd2164f8b062b8775c2ada15ed1de0827ec2bf608eb057582bec3ff6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46b78fff859542e2a1f15249b87bac11b60c072c89984dc2f5e2ac10b7f9409ca5ae1e77285b87a44183608eb0f4d92ff4109150b7860087c4411f2407104a057cde13c61f6b0b75823ac3dd60c1b04ed822ec2b3609870f4883244109209e505ea87c543ef2089304c182ee2ea6f1fff04d287a94154a16ff0f3b960dc2f5d49378b0d8566c130e7aa2b09bc7764c5c60bd8bf1bc5bac91221eeb04c49bec2ec6f0c69206b8275c127e08a705cf832fc3dae1e0f0ff787cfc1a7e17ef065391f5c184a0ad50f6a82694157e1ed3341b560dea04e52d6b41bccdc4996a4ad70f52821dac06f6df504f1500de2d0e1d87047582fac13f60b9b0b8e9c3cc3e3947d78bac87814dbae17d3231152f5e2dd608db06039f5f48086795cbeebc586c2b367ad4b6ebc2afc3da676d70ab79c75c3e0a0d2520ea8a004c5ae610ab8ebc26bca1464cb52f6b85c949dad5ed799b892b5c9daf7c61043b5db5e3c4a41d514008cdc4996a4ad733a1821da95af287139858ba82a5af2871348558b5e13c60bf90bfc820bc3e9e09150fcc9efb42bca09e53ef88224cdf6208490f758207411b67834a06bc3004113a59e706129e65c2c821e410f28825441aa215890ec4834dc116e1e05332b82adc2e4a0d250f1282a5c18ae165734b387c6c11360a9b047582bac2bd6093b0ffd858ec19b64e573c48877729caf089d0f0c91e8417b166578be99e18c152e162504928595c18ae4d970f7582aec130e6797222b82ff43c32665b200982f6288af089d0eee87fec100e08eb0575828ec1a764f970be282f543dca76e0a7cbc278c2caa0b153b0159e5e13c616590631827f43f8a093b047585d6c2e0e1ed906718328c3f0a77a0a6cbc22743c760b3b06039996cecb5799784f193c5c18ca0a650b328589c2fee15ef0b8f82a7cc12e1e9f0b92834943c4a1db70657859bc3c0a629721038df8451016297844e87dac19d61deb047582bac17d6175b051d834ec140e50970eee85964f9c61dd8a84bdc81c113960978be987814b6c608bb36c385aea9e2f089d04f19945c15ba16dd068185c0c2e260a6704ae87d74fa2e17d329ad5f45e3bfe17250abb87814dbb60b5531bd5945e113a09e33d0b87b7413ba0d130ab39785c2fa641178f029f85e8ec67f5caf0bc5ffc2e4a0b770f029d51cdbb60b5527235e85ef02e17d306009705cddce08e106709a96a842f1eb70b928313ab82f1da7044785dfc2e4a0d250f129ee842ced7817b80b8769c111e0a5f366d5c05e18024fe72ff38238419c27c66aff3df474e7ce6542a7f3d1f9c3d6e17b70ba394d6a8fcf17250f029f79cb1664e4b25255cf9e1802089d051a858d489757de7860083104148208e1067082d9ce2ce1d90a2f3c300415420b90acf3ddb9cd3cf156104a38231c184e092704d38219c3cce5ac6b773c5754a1f62800bb73c3004f4ce5fa70b20879043f221e5104a882d442b121d8906ab87f5c1a6e08b705c099d9c19a61ed50aea85f4c2ba60bd3140082adc2d0e08eb0f8d8cdc4eece287104f882a5aeecf76eb34b382a5acecf45ab055b87b4cb2ce6753054b82274e6161dd73ce9855b42bda1eeb067d87bec180e09cd1098856d43bb95967914495d4ad2cf1ea504f85259e2b4a1df0b8b3c306c2c361e1b047587bac2bd61ffb0b438221c17f62ac130085199e2d225c66bd33c300411c20ce105c485e2414ce1567352d9f19e3c0a5c678ec88306c3c3608eb0af585a1c17f644f0bc33c227480ce1ddd062c833e4b4a61e552ef15019e3d060a190edc57e9e1802089d2ce3877e417f217f9042a9369c186a0a350b1a857bc14be175f056f85f3c5122169125a55369e1802089d3f53875a416d217f7044785d7419ba41a7057b5469ea3160c9137f55069edb765f4cbf53c227413c64fc739538240c160625110bc88286c15d6167b0ab687a32e54f6327044e8278ca64e588b30938208c18461737044f825fc1aba08dd0b098784c165e1ecf2fa687bac2dd608db0f038221cce4e17d304d282b8ace4f0c010ba19ca2c100640470f5297fb49f855327be598278ac64f4927044e8278c2fa6592704118308c16260b2f2fa682694d4b95927bc259c22c129d492784f19f89cf9666127ac458a004e7157e2786008227413c61743058985cdc1aba08dd0b098784c2ffe0b2f0f679622c9e6a5f4d0f7585bac3c0e08032c138216412820c19341382f62b04f4fc33413c7a94808e28712813c20cc16660c330b99876ac2c5651eca7e3c278c10da0c6d0536859fc3afe0a2f066782844113a16910ec88306c143608eb0575855ec3ff6167b04a687a341a86721cace3c278cdd8e086d06368223c14be6cdb0aea9f61c12396ec7b5638769417ee1eef068f8227cb58d7ac7baa38a002b58f1e0536765ab1e13c6627b066982d543daa15d50be98574c17a6778724a38799412ae17f70af78287c2e3e0a9f0f4f8cdc450e21db730fd8773cc40e1f6b047587c6c17e20a310ab69578cc17a0aed0af682fd4103e1f630ed5830cc2b961dcb287e5d51e2d0e1d872a80823ac17d60c1b05cd9512a928f50fb32c39be1cc08e337114389011ceef64e47844e8278c9e6a508b060d8586c11d61eeb0fb58326c3c0e4c47068185c0c12ba1f5d31bd5311e1802089d0ba18a0041aba08dd040193f0c17b217f1256d82fc2c08f1dff32c55011e13c60b770abb8224adf0f1e370b9b8a002ef0f09e3353d9321c3d2e09570fab878dc2e6e08930b43823ac1836508abec3c27ec17f66d878475857ac3ed61e1b21035961e1802089d04f1830d4146a16350af785d7c15be0b5d044985a1c3d0e1d87047582bac17d60a7b0483875ec17367c870fb68587410920a910b265f21e2e86168d35a582a32990f09e33c7d879942fee15ef0b8f82a7c3d3e33712383876dcbbd6730b0b488207c172215ed0ab68786c9182091ca383d87ec3b9e62070fb5823ac18361f1b0bad85e443dc20a1104a785fc42ada0bd12af1832bc2bda081f0fb1876ac175617ab0619858cc126609b30ff98242c18d6) (ReplayFast.packedGroup 6 0x5b13104887d4cf2e17b5f8b9285894124a1fe7044b8579c13ce0c172b2197b4c55821eeb04439557e3dc616e30b518328cedc1595f8b8b8345c11ce545f0ff39407c112e1ed319b88a1c4102e73130f7585eec180e725f23a1939bc136a0b0cb92fc30042dd608db0bdd8301c8946094127379496c2bb1545fab4f877e42ff21f95042a8f8c4c4de16e70ff39fe7cdfde0896bfcfda42c13ce081905729fa7c46e21ef10b7885d449b3e0c330ed58238c3c4609450f1d8ad3c3dd61f152d895367e10021ff10419825cc2b0248630b18834c4142e1e890af383124122a51eebf4fc30041a820941042c899849285569f86009c07cda3e0d410ff38225c3da6415b19b888dc43dce49430f7585bac16760941284f8d5c412e61d730619824cc3b560c2b28f65427ed2161ef10b788279c3ea20a3114b887fc490c61e89050b827243c6215e7048a82564104a1663386197984b4460848b68fc7f9c100208970f699056c66e21ee70ac08308446e2376d06009a42c2de209e7051882cc41a620a170af39f564122a09413861858643f322929044e9250c3dd608db059d8301c3db20825273787ef4102e5fd50fb182f7478d6165cb80fc7f9ca03f73130f758301c110e403724515bfbeafde0c16a7f7c301c110e25c0abf7d590cbda61eeb24d55efbe1802089d061a828d4121a159ea9f7c2c34d2de0d0ca1f7c3004113a686f217782da42ed21e9705fb87c3c131e178f30f793bccb7364216a8f7d262417a961efadcd8313c3c0a1ed311c087bac11b661e10f2a87a94154a1eb70f7b9e9bc15ee1e0f3a299fc8a85df0c01044e969bc186a0a353a77c567c3c0a7d60b277c7a94134a1776bc77c8e04bbda1eeb0b7585eecc6de0c0104f1922f4e17a1fed0bf68224c11da08490f4d823ac10360c1b0bc882e44f23a7d32b1b7c300485764c6f2925575be161a0d0d32b787f04157a5092b2b7c3004e2de09d90ed082502d2df0c01233782272e2df089d273782c341a1a09d904da9b9be12fa1ddca737dd3f41139766f8f8e959be2e3a1d6d3930519be2eea6c42bd37c2fe4bb655a6f8f029bbcad4df156d2925529be806e6037231c95b0ac4df16eb0f7596c4c41221f1536b8531be3eda0c8d0ff089f44f866090cbc37c78149e262380b437c7ffc2bea6baf0be18259c3e6e178f064f8337c2afe09ff067f831a43c0a50a3377956ebeed267332b5d7c7ffcb35e0c030633824dc131e0b1f05af829fc3dfe1f7f063487814a1466ddb0b9f566be3ffe7637047f82bfc174e17a7061b828dc151e161f0f0f8797c2f7e1fbf307b8781418021fff397b85bfc3da64af73997835543f5247770f3b87a6c1336159b0ecd85c9411d60aeb0f75857ac66e20c1b0bed85bac3db6287120ad82cfc2c5e16910ac887f8414220941041c9f822e65f09e30fff9763c12ca0cd50b2a998bc3cee172519b88a1c482b60b3f0b179d51ca1160c1b047585b6ca5ae17af0f7282b941126083905a19eccacc5f1fff242785ebc1a4a650b059f9422c18360a1b0b0d823ac15d61eeb0fb587a6c14b6083b049d82dec160e173b0b3d823ec1a0e0c9b046d82c14180245cf36e78212413ca16c90ef287d2413e209b10ed882504119a1db5347b82f34e5062fd0b6e7c2a442d6208a9050e83074f0a145cf8fff85dbc615209e30fff82cfcea8e508b060d8286c2c3608eb057587bac3d360a5b06ad85b6c17b609bb0abd87fec108e1e5b0b9d8326c11b65f4f0624827943bca0acf04498294c14260d2305418238c60de0bab0b1982f2c12d95f4f844e8278c10920a913ea785b643bb2173d0eee85ef410fa6b0f06a685794143a0892bea7c7ffc16327c4f06498579414260839060a87d8c3b560bab0bd5830cc2c66093304d987fcc1216098b0be582dac3e560c4b0b5587b14e3660a310b17822a43df20aed0ec19b7f2f89f0c01044e8278c11260be5050e90874af2208a9063e87604d0c1484f8fff87b942dca0b3f04f19d51ca1160893060d8286c11d60aeb0f4d85fac10920a91050e95e442c321fe10ae8876d410415d8fb7fb82d54dc1e1fff059f9422c18360a1b0b0d8786c11d60aeb0f75857ac3ed61e9b06ad85b6c17b6157b0ffd8796c2bb6167b064d8236c148e730f061c82274c91e1e5d2647999ec2db14c8f844e85cf4ccf61dd8b247c22743bba3931244792a4cd61d488f86008227413c61743307182844843a094105dc85ef410fa089104c18353416a61fd2b587c3004f77a0d18b987c22742d2244f72687877741a860c7d04fc5343e113a09e30ba1824f42e7a0b3d350985b64107208593d999d7541686098d05c987f4adc1f089d0fff879dc2e4a337114389056c167e162f0b4897d34a1161eeb060d85bac11b60c3b0f1d8301c11d644f734079b56c3f323c80b407c7ffc2e0a600f296b85ebac01f089d2f099425c88a26e5ab7fbc7ffce3ee172519b88a1c482b60b3f0b179cbc4aa3a508b06768306c143608eb057587a6c3f360849060895d6c3d9217af0ba89042c8d3651ecb8fbc7ffc3cee1fff059f9422c1836161b0f0d823ac3dd615eb0f4d8326c2d7652f705ea52bde184a7536b97bc269485ed52f785f890a0cf73542f7b67b87754e9864776b67bd6c0c99ef754730c9963daa9ef1eeb0b75913de11b60c07309b563dec2c6508ab47bc2f9486da16c904c6543dec3260bd4b07bc7ffc3bf20bf90bfc821542f2a162f05679d4dcb6ed477785d4826a410915b77844e9d9dc1aaa08d505d4826a410921e9b04cd8566c934608eb057587bac2eb609db0bed85bac180e6a13309b824f4bfaa0c7d0bde8e4c42d720af8bb3bd6c0c1422407705aa83354fc6e17430b4887a44d3860c1b050d8586c843a08eb057587bac17b61ffb0aed8236c3c0e786735099ca0c100616b91c98501debe6e46b70b4883004113a1fff0f489a70c18360a1b0b0d8786c843a16ff047582bac3dd615eb0b6d82f6c3ff617eb0aed8236c2d76786705ea82b9415722d310bd78e4c410b21ddd04a082cf410425027296b877443ced)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfac1840299a2b758309e30fff8344c15fe0cbf49609ac4c2ada091d0af6b5d03258317d3223f9fd73458382c131818ab0305837703318192f0c8e45dcc1855d92c0c3dd61dd13fd87330613f67f630efd7d3063d4a1e0533a17530616fe3fc1057e918fb4983089d055197c0c3b99f8c18f029c97371831f3f0ab6b83042bda091d04fd877ec11d61eeb0f4d87a94e7c5e0c18adf85ab581837637058b60306ec6e0be6ffa0c5f54124e1ff70af78297c2ebe179f0f6f82bf42d5a463eeba0c227413c61edd04ee85f0c10460a2305c78237c3dfe1dbf0bffbcd04f7a60a3ef9a0c57d415fafd40e9a0dcb843c199341844e8278c12060b032c2d820fbfa8316ad3b1b87c5bba83ed410f8b675062b5a6baef6a0c227413c617c304118308c144616230f3385cdc171e089f046f825fc3dfe0d5d6e20828fd3482a1410f02bf1042ffe0afd343785ab4a5c5a141860087b542baa17d30bff82bf4d0de15ad0b5682ddc3b7e0bf13fbe91f8c3e360bed05c885e4411d60afb383087a8419599a418f0294dfdf88217ff057e9a1bc2b5a16ad05bb876fca17a1ed52dde9460bf88317d304d29f85bb88315f5307f82ddd42020a315440b01043b7617bb047587bac1a361e9b057d8586c3bf6c8417100821242baa4590e420c30041312ee8105509179c132215d5056487c7380838d8157c0878146302751d0f75833ecd1fdaf81f3c0878a41a52171d05fd857ac3c364fa0f3c0c300410921e9b04cd8566c11d60aeb0f758206c183609fb058d85bac2e3a1f1d4ec0876042b420aa122f382434132216056080676061802087104a0834b4fb818d81866982d5419aa1ed50aea85f4c2ffe172560c0823ac18361f7b05c885e448bce1e2950c08212413360aeb058d85beddd01a1818ba49a3fb83031f6b068d824ec15f6b6815740bba068ba60870d740c300413420bc522e9831c36d0308010ff8827243c520d2905c88286c2c360aeb0f75858ec11b6cc81061085ec417621dbf0677826b4a0a223710ed5830cc106609730ac08d5c43d121f5106787320618020941744093c0c3b7e0a7104d69f96c178a0b2f056c82fe4bb660a4506377a20750020c00d440c30042afabb01066a87b542baadf0104c4878a5c4020b916200be804fd15df01d780876ecb2fe17bad780c30058802fa0104a087dacaefe489104758596c2eb60a3b430082f6376030c014680826259a020d0d0ad0a8c0411d60c1b04fd87c741592ad00d180c346ce0c20871069685c7417f615eb0f0dab4063c0a1790e680d09fc2f758d01da8087815c401b501860082c341a1a15a16480823ac13f6171d0694834b4109208711d458266b92030c010fb587a6c1282084924ae82f047aa1a1018f02a040382030c8d0b0860407ec021f6b04758306c3ef6179136d082b242e9215ccfb00c300510020b555a00aa8041282695d2fd0618062c8a0d18fd00c30042afa0b0d05e087f049fd9aa01b4ae830042f220bc10ae087734f0b21f7af100c30043b760bbb0bdd823ac15d61eeb047d8586c1722179139ad82f04d9fdb401a8a88286c15d608fb38c9832fb88030c010abe834343d421da105c888c8c3bb1a801858687f0417b1880198c087bac11b60b3b0bdd833ec3df649ff2fff9d474d1fd5fff86009c64cb8160b910bc89effc3d6a6cfebdffc30041282735b0b5085c443e2208eb0fe285b6410925291040d87ae42c2155ff8586834343bb20bd90ed087f04128149ff861287954c9fe1e9b04758306c1722179138bf855f4134a17ff0f6982a9418de4cff0600826b43b7e0cad047a8583412826cff8ae08773299ff7a6f059793224197d64ffb87f823ac91fe3e75347fc2db495b948ffba8e8f9d2e1ff0c1b04fd8ba02c1ff1ea53f3f85754cafe537f0bf89e4ccaeff1f6b0b75823ac3dd60c1b0acd82e44907e1790a9bfc7c6c193608eb0f758586c1722179122f3878a4e0c1657f85f887c6c1936597f847587bac3ed67dd6b8bfc3004161a0d0d05e0970cafcff6e7f0f0294772dcff547f313f85fc4b8fe17f10f02974c4ea3a1e1b0424857ac1a527954b13fc326c84ff1eeb0f028c602b8ff1e9b04758306c3c0a5d30aa3fc7dac714275d2a23fc221c150e6f5d0f7582fac3bf6169b2cae581fe113a1f6b0ef5979f411d60beb0edd8281ce0860b0d0686832d42cfa1ddca5dfc5f4ccc7e5dbf0ad690cfc43420abeaedfc5ddcafda21a1043b5d6fe11ce15ad044b596fec37e0ad50f5293cfc2b5a1ead226f9b76cd17d61bfa55f99afc3ac660bf04aa87d54917e5abb047359afeb4de08e7044b946f42d5a64b2a55fc56b43d5a42bf2d378225a857f4ba3398987bac180e0887325f952fe3c0a50bcb25fd164c3c7d44bf8f759974af17f6ef32c5fc2b54ce7d68bfa85e878fa917f60c3044b9c6ec157d60bfa79f99d0c2b4a089736ed82afa9e7f6ef304735dcfe2e5e6ddb312d59cfe92861eeb064d929bab67f09e32ef6938eca496171d0bb69c982867f6d3f0ad687ab4177d6d3f8b1f826b42bbd753f8f6a8a004c5c24682a29fd7a4c1802089d0b7585eec180e4e6f068682c342d6a1eb528495b8fe88460bd8a71fd98fc11cd763f8aea9428aac7f1ed536e1598fe3daa71c2a31fd377c19a61ed50aea8a0042fa615d305e985a1c130e1d87047587bac17d61f1b05cd94f7cd07e1e9726de5a0fec6a6703ea41fc5d249a39703fbfef92f7c83aa5fdf39ef5ff7ecb160896afefc5c94854641d50ef38cdc4102e0c1714389cc2c43420a16a5efd07542c2d73dfab618239aa7bf0c01044e830d4146a1fe734379d3ba9bbf43ef2cef9fb7aabbf60dd3faf5977ed3a6159ea2efc2bcc15166450acefdcc4c3dd60c9b28ef5c77e3d4a6742a8efc7f9c15ce1ea525375fb7ef1be0c25398987bac2dd617bb06038239c2ece1de70ff382b9c2c2e64df04d282a94112e09e719b894b5c182e5493040b5937e3da644df84d28225af1bf0ae70ef38585ce1bd48df8fc99ec4ae1bf17672caf9ed7c11cd40dfa7899fd7e15761dfb167085c7413c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0916848a0a443b128711051b60a4613c61fff4a48821b418da1da704478297c3f7e08690f0b87814c01594918fffa1c442f4e0a8f0f0f8797c122e686f0fd485ab4137e1e050f5296ef543c25b02e848c7ffc3cee16774388682463ce215ad63e087ffc2ece1647048b8785c17ce1f170f238779c162e1f67231f8305c5b8246395f7061c47b7c29b115d88c31a410d208e6cd88e38442c4e0b570bfb857bc3b6efd110aea82b55018216ad040fb33047781fd1185f39d8dc2d5a081f5a8887b543fde15ed0ab69578b6a231ea56e6096d8b2a230c01044eaf84411c20ce1057085d1c3c8e15c70f6387a943d220c1b050d8586c11d60aeb0f7582f6c3ff615db046d94f8b7c23ee1149109d8fc9e7dee11847387a949c7e6742c708e2844168e0b770ba3855dc3d6e0a970bdb918fd342257ecdd08c7814f58e5b3ecd08c239c10ee156d2335952fb14230c017608bc0443ca20951069b822dd382216ad0eeb857b43d4a45a0ce08dd8dc3ecdec1186008238419c20a670ab3a5044ec6e1e46ca08c5ab42d4e1e47352d878143b2209e3060d8786c11d615eb0b4382fececddf011d3f0a0044118e092704338591ccc7e78bec008e3f842ebe0b9f2c5997b4dfe821eeb0f52aef831fc3d7e10ac793bcc15cdd7e1dc60918fccc7e65bed3f0c22743dba09dd0f52aeb0377c30c9b21de76f863f6e083f0b6b8283c2b3e0a3f05f787c9c10d2663f2c5f9c77b47c30c69044b70f86a17a433ec1f0c5c1c190e08eb0af587fec19b677833cae73787e7421f3ec6f0f5d843fddf5e18fffb1784122dd5e18acd82aec130ea5c1287b717863ffe686f059f82695d3c21e05267b7a7863ffe1dd50fd491ddc3cee159b0f5687bacc8c609bed0f0f1b84b2660c1b16a0955f37dc375bf47108285c2ada15ed72d073b863ffe8ae1059f7db863b7617bb047587bac3d36161b3d6a71b8618020b910bc89eb5411221e9b04a0823ac2b82420ac570ea38565c1f2e18402984db65c3d8e10fffa0b84ee261eeb0acdba38305c31fff048b9dc4c3dd6161b4fb09ed6c3bd608eb05f585d6c3b760a077270c22749cde0b0d068687764196a6e6eec70c7ffc3c0a0916f470d1ddc122da8e1856a85b5501c21f6b0ef5823ac17d61dbb0503939bc93a580e18fff9fb4c3dd609174fb0c586c2b367e33060073d876ec28c617bb0c27bdaec1b7618efba3183aec3e361463087e243b6e08694db085f4c2b4a44bf3dc966d863d3eb1a10abe87a94bfa617f149b08781417cd9361d7609274bc6c3bc61463087e24163e0c9f4cb087b542baa1dd50be987a7d6342157d3b1987bac2c360be705c885e443fc28aa10475876ec93a59961ed3087a7d634261ed0abe820ac2c66158b045a96e4c161a16d504ea876ec2f76087b047587bac17d61f6b0ffd877ec15b66137371f877651782166f058c87f94f3dad3c0ed30c7ff4134a607f453082754b7258a61c3d0876ec3f76087b0475857ac17d61ffb064382b6caff9bc61861285c942c4a09255230ad18518c3d46104ea9b0cb68c31ffd0f4f75187c8c26d5328e9791862baa6c32d230f7e85b0c26cd30bbf85f4cdaa5d861860087a7c2cde0caf0be9981fcb666089d0edd87eec11d615eb0ffd8321c3dc6bfa1b04985b8bbf431dd504ea9b0cc3d3e166f303fa1e843b76087b047582fac3ff60adb371f61e861802bca105868343411d60ab50bad825043b421dd8f9d0c227413c61fff048182c0c2e261f13047f994cd5b4215d525cd82c5bdb4308eb2c706b6862ada9340e6d0c7dacc57a0bf10bf8951fc2baa577ef2d0c24743baa1e1ce2d0e66842faa08d70407827bde34199a1d8d0829a4132e1df70ffbbc686f4a651d2d8d0ffa8419ae91a18af7bb704f7de1dd536b09bccbfd43aca105ab85fdd5d420c6905f36ba8617ce1e05242d87b54ee261eeb0b0d877ec2f220b910ff0a2a8411d61dbb0ab6822d4123a0a4d048662a8618021f6b0ffdaf28412824e6f043d85a8417d60adb0eec6f2863ed61ffb2a49672861422753f23336b2861802089d5050875a416d208c70acb822d5b1421dd50b6a82754c1ba6f32ec50d7b4c8c7e48d30f758236c15ce1e050b6c87a943d6e09ad3e4d68287fe421f6706349466bfe437a53229f6fc8618020c410520823842dc2cf218ab6822d42d1a0a7b0b3d879ec11d60aeb0f7582dec3ff60bbb067d9ca4c1619eb21c5908566b564316d76590d466c13ad8b218f7591a0be64351d30ecf6cc862bea1fff419087a3c1abec0c1047f60c863ffe8d210bea8203c10be165f0bf3b3486d9da1d9ec690c20043ffebe210534859a43cd215690ffb85c3c191e0ce70b079d51d2242280104fb87894f4261ea5298985adb224375471400bf8842d6e172529897f886194a7234df10c7ffcd0de091734378785c2c8e463ec710c239c2e4a337114389cc2b2c4316e30f718218c2f467792c310d548d49821ddd0431a1b0334431e052bfe7a8862c0a17b8d510c5a1c3b0e08eb05f5827ec173620fec910d98fde981e22186539e74c3dd617bb0603939bc1a1a0b0d0bbaa570358430c9b0f759e74c13adf4218fff876b43d4e15a70feb87c3c143e1f9f062f85efc18fe1e7f04bfb008520421ddec410c7bacde667312d810db5856781d02186349e1bb2043453f0b6a82754dea5c0218afab5f0414ee086947e08585b3f831f6b0ef5823ac17d659a2c7e0fd3042fa6563f6a6075f062c2e0c6963e0a1f0416fdc7c1857ea75030f8317d32d2d7ef06134abbc1d9e087bac180e08872a098b7048b258bc18ee7828bd67836f332f6974f06be46081ec9e0c5f4c15c617070443823ac3dd61e9b0efd9bccc5781edc1860082274186a0a35052f85d7ccbbdd5c1b00e830032b830cb50eee79706854640ded2e0c7aa43b520848c2e0c559414aa16150ff28284cfeaa0a8306918a3543b09f1c18fff8776417b26e3f058c9de0c2ede17af0ff282954490215651db588d035d830c01043d9bb4c17d617c1056d82f632d830c017d609f5f472825a7ac360c21f41959) (ReplayFast.packedGroup 6 0x1d653a88673c6100294f1064a82b143d8a6fc30ecc8788411e194f1840087fc5c2a20a55060a8205414261e89787882344ceda08f139719177be1e30801044e82414957a1d99050085fa4c222df715fb8c2b75ca61df71844e8278dc2a287710634a46c43dba082306118288c2c460d5d6e20828fb0ee31f170ff38205d18c20c16cdb8c7f9410021ff170a8987b43efa1fcb0415830ac1456162b0619858cc12660d330b9987ccc15e61f8b0b258342c2b16176b0eb98202c2cd60c8b05998295582e2090506628d684153217710f18875c42b021e890bb2825243bd20b3504e0705c63fe2e1511240875942aca0a131db587a242fb20d530514875e36ce308010ff8b8545d0e20ca90b6a8275418d22dc10acd87bac2dd6f8710ff2a91c4c3da1f7d775887f2c18560c330499876cc10e61f8b04d5876ac3ae60a555958823943d121e310b78833c42e820ad0d238c5ffc3dbe1dff69587e1c6162e1f170f7387f9c89ede871840087fc5c2a2aab130f687df43f96082b0615828ac2c560c330b19824cc1a661733043987dcc3f1609ab0ed58562c3ae6166b064582ccc6ae2f5b10698878c42b021e8979d882955dd6208e559587cec7c2a20c95060a9a8e4142616930bb170ec6113a09e370a887b7410460c2305118588c147ea1010f8b7d6c610021ff170a885bc419e217410ac0878853d6208150f4482344120a4abcd4d8c227413c60d030b81824bcf6660b16c8d8e86c496da1fe6d0d8ffac4d9a66127040b7fac6182e763f265a8ba833d636fe17758c7fc5c2a261ed0fe5820ac18560c330b19824cc10e61f8b0ed58562c3ae60a550eb2967b43d11aab18bff87b7c3bfe453f0b1f6cac62e461762e958e8f848a7edcb0f158d884ce6261eeb0bdd8301c9cde53eeee58c58fdd16299d10f02ad2c48c7e4bbf37796d2c62afa71e10fe5820ac18560c330b19824cc14160d0b0b35a22c3d1631df905fcb09442e5d88b1cce88781447021eeb0b758236c180eb95170a887b545002f2e1248e85a1c2e5eeda104e763cc618028331044e6dcc61802089d70a88334cf1c2166b0499830adea621dff0bff87b7c112e0c696e98855f4e3c2163f0f0288e043dd616eb4198c236c2f760c072eb7774c68c7e8d310f02b8d4587c264eec698c7814f1ddf531844eaf8c415ba09a55298794c79bc2083ed298c2c5c18d21e057498820fce3c29131392e7a4c618021ffd18c0a24c63dd616eb046d85eecabfd91318afab03043d5a50bd0adf604c62ada4e3b0f8e6f8c6113a86310f6e87c5c18d209a50f02926ecd8161706eb18c31a4ffc2eed0f318c26959861a6318ff3826952fa1863184d2b30c43fcecfd0ed18c3004113a1fff0eb482da4158e15970bfb8223c151e158f0fc7a30c42afaa431056a85b5415ce23811d308276398630c6951e8630c728620c4f40a8a20c4141d94318be9826952061a431c818857542fa62801062785a1d02a208eb050785d6de0618831d8d08783be0631e0f58d0855f43db190318573831a43c0a55dee018c5c1c190e08eb0af587fec19b61fbb72706bf4680222ce0e7e8f5f443c8ec7d10634a1f43afa374134be8e1f443c0afbc1060b71f463c0a1e46c3e8fbb44fbce1e46dde8c30043ca2095124b382a5b57a367970f839115c15d6163b332d74f462dae08170f02b474347a31e05776870f463f220d470bb3831a4b4b5ddd18bc882e44e86a440b38bf737463e360c9b047587bac2d0e0abb287b79746173674c305f58761cc325f9d18fff85f7debc2e9d0cce8e0544112de9d18fff85f7d02a216fec4e8f854416ca0d23328674747c6a21d63776885c5d83a308bf2f699590c3dd608db0443a6883dda3fb91556885f54101e7a230bf36db4735a27a230600822743ad20b690bb48783c15ee51a7047b66b4615cee050f568c7ab50ea1aad1860082275b6a2a751061a828d43c6a15dd049387d5c16be178105aeb13448c7ea4d13fafad3443dd66c530acf6d346febe1eeb067d87bed74a1a4d1c7a885edb89a3157d3faf998443dd6095b0bdd833ec3df608870f0687b8c2b3e71e10fe5830ac2c560c33049985ccc10e61d73059987a8c2d5ef75173a863d46adc61fe6fba8f854574a228711ab8abe43cea396510ff369d46abbebb50e3a8c5f6493a18751f0a892c2c8d35bb51aab19fd7bb6a30bf70f778779ca82668f2e5a8c20042d0281510b936cd4610021e8140a882b5bc6a355df78a8aa54572a216ef04af87d7c2fce16df04cf87b4c15faf9510ad6a154417f217f905e79ff8c1a9d8551f0a8acc83f2a3f4c105db6e547d2a2815137798205bd2a36ef3044b6a5462faa159f40a887b7be2a315f568a86c547a0423e30e8a8fb705cb819151e7b08229bc2a30b0f7a106854702a2fb90e0a8eb14502a315f55ec87f94683faea210f758576c11b60aeb0b6c8286c19761e91047c82f532ca317b73c309797417b20a3904228346374a309e30f5685e7cb0c6d2510f8e87b3413f608a327b07494613c61d6d05b6aa8841125c2518fffab1442daa1ed504d285bfcee7e0896d628c7ffdb0a216ff044b831a588a1d451b4379c7842c567823242971146157e658b39c57e146500254f704c3761463ffeb0510eea9d04c122efac124b891ddb60a38051502885f4dc0a3bbc1060b681463ffe0916e028d2f5c2edd8051fd6087bac2c36159b04c39864d9f21af9184929258b9f2361032f9863e4610920c013801a8b042fe20bf122be85d24900587918ae09140bf7231fff05348331c132e1df70ffb85c3c191e1e8f05c78213c2fa609a57ec868e4618026f4304d8985c3fb23bbc10b076f6463ffe1d630f6982bf553220a6906638265c3bee1ff70b878323c3d1e0b8f5cc8831a419cdb99186738583cddce4b7136ed6a6463ffef4215b4885f0c2cce09670f9b85e3c193e0cdf0abf827fc19fece910ebb821a524421716e748c56b48c7e0c690b8b6da463ffeb29106018319c126e098f058f82d7c14fe1eff0fbfa2a4412eec7c1068b62a4610d29221068b6ca463ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d290f8e85c74778209e3246f9dd731a53089d3481a93043bb9d5298f568775c113aa7890f75833ec3df60c070443826950c41e929d72485b5b525309e3789485c4d5851f12984f187ffd0c52086d063685c3c14be1fbf0ebf831a5839281510bbf85f4c1a3a09fb0efd823ac3dd61ffb046d8221c134a9a20c314ee8a5f4531ff760646e8a7b8520c6955149a79c114daa29de14bdd2502a2f94904f1b08a418ca0a65054fa20238453a4710be9b7504b4b5bc298afaa1d23b8531fff057f8787d5b91ac29da14a10a43feef4298f47b032368530c2704938219df79281515724b2d430853e8290fab857bc2ebef5c97de47a0a760521e3761e4a05455c928dc8d814c278c3ffef5c977e487c4c11fe1dff063485f4dbf931e05409887cfbdf93cfc90534a43239f9309e30fffbef2418ca0a650af78787c153e1e9f43e4c31a5a7e1fbc98fffa6f2415fe9dc8cde4c31a517920adf44a487b7b1793dd4169e4a25243acdd3c9f1e4a25242dbde3c9fdc8a8f271292a470e1e4c7ffc12ae0c370b9ba2524196d9dc986478597d5b931e5f66e4ec325f3a18dc9d9a8bd7263ffee9c90bea8235c13de085f0b2f8357c11be17e70634878159a41e9c9c0a8b8725a19289c98fffae3242dae17df05efa8723c393175f6464687270392dbe0e0e4c75fd899181c98fffb3b24134e170f052f87efc14febe48e764c7ffdcd92085d0f7f87dfd5fe21fdef364f1b243fee80c8e364c7ffdb5921e5f616485f7bb593f2c906138249c3cce172778d08229be593089d6da487b75a29192c9f0a8a170513a2c750e164c278d9e921fff57248269c2fae0c1f042fa3d239993e4c904f18244c3cce1737044fae323c993cde15724b1326134e17d7060fb83237193c8c95464ab92410bef0c8d464c5e255c91c8c985938335dde91f0c98ebfb8323619315f55724743261a6ee530c864c203db461e0c98fff820dd1e91c0c9d0a8a03275c920c0effa4c5f4dd891bf49865f8269527819f49d72485c9bde930adf7e046bd275c920ad6e7a4c344d5c918f49ca8487efbee931fff0bef8567c107e0bdf0b6b828fd22118749844eb6d243dbaae48eda4ff02522119b49860082105569317890533a4d2316931df905fcb09447c61d349cce88205b26930c010fff8310414820b890bd38259c2ace9548cea4c791c18d26a5b5aa4a054524921f26daa4c2d9c134a7de6caa4f15243e4ebf2106537152702a2ea4905b37e526164e0cd70af78297c15bea95164a4c7f9d129317d373187c5262efe17d339b1745272a12ae49051f785263ffe08ff057f87efd8c9217dedf24c75fd2a11de49860093cd5edc255fed724c278c3ffec64905898559c116e0aff0f8b831a5da81c6498fffaa9243b4a0a2706abaf1242c3dea4984d2b3a2354931fff49248259c3e6e0c9f5e24833fb24931fff66248319c126e0b1f0fbfaf126c54688214244671275892ec4984d2b3f4358930b675238731263ffee88958c482fe42ff2f0490bd3828dc3c3e09170567858bd09121eeb0b0d8566c8eee7e373cfe7c1261802d38977c48238419c20b890ae387b1c3c8e15913a9f831a5fd11ef89ddc4bde2418d21f6743f87de268a7e1f9705cb87d9cea7e625ad3c4c278c3bf609872b378b383771309e30632829943cca0b5705f38773c129e0c692e7174e278712162705ab877ddeec1c389eec4831a43c8e1f6773f8776271b12cf610fcb82e5d39421f66c6c4c300411c20ce105708571c3d8e1e4737a88306c1436161b047582bac3dd60bdb0ffd8576c11b67866d8c4c30051d1208410ab08351c198e0d2759847fa2618361e1b0475857ac2d0e0bfb301b73a263ac6eff0c744c7ffd31129689051bb74232d130c0172448794416a2158904cb8235c13aeaa890b6a9466b5513b28914008261c3dd6e288d944e72256342157d414478a2611b617bb0603b93830513156d045a827349ba60b0cce44c2adcf7261eeb0efd8261c3ffac0310ab69364dcb41e489fc44a0025ffe2e5c0c244c5badee11f88984ab877ddb11309ef4a84662263ffeff08f444c77e413aa15d50fffb0225be121f9106a38255dc5620c36e044c7ffc2ac2ff0984a3a4544174ddf098fffb5c24198e09970efbb8ac4191df7098bdd8301d5211d7098fffbec241a4e08d704f7bcc842cbdfb098fffbac242b12cb21051b7ac26113a1fff7e8482e25c44217a6d984c30043ffefd09047085b842f4ecf2106537f4263ffe95096e84c787d9dc19d0986008279410226ae332b1634262dd60b5b046d8301d2d819509c88482f7d97e209fb0efd823ac3dd61f6b0ffd85eed52134e6f479882c3415aa725f04da91d0b2213c10946f082fbb42130c692d5d704272fe2fe08c084c55f53be1fe09f504abfc5b4121d630b928277c102e0c690f02ae844867e7547231f8a0042afa9df169e88229412ddda09d238826953fe1ea09f90485b5410d2bff10fdb7c8268a7e1fb70f528205da7a21e0566d096184a165fc098600822743ffe0c35051a857bc14be1e5f0acf82e7d30121edf62d0855f43c1a156d0bddb4d043dd6b3f0cc04c5f4d60424c52d404c7f9c18d274eec404f4fc43d3df00984f1821b418da1e170634b8fc5efe2091cc004c5b557fe1fff18f6ab8ac37fe309d52789acfc33fe3a47177f8c5f4d9fa1aff1c8d0b3fc727e2d7f148107dfc613f649bd273775fc7c6c20d3ecbf8c7b4d6e61e7f18efc85fe48a7e87f18b6a831a45b82b151759085b9bd7e3089704d2aab4397e309e30436831b5cb41b3f18eea9bccba7e317d32d5d64fc7c6c21feef1f8c7815cb4209fb0efd823ac3dd61f6b4798677c63fe2e1515b38a91c42dfa61ed0ebe87df4135a0b630fe5820ac18560a2b0619858cc12660d330b59821cc15e60a0b054587e2c2ad609f30ac5875cc1016166b06458d5c536e21fd93861a73c414620d310f18875c4f8221e895e7882954168a1d857e78a2bc43e2e1fe7040bb8d84182d8af18634b0ec5db82453f0fe787abc13be0aa57c289a9bbf9e3bf71044e6f3c6192a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc65053282c7c193e0a9f05f7b4fc502a2b4a8c66ce2364184a1ed50f2a87a94134aa8d94e3482fe42ff2e8d9061fa054417fde8d9f0aca544351b317c370ac82ddb11b390d90be1aeb05d6b20b76c86ce71a417f217f95faca7464ec7eb6d0dface0545d16217d35b687bd663ffe156104a38231c184e092704d382e9c10ce1e674e34877e417f209c75864b2d4584a1eb598fffb95642faa0d27046b8203c13de085f0b2f8357c11bef3a90efc82fe42ff20bcf0bf3831a5aab2763f71a88758dac61d5598f6a96ebc3b3de5598fffb0164184a0ad50b6a87b543caada3170ac856243b120a37069b82694156e81515590785675692f659058ba81443c2e1f170ff382f9c134aebf169a4a05459fe1f6598fff82694114a9a59052f87efc2cfe1d7f780485dfd02a20bdecd2cc3004113a1fff412c830d4146a15ef0f2f85d7c15bea9510afaaa02304b3b859662c85c7c153e1e9f40a8a4fc417ddcc59cc2c8300c3bfe08ef0f69a0545f0b2092f05fca04255851f8598fdcaa6c370b3e1490afaba74330b3c85940a8857fd5891c859d72487f7c147ec5a905fc85fe43f9e7fe30ba7701661802089d0fffb64643bf20bf90bfc87e542f2abb990eb482da4158e15970bfb8223c151e158f0fc7a90c37733089d04f187ffd8d320add04818340c2e0617130f898299c1a6e08ff058b824bc2d9e4563063487bac2dd608db6ae098fb4f5e20c1b050d823ac15d61e9b05ed8576d53320b55066a82be415b215b8d4ccf4664f7da1ef904f289a045221d1998b2a85c54a16ef69904758306c13b69d090adc8212415b2099b236e82bac2fb5f6998f4d82f6c109246dd040882b65fca1c6998fffb4a643b4e0837052f87efc3afe1e170634bc025e5330bdf40a8bc523a5331fff468cbb26415fe17a7051b8787c3cbe162f60a8b8523d9330c01584c879043ca20d510ac4822dc172e1f670634ba4a502a20ab70be9b52a5c2a21ead3437b51442afab169062b6c2661802ff1905208238419c20b890ab3a7523fe330c01044ea9c64186a0a350af782b7c3fcea8090afaa054552a217d3661869c6613c6931940a8ad2a42fa68b19063282994153ea10905f362c6766321f1745a46cc6618d27e176b1864c675c920a3f05f78205d3a320c690eb185f4d55a19d19851f8205c18d2763f71a8634663ffe0c67049b82c7c16be1eff0fbf878bc1a2ed02160a887f7bb2331fff6d18a446562320c030633824dd1dd1b119ff54855f5c23191198b3fbe5a3c2330c010fffa38643c821e5104a8835442b120a37069b822dd31d18e19844e8278c3ffee15143f482b743e260a67047fa5fc58fd21dff40a885c94c3da083f4ef887f2c10560c2b0515823bc186616330499834cc14160a8b0fc5855ac1a161d730405859ac191635715c0cb2ba4162e1e05480c8d2346301b81985aa857543baa0b17480c87dac11d6175b0eec82c653fd190198600b77442c361eeb046d85eec3bb2e881168067fa7c2a2a9b16f2493cd525921f6b05ec821bc11d608192c7085b3b8fd317d3677461fa613c61fff70a8b47a59dd20cd30aea85f4c3ba609d3057f85e9c3c3e1e5f044985a1c130e1587047587bac2bd6175b0b758301dc29271e1047e87f2c10560c2b0619858cc1266d8510fc58342c3ae6080b0b178d5c5e3821fff0b12b0143a3d31fff40f485e9c2dfe81517364607a77dd20b675a546fba6180281516d6487c9c1482ae48e774c758dadd18ee9858f87bfd87521f7eeb74c227413c61fff597482b742e261f130533834dc11fe0b170634b7f2395d30c0104eaa24c567e1b2e984f187ffdf2d28ce905898559c116e0aff24dd85c1c11d61e9b16e09045c3e2d8ce9860087ffdd1d21e410f28825441aa21589051b824ddfd52157d4c74e85a5d251e8e98fffb85454ad21f7f0bd38787c3cbefea90abeb95a4e3c208fd0fe5820ac1856162b0619858cc12661733043987e2c1a161d730405859ac166635713c708a1c4122e1fff70a887815b0a2162f66b4bab44137e55234b1087bac2e0e0c8704c3823ac2bd69fc10ffd8336de381cd698fff824942c4a17af0bb7a0f84aabde5698fffa25a34ad30c014e348290552d1f9698fff8769c106e1fbf0ebfa71a352d3fba905c4ba92312d3ae490bef7c5a75c921f26d8b4d2df43d46163b3d2d87b8b42d3e15140a89c784156e1fcb0615858ac2fa609a50619824cc2e6608730eb982ccdf8d228711ab887d9c18d21e055134824942c4a0c570b2bac1a49b2e1eeb055d8261d57a2afd0d134fab443bae571353c47f1a6152e08695610aef4338d3bfa904d385f5c2e1e085f052f829fc2afe950940a885dfc2fa609a565f8827ec3bf608eb0f7587fec11b608874d108785b60d3089d04fd877ec11d61eeb0ffd8221d7f424feedfd4c2005df5209817d147bea7f7520c5d064f8337d61920c3f40a882ffc2fa609a50b8b831a583a1fba98400bcea42d020c270493a7d2502a2ea490eb37cea73b521f9d058f82d7d0752ae490fef70ea7039283a9c0a8857fc2fa6e631068b676a613c6c5a906328299412ae09ef0af7b622502a21e9f43e482f9b8b53b1a90afaa26a5335217d560d4666a702a2c9a964a487b7b9353ea495624626a63eaeb35164546c6a723521f5757a4646a7f812ae4904cfbcb238353ea497ae485b7bfd539b49525487d9d9d52eea98ffb85c3de851cea9858b87ffd4d520aff0f0f8797c3f7ecdc8d354c785c3fe2d2a90f848255c3eae17377954832dd02a2ae4959a87caa63ac617d34e2474aa6113a09e30b23a272502a2b4a90be9ab2a410460c230589afd2359530be70ff3b3a242daaa630da54c7a7d48e1d4a98eeb9918c3dd6a788d254c7ffda15209570fab85f5c186e1e370b9ba22a55e91c8a9f524832db11538151065b85f4d87a1d0a9860087ffd52521e410f28825441aa20b510ac487624132e0a37069b822dc18d2e9290afaa0544ec6e0ab70be9b54a4152ebbd10ad287c6c11360c9b0b4d823ac15d61eeb05f5824ec3ff60b07047d877ec150e) (ReplayFast.packedGroup 4 0x1002fb3904c0829a5dd51fb39840087fc43ffeed390f4087e4411120d470f4b8255c3eae17d7061b878dc2e6e9c690efc82fe42f2ee93957a47b4e63ffea9390ed28355c17ee16ef0f778307c2c3e0d1f0f8f8227d61921def40a8bfd242d3de939c0a8b09435273089d04f187ffddeb2aa39056e85b74180617130f898299c1a6e0d5f04ff823fdcab21577043482c5d3472083f0f52878159b42ccc905fc85fe4125e16cf23f19ebc3347381513277be30354731fff661c8769c106e088f042f8297c3f7e157f0ebfbe5a5cab21df90b3baec45e0121ea5794c730e721920c010fffba0e43c821589046b828dc3e6e08b772acba4a502a2fc69055b7a0e63ffee3d9067f82bfc2f4e1e1f0b2f8797dcab21e77048b87ea5c29215f574e8856943c0ae5d143ec82d5419aacdd16af085fc417e21eeb3bbea34230fb30c0125019840ce0061eeb0bf882fc42c36a39147c8878a41562879128b178f674bb21e470bf387c5d38d21df905fc85fe42f2a17170ff382f9dcbb2086940ecab924102de5d9f5ac8239b4bb30c010634bbb64148208e106708349c12ce156760ec879c5e2d2815105b3b1f44c9de17d328b170767d6b21746c0ece05457eb21ed50f2ab8564c9ddeed98600822743c0abad90bea830d4146a15ef05af8337c15bea80940a8a8f2375b3b0c9516c827bc3ebe08df4e3482fe4179ed5593b1fb8d443ac6e630d16cc278d19b2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| pos 59 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| pos 59 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| pos 59 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108)) (b8 : f 8 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b42 : f 42 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b59 : f 59 = false) (b61 : f 61 = true) (b68 : f 68 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) (b108 : f 108 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 76, 84, 99, 113, 118, 123, 136, 155, 169, 193, 207, 208, 213, 216] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| pos 59 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 84 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 118 ||| 2 ^ 123 ||| 2 ^ 136 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213 ||| 2 ^ 216).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h118 : (2 ^ 118 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h216 : (2 ^ 216 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h76, h84, h99, h113, h118, h123, h136, h155, h169, h193, h207, h208, h213, h216]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 118/2=59 by decide, show 118%2=0 by decide] at ek; simp [b59] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 216/2=108 by decide, show 216%2=0 by decide] at ek; simp [b108] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b59 : CertH5.Sinz.extAssign p w 59 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (59 : Nat) = CertH5.slot 58 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (58, true, false) (by decide)).mp ⟨i, (coord (q i) 58 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b108 : CertH5.Sinz.extAssign p w 108 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (108 : Nat) = CertH5.slot 43 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, false, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b42 b49 b56 b59 b61 b68 b77 b84 b96 b103 b104 b106 b108
