import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42334217805837)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 43433863667727) (leaf 81605370651179753903570950)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 79724190736521))) (.fork (leaf 97316511015053) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))))) (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119309428007063)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579275)))))) (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))))) (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (leaf 59926403964965)) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131404458746027))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 106114751783085) (leaf 106114751783057)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))) (.fork (leaf 64324987412501) (.fork (leaf 64325524299813) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680295)) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575969)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125705)))))) (.fork (.fork (.fork (.fork (leaf 119310502109321) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 100344827885064449117683724) (leaf 121509793849485)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 121509793800333))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 100949364644899552838074382) (leaf 122609573945547)))) (.fork (.fork (leaf 131406606508239) (leaf 122609573945487)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62127843434573)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 114912858317001) (leaf 123709085573325)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 114912858284177))) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250521373594038632592) (.fork (leaf 64327135158341) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 47834326425623)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653)))) (.fork (.fork (leaf 141302345490649) (.fork (leaf 123709890961617) (leaf 141302345474265))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338227769512) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 70926084186193) (leaf 111225898279995991999184976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 151729562424653919393988822)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (leaf 4260127)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4227409) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4342097) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424073))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4555173))) (.fork (leaf 4407719) (.fork (leaf 4473255) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4538821) (.fork (leaf 4407751) (leaf 4473287)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4538831) (.fork (leaf 4489681) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4555261) (leaf 4407807))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))))) (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543928876) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 11677425710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))))) (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37716295688) (leaf 38387613732)) (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39595999320)))) (.fork (.fork (leaf 39730249820) (.fork (leaf 39998783592) (leaf 40133034092))) (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879))))) (.fork (.fork (.fork (leaf 5128809) (leaf 5210739)) (.fork (leaf 5292669) (.fork (leaf 44162933309) (leaf 5472915)))) (.fork (.fork (leaf 5554845) (.fork (leaf 5636775) (leaf 46981849669))) (.fork (leaf 5817021) (.fork (leaf 5898951) (leaf 48458424905)))))) (.fork (.fork (.fork (.fork (leaf 5980881) (leaf 5997267)) (.fork (leaf 6062811) (.fork (leaf 6079197) (leaf 50471936591)))) (.fork (.fork (leaf 50606170703) (.fork (leaf 6243057) (leaf 51277341265))) (.fork (leaf 6259443) (.fork (leaf 6324987) (leaf 6341373))))) (.fork (.fork (.fork (leaf 6406917) (leaf 52619682389)) (.fork (leaf 6423303) (.fork (leaf 6349397) (leaf 53290852951)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6431319) (leaf 6587163))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe55c144b381cd01d76078803c823c981e5751fe120c8fff2adba229c09140730075d03b6d1dbe0ee6a8ff090647ff953d5146e051c051d028ec0e740e77076501e281ede07b807bd81ef91efe07c003e103e18a2508ad702770336c0c0c0a2b2a7c211d00ea4cf8c04b31477416b6460e6a7b3247caa2c555a04d3a1351098a558603d8228b8aaa8b22c029904034aade2291ab09313342342f5082002241d1e5eb1bf04bb025dc0f60881b42991360108443a1c06c7832391bd40c6a050f25dbd094c0452497a36d4998422b7c0ae00d874362a36390d8806c606c781b400dd406f806ed01c201b7406e80382154656b42853402244921868ba346d19cc067606af835e976fc3cfd308a16af03d830a501e5e8a4e2a97154c8aa7632c3598422b7c1b0e86c546c721b100d8c0d8f037501be00e100dba037401c12a8cc241d0da08da66a94a1b100d92087e06db837d986a4151019bc100d64d536268220154a44712b30864f4d51f85d3a1b41245a86c4025c813041c5c102042f3217d23164cc210ae00d875ad0a1b1014cc77560f788aeb2a892620513be0f3f4b57c2948483aee3865520496452782a69a9fe844a1952014c808a28f2f43d8221d8185404682497057f99cc4620a1e7e96af1a04153e885283cbe10fc1de409c3077942da4ba7a21487a8aa5f216a8a9e28e67a96909076a76a24a81cf751d20802890747ff9535d10540927072f83b3c0edc877007739536515ae0b6702da03add19b6051602770181a980c1da9181d37561ffe54ba2a692311ca8fe3eee1ffe54ce03ee03e3ea3955248a98454c76a6483bfaa38551c109dd50ae09dc546047d3a1e0516cf501e0b684e2207d38181a899c2e9da90c54b742f20305c0f940fbfa8e554b5478fd46faa5921e300f2d51b6a95c8ecf03b803b9ea3943ffca94207dc07dd83e3c0f90546c03bf23ab9a8e00fff2874a21983e855274a93c075aa8ff0e7ba8e704016a49a10501cf6074a288b35251181c52f91cff547e0e65549147cd547f85d3b51fd17940c4707df013b8a8448c0e07d3b4be4a8fc1e061ffe0434072f8399c1d0e874603a4813baa3043ffca8d88e7b076781e300f8c0f8f43e503e6809dd50d61d1e0606a22d0606027754228277542883ed013baa32c13baa33413b8a8cc5424460b83a380ee150ae1e4f39861ffe0e86076d01f611f6e545643a101db01e3c07c607c701f641f6c54224607540a8200351451034079207955424aa1ca2edc0c480c4a03a401dc81f36544827110fa6856b8336c145606060322235d91af68ce60677819c80d020680271901e01a5f21d660800d435440b01d16a125509d0bb40ede03e083e58a8560efe425913888a32e1f46a8520c86a80f48f01d5f0c0ea84504006a11a10300c0d508a0c0d501aa808540103a603ffca812875c03c483c5c1e3c0790479303cac9c440f1a6a0822d9c0b6854071dd550e246430336ca5180eea42595195866dd3d6874b81cbaa034336e946428ac19b74e9e120e892a039a518b866d810011ffe53f1440b8229c1d9c076c076da3b7ca7e60769697c88c469e942b5c597b25020802890747ff94f8510540927072f83aec0edc877129f2a2b5e6e9c1da9a5f20eb7451553a7832634f79195d4f4e1ffe53d343a103c781f1c07d847db938881f3ed28e6877d28c851583ffca78c53bb43ae03c5c0f208f26271103c69a5f20c8629460eea820023ffc08120e7a0743a1d18190c4e222946138c5a5f21cc6a7728ecea74f0fff29d9216a8a74cd3a7476da16d1e01c3ffca74e8764076da3b7c1dcc4e2229d33438910cc50f41d6d0c86a7490c862717010011ffe530d454d81538153c0550076781ee40f8c0f8f43e503e68080a040802eb017601d4e896629a7a2b5c0b2c2e5c172ca16441f16d35b077b32599301e84f003ccb4e015b6c84c60f56b12ea9bb218b8191e8d7646bba33980ce80d27034b07e559e24241993ee5363435f235f919cc0674067b01aa41ab40d76067d032390c6c536542420235895c43ffc16f4cb523a528c9f46bb218d819cc067c06ab9371c5a3411d0a6a64d8164ae21100a6a496760b6eb6638b3b180f8b3b01e85301f0e420f88d2f902cc83bd916b653365984259d81b0e86c546c721e85301e06c403630363c645806f806ed036e80dd0100d24f6b27ad145d463693d69d2f16b8927b50a001200027a028b8a6505329427801e657629459ea645459e1a9c8d4f4673033ac0d7c06bc3a530582230887f180c408c2a061381e65660e8ce606878345c0d3406a906bb0130066141d294269214981afc950482bd4e222982a3ffc0ed007c847cb83e29a5194672a6028eda03ed14a3294743ffca5ee876e43b881da90e98d2f926720eb782da0219a87143ffca5e407d203e834a326e1c2e9d0c98cce429712306c0c1c0c1f05ab8646073c48d7646bd233980cec0d5f068dce72a96ba181816ae52dd2876518c82da01e040ef449ee074d337768c543ffc0fbc0f7e03bf218189c6e85aa0c8c0e78993dc0d7646bba35e91d5c8ce6033a019d80962086606af81a201a3652bc4517814640f68b3b61eb5465907ff94660925004d444d3ab484626607a4479ba12e4098a0f5a43da22938a55404c0441752a682ea02f3894048422a537040147ff83cdd7ada50e4420b2363c111c08db05678366842dc10050c9885321eb688635a1c8841646c7811881bcc072004ffa32ec63343edca33e3e7e08e80516294321d081e3c07d998ab527645db01d1417540baf030305ac95e84462c06b721ae119cc0ceb0339033f816b6cbb608008fff2931a12d012d4096b073301e241e2e0790479583c690c0c4bc444ab83a6d3a28059905adc9e187ff949801d0f38ae0c0c4ce442002241910d4086b021b039d81cf40749073f3241d163c072e44b302d6c241a522d4fc3ae7891aec8d774673019d01a4e0d2f06af81af80d2c06aa06ad835aca4668538291aa22ec0c5c097a1a2a22eed3f2a84680264af6f8278946dcf98548c430ec7cc21176062e1a2a327e227ad48105ae239e246bb235dd0d788ce6033a033ac1a4e0d2f06af81af80d200d3a29031484c64ac84f42907813c40e728468031c9100993f8bbc6311e89df0737339e501ad48342c8839ba0c98a15d029904034431a852824fdc1eb829c029de8edccc212cec0d8746c7239b90d880d8f04ef81be00e50100d1cf1235d91aee8d7a4673019d00cec0d2706978357c0d2c06aa06ad835ac1a3609a74262946d80e7084f128f081ce50a641b569b010468031c861d90a70283a0b604923a1c539e246bb235dd1af48ce6033a019d81a4e0d2f06af81af80d20069603550356c1ad60d1b09e9039b913be322c0806946c5661089a746c3a1b100df00e2728db01ce109e251a5054d214c80e728468206d08bb03170d15161628a063f2b2184192b213d009e251a510c6a87210a640658039ca327d0c7327f2149c49fb285aa39ad73a48977136f074203b603dee8c8c2a6c0e7c076803e7519485abd19282da14389a1e4bf429d1c85b41def491fa31d0fff076d143b83ec4e8f1cf1414ca72153a3a7bcc3a3e88b43ffc19b60a2b02771247c5ae239e246bb235dd0d788d7a4673019d019d60676068f01a441abe06be06c301b081a9e0d1b28b5a60b9311499e8649b924ed0b248c9aa26b513f0806945910aec0fff02c10164831143be9a282844a169083bbda2b2b30864940c4cc0eecc4216549064c4ffe919010da086d1436201b181b6e0e070707836fc15d620830657a19600a5051475899c4218483a74cc411004965ba4a21e8c05c3bb9851abeba1c9c8728439521b101b1e0d960368036380dbc33089a1306204309202ca71101f481eee0f9f073f03aa912cc460e42cb016a8a24ece221eed04ee271103ddc0fa20e7e288c211d01d54896602d0032180b6c8516070dacd09bf945dd419b7377e08028fff04138105008680730073b81d111d1c074a287f216a89c440e7f42da01cc919b605161cf1274bc923e0d7b467781a02719413b8a1ea0e7f68712336c14560e5e4433133903995197872f43a5d12cd2eee1b1c8d8f03944e7885b3cf79877da16d27bcd43890f0288660eb50fff07dd01f780fb050d80fa106d206dd1b33832623ffca1b08656074b01dd00fbc875a42cc8259a48243ffc9f1250cc451b81ce81cee0eca03c403dbc0f7cce2644b3075287ff94305176e05dc03a401d281dce0f8707ddb389912cc1d661ffe50b642ed02ed80e8a0e8e03b801f040fb8ce2644b30eaf866dd0af82002241910d4043603a02619c735d3fb809dc04014483a3ffca09a8826021a021bc08700439021d012500e600734073d81d11103c0411048d8247ca10a8a1f02a4938ac0e64851905178397908a086d04368a1b490d8806c606c7836ac1c1e06d4036c9280c118f33a29d2207324259141f91cbc84505b31bcc8872f211416cc606d04368a1b491b4c86c403630363c0d920dab036a01b901bac06f206fd0387c1c7406d90381037d81c5604824240a2e990ba4d0594463b39485a600a9a53de9416809fc850a62713398174f0ba742ba22b9d169e055e4463b39485a6008e745f382a690a1413fa1ffe4ffb282383b6c0edc07909f7d04014483b401d114e08ae045781160124c0ebb076782468a0744e8f1daf057619fb940c50a94100d472721b101b5e4e919c8f074c451581818672a8b1f280a931540c988eb76499263610db086d942dc81b181b1e0b5703790387c0da432f35cf12b4c09c420cbe03b0227f869ac1d8a94b00eb7447f214640db2876246c781b4865e68b5727108196073c4b4d00ec14e2727ff13ffca004c6211d374e2667f811894753c259a7c441d900f1207b99ef3040047ff81028102c0e5f073b03a1d9c4e4ff144b34f82a7f7b18467c4518967c441001120c8fff027602a58152e4fd94205020580868086b021b0397c1d0e988f67c42277c1cdc8a2b030302d5e518c241d1ffe4fc64453812481d760ecf03b7232181456060603a62277c09e00760475f33f1d185539ea974a3b5e0800cf9327e0a12d012d538a21ffe4fbc03a203df81f1f3dfa0802890767cea21bc08700494073d8246c9f3c0741472f213c0113e87364368a3699185406c603648387c1c560a2b030302e990b808b57032c107bd0ab0097765253cc91cbd4f7967cd131387c5d3e2109e0079946150181814562d710c41040047ff8205c0818073003b21389876dc3ffc0f7c85990ea50b2a9eff0e9b075381cb81d2e07590757cf79874b81d640e5d3de61ffeb31614560cdb07ff83ab90c0d38e208028907432633cfd16dc0b6f02dc0247809220f9f67a102ca89cec8e27438a238a91c5686c403630363c0d920d8706d58383c1b3c06d906d30336c9e86857603ab2259814560606271583bed9e94854805178229908a4a1bb0443220f8111e083b25becce88200a12090902c915020b211888d1c1eb298881f529e8085990ead4bfa9ced0907432633a4d147c0a3f029001484091c04900653032a81eeece99458f13cbc98823dea0aec0ea644b313ca00ef48a2a066dcc55843313c81143e0a2f028c81ec50f528cdb98b14ef5454b813c00f308cdb0303028ac9e240482436c21b650d8c0d8f070fce95822c93c2508c407a943170d0290d2c867406b7bb148200b3bed0e008701438121b100d8c0d8f06c3836780da4041644430223c44fd3a591b1e0d8e036c837ec5aaa12060802bb53433893ac09d9e8d8f036901c401c5408a642292223c9db0041646c3a1b101b4e0daf037881bf00e000e3e024122e9d0b8008c765fe32b45162cd8ce0802883b041f012090db486c90703015c9162d3a6a08028d8e06d701b641b9c0dea038101c601c8c44aa424121205362c86d04368a1b100d8c0e070707838ec1c3e0aeb27590cd94082c842002e00647496fb2ac6174e861e6b8d0ba763202cfa90da086d14369236990c3806c403630363c0d920d8707170387c0e040e2b2255217990bdc057242c5017025fe4336c0c0c0a2b672b07100715017005d34336c9d208a2a9c574ddd9c4d0c869861040145d3a3ffc0aa2055203dd03e380f90841007c52336c9cf60ef742590c6580ea8ce24443302a5cb9fc28aa62ad0a4c3104292e6bdc40341654ccb6120e864c45b702dbe5fe45f8c62662d21026a2269d1e968f6b43d7212e4098a4e62029903ce913bc0a4e085509bfa492840087ff839a80ebc0f16078f81e450f280f2e2712a181814560cdb271103c6d0b6938a6120e864c4368a36990d8c06c9070f838ac174c8cbe049b85c08200a241d115c08af02400eb78483a193115348a4f0527014a0092c84d60657a11310c3c4fbe6bc43ffc598a0fff07572219a6bc4480271541001102c4e221cfd04004206138883b4c181a67242d6d95fd3390775c181a5e7415da6274181a4894181a53f43e29632d111a15af387e0894059608a5040047ff8321819b6060526f82259c0968096a04b5812d81ccc073403ae03aec0f100789078b83c780f208792079303ca81e56080f27022259874dd37c81dd4851605af813b81d369d1326c12cb71201a8e4e436201b4065c28b1e02c881e3964b1250a09dc1aa693d54ded43acab96e0dc537a91d5eae5a83714de526f3b19783ab43ffc9bbf197e08e84919074b81cb80ea404ee9af34dc366eda259809643a6a9bb285ae922104ee26ea1374916b43d680e990e5e45ad3d68a484937289b9a87525660bd68a6e4b25010b55371616af25ce9b8a85aa92790b86046b0b4aa487a16ba488c39f80ef887d203b503c6c1f140fa707bb839fc1eec04b20755213b89b3e8a9704ef813c01e8c879a451582d5c1ffe460e64f70e7896702bb3546bb21af10aec0ce6067581af81b0c0d4f249b8592a6c613661201a872846c783638639318469b220a2b26c9a16a80b2d362a8c1cc9ee926b0a1f028c83d5916ae14496a070b1e05abcd8899352c92627951839145649354806a1ca16492c36e93b81e0a93b81e661b7406e806ed81be82dc4d3ea0a808a5f2ea3462d927d0ad726b7135c5989c491242591339077d43ffc1f548c8699bd057602d01340c94220fff2697215200a92054202a283ab999c80fff03bf228bc0a3207b447ad334cd0da086d1436921b100d8c0d8f03730373c0dd80e070707838b81bac07020575912a99a9007a45a0a4d4285d3a11289230463a42f3217ba31f4100108028fff04e301318135c461b0269212e4097404bc079ba206d137c842263b70fff232001e91098c461b134f0fff266c83ab91ffe4ce403bf319909a2486d0436921b101b1e0db7036c82d5c73c4a3e02637864601aec8d7743da23d6919cc067420100357c1aced22e08028452445333425111e0db7420b21b101076d3e6080289074229222990892088f2e350d874362a36390d8806c606c781b401b5e06d6267ba153067e3336692244ce742a40241d1ffe4ce403bf228bc1d5c8452445325b050892088f024d0239c47f43ffc99c84ce31d5d4c6999a90fff03bf212050904c6648df305762630018188cb24cc944ab83ffc99a8077e42588eae85ad913a0241a19180647a323965da863606378345d19cc7c8e1ffe4c8f266001df916b6120d0b3b023bd119edf72992004814241211641ffe0eae663791be41eb4cc544d8b2363c0da0b395438101b101b6e0b57031708f80323039e2600701ed11aec8d77435e218e419cc067406758357c0d68069603550356c1a740d4f2289016499510b4b105538134913ee8b3f4fb50291c5bd43ffe64543ffc98d2077e663ab32111b5e86d943620363c1b0e4c541d5d0fff0240a12091d5cc6f9262a26c591b1e06d04362036dc16ae23e0200710ff43da43ffc1eb48eae6637a36bd2044cdde090284824231011848df221b88cad120045ad81a0519cc0d760647a32390c6c0c6f3c7904ee07ff931540efc8a2f028c81ed11eb4860621fea2d5e0104181a52c41b481b7404014483a114966dab38698964c3e43dccc4483c483c78986086712617b245d0a93188a120ecc3e44958321819b6060697874c232618a152467e28d8f06c701c080e300e4a17778ccd117fe0cdb98414c2f066dcc218483a193189fc8b6e05d32389d1c5486c406c78361c1c5c07026c550cd7033881818120e864c65fb22db816de05b803a101db01db40f1e078f83dec0f8c0f8e03ec83ed80ca4065425fe2389d0e28cbfa036201b181b0e0e0f071d838381c7404ee0515929601df684b203ab2f1c9e0142e7d0a982e7a1c4e86c406c38cc203ab52f5515360bba039e01d981d9e078c07b781ee40f9207cc25f4b2868753d2f586682336046c7836a80db207020277028ac97ba8ea75a67ca33877b22d781d4eca334c07a74bc2400588212cc3a9e0800cbc3425a025a80f1007920795013b8145604d2468ba346d19cc0676035f035e816ae74a616bce476120ccbb2451b814701474073a076383b2a5dd42d7a30752ee0974e1de60a2c491244ab813b80a808b5e67694ba6473d03b380ed007ba07cb03e6c974e0ef7428b013ba52c412ca489428ac9722874803b903b9c1f0e2cc446bb235e91af68ce6033b033bc0ce40681068d81a00922484b203c0213b99cbc241d0c98ca82451f028fc0a400521073b01d901d960f1603e08123809200ca6065512dfd12cc3a9a09dc4b791d4d05c402b302e7d669815ca96e888661a0022d6c0b05287a08028ba76591a2a5c0a9004f004ef81e8194b0077a659c12d3096a486c406c38379c1c5c0416599a32d640bcc855a02b9210b010b4050c05abcb5485d3a17e80bf00b57050d0d0945b6c1ec61b4e0daf06e381bc41c7c4ad509050ba7455b010f80ae88572654422f68968086c40378838f895a32cae1c5c4b3d2580889f88c9a3839162c06c6038a05d2838021c051c0c86c4036301b241b0e06d4036d012090902cb2a423111a383d4c1005118e8416427a0236c0f628b575b6d4ae442a5129600ef48a2f028c81ec50f52ca8e0200a2e9d95f2057442b932a2117b44b05436201b401b4e0daf07138b38508a485d2421f02158118e08fe45a7ab3f86c392439087c2ce14368a36990d8c06c90707038ac15fe85860ba5040145d3a2ad80ab433bc43620361c0dd80e2e020b217996668842202fa017e817de2aff05ab813a4804034180f414ae2252c077aa566a1b100da00da706d78371c0de20700071f08e2459c28482421f0231d95a2855a06333b4285d3a15d19510c5ea42f3040146c3836ac0dcc06ec06f3838b80e424aaf020b22ad8087c2ce14368a1b490d8c0d8f070701b640e0404814c8e815c9324a0aff42b302c3867d40c7f1b4f88e785d3a1088952a3334654c815c90ab405e642fa017e80bf00bef02748286816ae07a043d8b008029ba84c616db212f0f574100510ac042c089984528381238191b1e06c9036901b687a8012060e00870243620363c1b0e06d277990ba7430f064740ae885e64fec86098277129f11cce075e2489225983a741005120e864c651592945114e08ae04578397c0ee0074c44b3129601d6e88fe46d7a1b650d880d8f072701b48216685b905bd832bd16ae0cc71cf1235d919cc06be064fb29641d7c84f047130a4b2e870b5e0906864600800c3971b0e9286440dd28d89224895702a602a1c0a92096602590cfc51b1e0dea038c129011dbc16b2477f22d7a081c3a5c1d34c81d05af03a7d241a19181976b00808b0e1d460e8a490745abca2d9e1304036205cbfb8406a8ce606bb39e287ff8160a241528a11cbe4a1a0e5d4a2543b812868757c1608943888a703a6221981d6e8b5e0c8c0d822131528681d2f284612cccfe6896e895a0256048016b2006814945833988edc10019224895704b3012c81d348b5e1b0e84834323008ef423c2206d116ed6420b88d8ba1aec8d7a4673019d80d140d1b61a5046861a3052205270bdc0735c11a0fcac315c191e8d77433a033dc0d541f8d459d22ddc45fc2c799dc41ea91176b542664a1eca1457279e0a880cde93551d1a45178146465c48f0e4f5687858775214583c58900d59164942820023ffc15ae496e464d1268912ce04b404b5025ac096c0f17078f01e411e4c0e9b64d622c780b22078e48102345d1a368ce6033b0c3601af40f074225126e97a7cbcea5b31a21fce7f43ba90a2c1e2c4f18877b0191c854a1e752d98d1e1c8c6a043f810f87a8edb2a14561c4065c5064c46c3a36390d880d8f037c01ca0201a6d4e08008fff24bb22a6c0a9c0a9e039e01d980f1807c607c7a1f2808028ea7572ca2c780b220f8b64b303bd90a2c495c456da59d81a8e96dd03d0a19d887208d7a02a201528201ab663464721ca110fe043e0635031b81b1e07b246c70f51c20b43ffc8c9ec96f6483aeb99163c3d4f0e5d49409279040064ac21538153c4960430a0327d2f202b6e92c6bd3e5a8231c982c883e2d79d4f4fa6616859102c805a203104f09876e646111bf91d1b82003253c193e86be46730345c1aec493d425a1020830a0292c0800c93f425a025ac09b88d1f4348233980ce806be06b79751877521458e9b506e074bc462a49ed001874d428adcf1428add65c3ffc193e861419e3059297f7124d064fcf4f9d9d418d814bf245a0802890744570120875bc357d1acc8ce606778345c19dcc6fe0800902044d3a25dc12ecbbf212cc1e3e66110a9a4d3c04e88339233b919cc0cef06bb0359976fc1816482d00285d3ccfc59b041708333410050854042c162f0b578c1d3d680eb13d681d4d0b5a8c1d0401420b2ef31159e173e0da50b5a1eb4075a83a281d21934c2d7e0ae42e9d0c988c4706270313c0c500629065581d241dcc0f2b07c303e681f7c0bbe02f081944194e48ef07d3a181632f4241d15ae475703c0b209108c806062468a1c010e0486c406c7836ac1b6e0e170369038a891b447dd424b22a5cc90c1005120e848c2432a10a87a80889f454b812705d34241d911c48bc42461231c9180102d46c7836b81c3521960802840e2460040b51b1e0d8e06fdc77882760277c1e9c8516903b0907430f120e9915684a604a7817491c548e2b46c781b241c6e0e4a06d3011490a90064a0c1304014483a12591b6e86dc46dd21b100d8c0d8f036701b401c3c0e27036b036380ba48ba66449210380858042a1ea0215c9113e84f0903d04014238a1059169f1d66120e8cd702a201528152e0671028b121ad0d8806d0037e0389c08a488a65ea00129890f00496436e21b180dac070c90cb04014483a127010f4087f05cfa10590d8a855e0363015c90dac0b4f08e30d8706d58379c1c2e486024320cd84238c100510ae0a1a19b08472820022419120e849e024601298129e04524368a1b491b4c86c606c781b241c3e0e37071582e7d907e8422046f83db916b619e0627e035d919cc067203408206d24000917422d04768200a1878082c860923ac05748200a241d0ae88ae74216120b10d880e2702e92253c169e04964238a4e0036e41005120e8d8706db81059092cc769041f1144a40da13b013be0f4e45150181a40ec2bec4434336c16b659da120ec7f746c3a1b151b1c86c403630363c0da006f1037e01c000de8102d44532335c0a880a8f02a50286c1edca24e0b60a21e810fc087f024d01e791f5e89fe04ed815781ebe8b5e02ba22ffda7c410058f268cd702a202a3c0a940671028b11f2c8fba47ea020b287bcb8c44b2c43de0401422922299107c0572495ea7ff4162c06c405cfa38782e04241d0e008701438121b100d8c0d8f06db8387c0da40e2a024b21149114cb71f4254810f80b802e7e8f90870246c7bd528200b1f00082c9aac43692363c1c6e061e6c85082e043d022990da086d146d321b100d8c06c906f3837580de40e3a07158286c1edcc7ac05af0181889f91e9e0b7c0ab60ba2a2e7d0b0c15ca0800861e07d7a18648f3409fe07afb0fac117634f8440da29f8119e11da0802883f0463013881ebe879e44edb4f88483a40b51b1e0de606fd81c081c6e47651ea48336c0a2c060605ad91dad43aa4778443d022991b4c86c9071582e99127409fe07afa18b86a04323e0802841663b881149114c8856043fa43d86d321b241c560ba642df015789fac18788ed0a1e1120f04524453218263664287c0c0c05ac02770d9005f408a2e07afb003887d6120d0e97b40282b922ad82e0410050c3c473942a401528145e0a360816a363c1b1c0dae036c81c081c6e060902ba22b9d8e8608fe421023328200a241d08580416441f022991b4c86c907159077c2e943ffc8d908cd7054b91b498db80482422c91be4362cc6f0436821b450da48da6436201b181b1e06c906db837e81c3e070211f0038ac666a0f6e47afa28980c5c0b57031c819151aec8d77435e233980ce80ceb034081a581a7c06aa06a791c2508c02d5542bb206884832241d092cc656424f0253c105c091745cfa291c0b7205c044fba2cfd0aec0bd70ab3090746c3a36390d880d8f0368036e808a4c5d9114d1b16436821b490d880d8f06db88f80666a0f6e47afa28980c5c0b57031c819151aec8ce606af8858009dcce56120e8daf436ca1b101b1e06d20229222997a8004a62e3d048146d7a1b650d880d8f06c3bd528200a15d115ce883e66d5466c03250336c8d8606068d7f06d946c7840b513bf1a2a120e861e0240a12098d24469c235291aa50d880e070707838ec15d646ad461da277c43aa2ffa450904014483a904866ca8e960da006fc0380119756aac36dd0d8806fc0380038781c4e2d5545d3211802e0418788d2a8db7436201c001c6c060967d3468d4276028ae3484361d20fecd92666a0f5f45abb4258483aedcc43aa876a120e861e06d7a1b650db486c406c781b241b6e0e07071d81b481c540e06038e030ec0ba48ba64304815d115cec67142df02bec226e125a15d62412056785c78162c227e120e8e4a4393288f51b1e0d960715036d90fb43ffc1d0e0edb05158336e32cc3ab916ad06e2080289074230020ec8a2c3ffc8c9c46520f4904014483a361c1b6ec26e16ae39e24c8c3a3ca0dc0eae87ff827781e6e840045ab8e78932300d7a433b0346c09a8897604bb8e87040dc112827de114a0ae4991d056781629100c1005174eb1d9458ba2fdc159e4400026881799082c99251b6a2130994dc2d7c74d4345d1a348ce606758357c0d7016b21777238a46c78363a3084363d9a6cc36c4714900d06c78ccb40e0510721a2e8d1a4673033ac1a3c069106af81af80d70428d0c410a9764a7070210b4c41ca2952335c0a880a8f02a502a5c201a867107272393d0e50872a436201b181b1e0d960368036bc1b7c0700071b01b880de80d8e038c01b788af08b1e22f7a1d518371141e8bd68eba074bb154586dc13ba2f4d14dc5d3c241d8bb0878a03cb01d3983700f1b5b1281e118a6608a64229228ac8a6297214240a12690ec516a58ba445cf43acb06e066103e9a1d5ec1b8198407d1a2e1306e0661031c907bb01df1145636274c8c04834872e440322c70f678200a1d488b540e9a57e803aa95cd28591051586460801e075062d7810590838083602310403125565b460802890744270213c89fe23fe0a2d16568af230db03a903abc8b300e9a51f00ccd40ea2875042881008033c0c3eb06bb233981abecf960a2c30db03a906460241a167621cb83a7d8806075162c3a48010d02985946730345c1aed1432174ec4e80477acbb5191c8c8f42320345d18d40ce6050f21af8099c2e027ce730db0eb345614312031280c9c077203cb03e6c190e8d76467301a040eb2c1b8051583e996610453002cc885740f0087a649000276a27441001120cc54e422a022a811560456024503ae81d9c0ede040382038090a090f186823a5d837033080ed345384306032781e4e0f96061fa35b90d708ce60675819c80d020cfe068d03abd837007d15984114c01dfc8516027734028277453685ed8c66a297867a01456cda610cc0a2b0b3b0eeb82ccb41783c501ee00ea4c1b81b130f76a254113dd0eb24523027701d481d5ece52163c44ad46c78363809dc0752074b81d500e9c0eaf228b03aa91456ebb25fa03255066d828ada6742f380ab40bbb42b921324157c2fba134e8c8f464722f5817d62eee08028ba7430f015440aa40bbf02f10d8a07c541184b894cd2d5f78bb9e0d008cef06bd8323989ba323e0ea40e9789e70516090684768515c4e9837d038a8216685d24483a193165e4910b43351c4883acc4e086bb235e91af68ce6033b033bc0ce40d1b66f90eaf074d213ba26e418e0fa9d136919b6d87608008cdb0b3b064601036920d2264248010d028d064683a339819d60cef06b7035d80d6206c03d2d0906423c223bd119408ce1976ad6411a2e8d1a468da126019cc0ceb033b034dc1a740d7a3a4d0906423c223bd116e08ca048ba1a0519cc13da08fe8bbb8483a36e81c54c69e0ae8c40015cf040145d3b06e088dc882b04b7812e01d74078a079381e58103e05e005e303c6d0b320a2b0277111fc1dd6886606430336c891ec4800d71061e02c10cbb91b1e0dfb0381038dc0c12057447ff818890abc857602c92353d232ee78a6c80447a44ef81e116c5ed9e23230167621cb81e1188060f0f4299111c40894d9963f0e8a2e2204078684833119109140ece076f01dc80ed285990515813b9db641005174ec1e82217215440aa40aa603dc03e5808200bbf02f10c6581f14c446077ba28a80c3c04ee1b201112065dc8d8f0381038dc0ae286095b30444784ef8db983d14241d10cc05724b9fa1c010e02870247032152009e006c403630363c0d920db70727036780da40e2a0859a1b680ba48482449b9763a1f6a287c0a9043f942ccc428845da60fa15f08e2942d20d8f06c701c0888171072883c077845170eef8517814647a7c1005120e864c599028a11171e0b8e0657a2df8092c8db7436201b380da008a64229286ed9e4c10057720c1f46b8b04006007012f012f42efc134f4020626719e0431caec28200a2e9d159cbd9a134e84d442640132557fc3dd80fa20cdb027701001323042d703be228bc0a320f675fe48f568515813ba1f4c33a92108f28a85bac38461c283dd80fa2438f07a32277c87beb64083d541ea420024fbc659232ee42250363c1b9c0dea21d590e5c87868d17468da33980cec0681067f8480011de84784232105a01ece88cb04670bb1908b4206e080289a75899813141ece853220b42d94d109e06c4020b236dc0dc206ec07270396c6da8887b04ebaf63108a28c3a18be886b5ec9c24190ce48cea4c0f2339819d60464067d8345c0d380d0620b40269d24000f674282011e111960540424c2ec686afa1ac519cc0ceb067d8345c1a0cd00a76c0f28e871a36e683d5175b435f235fd19cc0ceb068b833a80d625f8e0b32bcd28674866c066d014f086fcc2f01eed433b064fa1af90d808ce60677833ec1a0e437021792277c65d413ef1eaeb40184e310bc0120e864c5b2001df127de32ee51980c3b07aba8d8f02a3013c00db20dff07250eef80f3484824240a3e7908b242f30232012591b6e86dc46dda1b790d8806c60364836581c3c0e27038401c780e0a072a05d32174915d6173142e0217046c020cbe1733acd9456f80887056b058ca17807d1a1772151813be04f02198a32780fa296b26081c1eea17d22c7885f642f2598701e6965dc8d8f036c837fc1c9443241b73077c8483a1931777c04824240a8cc061d80f9e6179830a8092c8db7436e236ed0dbc86c4036301b241b2c0e1e071381c200e3c0705039502e990ba48aeb0b98a1701171c3601032c032f86254b365085826000179c058c4443976c99870f76848330bd10a38051e079face68797d0bc61794d158483d0bc07a350bbd0b32cc3a66f61e6a65d40f7603e890ba482ba1df2120e93ef114222e3c171c173c1b5cac650092cb6e612808c34c7a350b001eec07d1066d8165885ac84746e35077c616183e796682336058e48363c6158854604ef813c022dc8f4643cd210f820640f6760100d0656db4cb2463923af264d50599215eacb2598450a391efe0cdb215903cfd13be416002250db58661a2fa08481058219648cbb91b1e0dfb038110a58853242a24339233b919cc0cef068b835982d5e80e22d5e04004200af0e18528098e0c408206d105cd8de1ffe057602c933aa86a730a446a7d02b1e1c435b90d708ce60675819c9a024336e143430a8184e061204d50327d1776898f20e542824b593040c84cc3bfa1ffe1918212601608659232ee5b040363c1b5406d903811098884cc4240477d2ed250a8c339142c9235391a9e8ce6067581af0191e8c8e462d0315e12a4c951150c09df2129423687ff9040c09a889a7612d01648188c85e9646f0d4e46a7a339819d60681067f3402835f0b951a304cd0466c08d8f06d501b640e04d05a0aec4217611d1091564a88a8604efc236a1202100118b4361d1d0e881b8777260b80894213f5990285ac2294160818ae0c5a101639e28200a1931659232ee51980c3b01b1e06d906e7037ec0e040e460240a120968742d555a2ca103808c00420041d88f81323a331f46dba13400d881dd8470f031fd0ca01702191e8d7646bd235ed28928ce6033b033bc0d020d5f035f036181a3606801a011080d13be17e307772cb25a66c1931661a2ec110b488a11664085c105c70f0590cb00662064fa2a690c6c052c0ccd05be057d810f822e6336b0ae512722bf5059919788bcd20f4c754064fccb283be4cc383be418901894064e07cd83e990b3241ca450f813ba0eec253c169e239e08008cdb0643a35d91af48d7b4673019d819de067203408346c0d00340203c021464145e0f5e609087b6827710690648c0cdb0643a28ac1aec8d7a46bda33980cec0cef033901a041a3606801a010cba43c043ffc15ae415c4623818901894064e03a401d280ee40ee703cb03e1c1f360fb607df83eed12cc41974276013c030268f3b42002336c14560c8746bb235e919cc067603390346cbdfc28ac09dc4173466b81528201a8e4e439421b101b1e0c8f46d7836381aec8d7a46bda33980cec0cef033901a041a360d470340105e482f834020f0131c919fb22c79695c17386fe8078058e48f07882d23eba19b60c8f46bd219d81a8e37f403c0305a41f5c85987a7d059157f3044a0299060046ca6a3384362031ec63064af60b30334167c91851133505967abb0fff205fa305c0c180c1a064f01d141d1c0ede03b803c9c0f820f9603ec83ef817540baf03ee2259809dc40f00c0883d2914564117066d8e4402d648efe46b721ae119cc0ceb0339034681a8c41262093a40351c9c8728439521b101b1e0d9606d7836380dbc31c910aea7fb80b9c33351eb7412081930400428c828bc1eb68f6a5fe384d498e4a269d82328b1e02c883ead7580cb260800b1ad2d2304004338903f81dfcc1080310a35b90d708ce60675819c80d020cfe06a3048018e2c2c780b22391407d5aedb5da4c35b90d708ce60675819c9b22c1001146c0b6a2079018851adc86b84673033ac0ce40d1a06a331af858f0cb29eaec271819b616b246b7235bd0d708ce6033a033ac0d200d1a06a301af0818a079c42781032d14560c8f43150467109a8a3ca425c812f0163c059107ada3ead0a320a4e1e9f2f3a9088031c94851211f19a0c3bf90a2c59da45708b1e02c88f4f87d5d030823388a6f301b09761aaea14e826a43ffc7ad00fba03ef03a1c0e880edb03b701e440f7c0f7e03e401f6009dc40a644ef813c00f48c0a71e6f098f04c702eed725e13e61abf0a2b778f040147ff8fabc7f8c0cdb1fe9901f112ae0a870547012c47ae0877e46dba1b711b748dbb428b01b100d8c0d8f0364864600da00dda06c701ba46a2635ee0b3b03d691f5487a442ca0112808a0843e02200105909ac04e844cdc029832623ffc80888541202f01df90a2c35ee0b3b03ea90f4885941e130d52d0da086c406e7901901eb485280527032bd09ac0c3a67d535021a89a323d2400925e08fe924087ff901581eb485140c8c1003d0b22144959990fff029402938149e0f37602601ed1144c40200c8c31bf87ff8d7b81f5489074326228ac64e08b1e7e6d0fff2002a15108010bfb94515815d8323005941b940d52d0da086d243620363c1b0e06cc06db8379c0db2400f07ad2ccd58052c017426287a804d3c3ffc0f68c02008102c4c409723a2b189c218a8647c345d1a368ce6033b035e8191e8c8e431c031b8f91d005036d088de16d7088f046d8287910b685a616d73ce3468da7c2d0cec062c3233061c02fd09d787ff81df90a2cd486800685166a750fff03bf23ffc6bdc0faa47ff828ac64e09918058f0d52d0da086d1436201b181b6e0dcf06df837587fbe07a444d70ef1874823a2b0647a32397ce6102044d3a41a40972098f1c9783cdd088026fa120e8fff0e9988721092c887f05bf8eb2412768c8f42308ed7c7ad410011ffe0a1f0c8c0d4840efc8519051783d690f689ead08102cbac4d3c3ffc7e943fc0450f828d87afa1dfa1ffe3f4c03bf212c47f70b3455fa583ffdfa243ffc6bdc0faa5fc601e917f620594431b04014483a2e9d0a680a6a02ca0d52d0894206750c1087210da086d146c781b100d8c0d8e06cd01b640e300db70707836fc1c1c0e571fa7a125916cc087f1f0c82dfc0b9405e6449da11e808c011c9082d09c602ca0d52d77f806d04368af64d0d8806c60296036dc1b9e0dbf06eb026b87ef43bc60badbf738483a19311ffe0a27028883d697ba01ed2120c864c47ff8ef1c778c0f37422001385137c8618025c832bd438a9859026a2331c14ce092e082a2345d0d188d1a464fa1ed17c588ce6033a033ac098c0469049f834bc0d2c0d3a028428e08c0c4241d0902ad2f6c530a2a6dcb0594784d0fff02a282a38151e05411fa18d7b87d54241d0c988fff1f96228a8144e051103bf23d690f6885280527816506a96bbfc0368232bd0d880db70370812590892046c7b953eb142ca0f098174e864c47ff8d52d0da086d14369236990d8806c606c781b241b0e0db7037081b981b9e06ec071701c841cb606d406eb038380db20df61f758fbf40f48844a1ec60db5109ac04c504eb2269d1874061c068ba32bd0bcc8ce6032c02f39ecd4241d174e864c47ff82718778e09ae079ba11000a52052a024b232bd089205c90ccaa3359233c5fd60800890747ff831a87da82d2f16a888f8009048481424b23d690f6888c74232023686828082e1f620206d0f48898e052d295785d3a19311ffe0b661f6201e91135c3bc7079ba11000a52052a0657a43c018f421b37591040145d3a193108943d8c1b6a2135817f609d642f3230e8195e8642433101984133604164feb815702c0c3ffc7b281dfa1ffe35ee07d52f7240f48bd4d02ca028ac7cd60fff1de305d6c6dcc077e42588c7251b0e86c546c721b100d8c0d8f037881be00de83e881f4721464145e0f5a43da27ab4098c269e1ffe0a9a5f450ef1c79bc11000a52429a1ffe0a8f02a50646074823a2b0647a32390c543b5f063503d697ce604d444d3a12e4098a04c604ffa1ed108f2287a1a2e8d1a4673033ac1abe06b80c4f87f945ddc3ffc0a58054102a102a1c0a883bc60c0405d6c7c303e5f1b73077e8483a3ffc63928d874362a36390d9086ca436201b181b1e06c906cb01b401b7c06f10383038f81c8e0e56037a037b80e5010a6437801c6408a2848c04438f8e432303a411d158323d76be0f5a423089f5449dc2e9d0c98be2402f32f8b0195e853645bf824ed08f80461023c82799621c3ffc14ce07b442630269d1a2e8ce6034884e6832623ffc7c320caf453381ed1098c09a7468baef1c19cc623216fedb42080084014483a3ffc106c0440043f83cdd7be8b1c946c72363c1b740496424f02998485087b4432c01318193e89a7468ba346919cc0ceb033c81ad02ece86b80222a18810804042406130caf4c06c3ffc0efcb6ca42110f785131e31bb04d3a18811a2e8d1a430a0339819d61d434340834781a74120e25fb392f026a261641a2e8d1a43472480019cc0ceb0677811e111de867206af81ae00d48126717770a66053381259195e887f0230a72882e48956851583ffc089405941ee0a12c40efcb6406a75090745d3a19311ffe3d9403bf2c7251b0e86c546c721b290d8806c606c7836580da00dda06dd01ba00e5007190228a110010fe04d6024b2c4f90a68061c061d013a10bcc8caf426282f380cb009a7468ba33981abe06b4035f02eed193e8561450536406a4306d046d321b100d920e4e06fb0cd1454d4241d0c98b345054d214a40a5404964657a172418740956466b2275d366c0a1744090fff028c014680f688f5a58a30d050240033561899a346d0cec0cff64f7090744af812b824b4241d1b1c98c046c781230db5c25980b2c3d4f1d730db541dac07bc02770336c1456352175d7090745b50b4bc44a29721481a2bb011b1e094e06c70beb424b4241d0da40dba3f7905760515bd3c82c8089b477968abf0add223f50ed902d8200a213c7a86b1ca2e2b04014427810a050f4100508544492758033417695040044832f3a1081204340435021ac086c0916072f8399c1cec0e7a03a101d180e92326942c8013b87a4e0cdb742b04741e8eae4a9173605cc02a202a3c19bc06701dfb3cea8200a241d6682340e1e7fa335c0a880a8f054b833780ce0100d5e75239391c9e9676036201b1877ba8e6e436801b880b7c0b9702250125908a28956421f0213c20b4d79179dc8539029e05d6d187c06be46bf233980ce80d1f0349026e81396188f118baed807374f3ac76e6bb6070af09df70af0a971dfe100d9e700f291114e0eca066dbce1902f8e8adde6c13b9d65c1005120e84140437810e008740494049501cc01cee0e8f074b02078082236631e60a13b013be04f00737a1cd9778c175b7985089f4368236990d8806c90727038ace8dc6461dbd4193108a286d04368a36990d8806c60364837f81c1e0e4e06fd038381c5635f945d3a13b83a36a08305c7039bd162e8b1a5de302fdc2eb60ad642d90d4e8399413b9e4d4e365af2419c919dc8ce60677835d81acc0c8f50b092f58200a241d0c98bc6445b702dbc0b70076c078f83dec1f1c07da03290195078ca05d14713a1c511c5686c4036301b241b0e0e0f071d838381c740da61e390f00963920efb5e3a03d1d08940b174228a10a4b3bcef182eb6db9a174e861e04ef813c078d40afe42c0217c030d410050c3c043e02270d81020b4335dd65c1005120c89075e15a28dc0a3c0ec703c501ee00f800f8602448f0d9786207795e1ea335c0a880a970806a39391c9e872843952e6b10d8806c606c783658089406d00371036380dbc0451421f021fc082c9114092d39c81af22336c735889df76c109a74c0613bc9e182277c19b63c311cd60779823a39cd9db98eff0201a1d1b5ce439cd9dc62335c152e0cde03383c138483a39390e54967f4362036580da006de6b790e4e4395259fd0d880d960368036bc0dbcca6a0c988781077f8caf83262eb2d1d740764076703b7c1dcc0caf472721ca10d880d8f0368036386a96b1c91b720eb68713a38ad0d8806c906c383699de6439390e5486c406cb01b400dbced2e080289074326232bd1c9c8e4f439521b100d8c0d9606df01b880dbc3be31b652223c109e366344ab12168200a241d087c08371b31a24ec808c1005120e864c5a07032bd21068e4e45c781b10092c8dbe043f8d98d1276888f041bb6ca9daf8c8f9cea0401883d88b1164dc1a7f2eb73bb7435f235fd19cc0ceb068b81a840d6235f52339090759a08d03822dcb1c9043f8c3b024b45d6c773c119c5d3e033ac0d703baa46730345c134e84d448348263dc97c10010ce406b4040da263874b8856202ab02eed0c408bee430a1fcf8557025d809a88d17468d21a3919cc0ceb06778357c0d7006a41cef05e6456dc22992d02d71608920b8f162f040145d3a336c32303b541dab0edec76ec8552055303b381f2e07ce020903bdd2e6689df6c0b39c875993a411d15832397682323e76dc8eba1a908eeb8713a38ad0d8806c906d337239db63aca9db035e482002241908a808aa0455811581dbe0ee6040382038090a090f6115044a710d31a3062d818b0405c9f0b03102339809a88d6a425907641a90877a823a3aea993faed3d0df090226393327f437c21be9654437da26fe241e6392090759902d52d450885be036822e3c886c261c27f431bc0c6c0bbb4f91ae9f119cc097626793b301d9aa1d081f3eb5ee0fa93aef03be23ddc0fa405b2765b0e5f03b52d7b876bcebbc1cfc076907d383c6c1f140f9e466d864605ae239e246bb235e919cc067606af8346c75e43b1358e4a23ec134e97e207a32ca91bb3430a831047ff461b60401432621351134e97e207a32112808a486d04368a1b100d8c0db706ff0381c1c1e0e5705758820c195ebaf71d11017456ebe8b7e02073ae484bd0c4c41eac8f67428cb6d6827801e691854beba75cc35ee076b0336dd65c336c75983ae61af703b59d65cc9a50b221d0208028907432621878435096c1032801059111e0452436821b100d980db707038383c1c760496457582e3c11ae0b1a48e48ddc4ccac15d9d2d4646073c4ba4f745709074368287150d88054106db8dc7c332a125a0802890745d3a193174ea354b4ffe8c36c0da086d146d321b100d8c06c906c381b301b6e0dcf037b037f81c1e0e2e072d8365c1b7e0dd606f5838381cae0df61c2b0ea3c0ba2b9dd05c702e3c0bcc8caf424b2295810fe3a64423d023e808c01fe0054d2105936e014da120e8ba7432622e5816f605be1c40832bd092c89ae053584af523a01995447b811e80bcc843e1d120a9a82002357d1acc8ce606778345c19dc4666120eb1c9423e023d81b0e8d8e43620363c0da00dbe0713836e80e503a6242248226c092c85be1b3d893b8483a193108a2887f024b286d8b8ac41a50ac44f82080089064c8c0c9c10b203a151d1bae93d08a8045602ab2fc182002155818b40c8f46bb235e919cc067606af8346c1a8e35f504d3a600c56dcc6c519d606b808f00323d1aec8d7a4673019d81abe5f92080089065d16222a808ac39e246bb233981aae0d5f18178bbb9cf1210011aec8d7a5d0e033980cec35fc1037119e0b778a578483a1931171c0b8f1b190caf9cf1235d91af48ce6033b0357c1a36366617770400448323ffc0812080602030121809102d711cf1235d91aee86bc46bd233980ce80ceb033b019f01a4e0d5706af81a580d540d5b06b5834381a740d1b06a38256c09a889a757a902eed0ac20c6f026482b6d0c409f95046b0c0bd16968b36059b85a9168a80c9a06658ccec2a04323d191caedf462bae35861306208483a19310ba28b8e05c7832bd092c887f1b3db6d08229274d045341931193ea73f42e08331d0da4ca9919cc0cdb06af87f9176fc241908e8392a451b828e81476051e039d03b1c1d94078803c503dbc0f700f7b07bf81f000f840f860487012241eecb99e066d8d7b80f78b9ac44efb9aa879fa5abdccfc112871b204525b940861042ba06d04362036dc1c1e0e5b6b4513ca26e905b102c10e64513be1881479fa60206bdc396744c782638725e13e672eb04015af701ef172cab8d9079fa602072ce898f04c70e5d519cc0d17026a212e455fe392f03d423cbd08800a4e0916811450892088f1b65220e86b42d54a0800867206af8206d2fc488ba034621a3908f08674067781aa81ab606a46b2509a74a9c8d178200a7ff461b6354b436821b450da48da6436201b181b1e06c906c3836ac1b6e06e606e781bb01bbc0de7037b037f81c1e0e2e072d8365c1b7e0dd606f5837e81c1c0e570725037d870940f3f44d70e4ec082cb6b8428c061143d84108872588ce6068b81351134e84b904c78abfc0f50b92f1aac0f2f8200225d812ee40f20cf2044527a504005c8a212d012d4096b075d81e241e3c0792079303ca81e561d13722b09065971255a91a2e8d1b445b833980cec5ef219b6cb72720e85da03a283b79ab6c336c5e8416b246b721ae119cc0ceb0339033f8b4bc1001120cb80942048205810d4086b021b0397c1cce0e76073d01d080e8c074803a482018080c3269473f216440e80b8dc44ef8623d1cdcb8e3026a2269d12ee098f05dda1ac519d60d7f0bad9676868ba1a3119cc0674101aa1a401496bdc27044386f5c2ba241d089438861c6521b101b6e0dfe0707839381cb6388102e8ae23c171e12166b1304014483a1b400e0c0e560228a10f810fe04401b65210a4085038b44727a1ca50e5486c60364836581bb406e9036f35b98483a2e9d0c98b89a02e8a2e38171e0caf424b21b711b748dbb43630363c0d920dda038c01ba409ac04ea4274216200c38054102f324715ad8c1931172c0b7b057b832bd162e8a6a061d01c2913ae8d960ddd0db706e781bb01bfc0e0f0717039381cb6388170fd0e2b5adb21b24087c0da608a30907432622e59aba4241d0ba28b8f024b221fc08a286d1436921b181b1e0dbf06fd038381cae0e4a707d1ffd186d8dca06a9686d04368a1b490d8806c606c7836dc1b9e06ec06ff0383c1c5c0e5b06df837e81c1c0e5707250e15d7094d68a2cec39ba0802890742248223c6a920496420b216f86cf6093b42100486c2e8c241d0c98844a1c1f22e5816f605be0657a125914d611d008d312cb8200a241d174e864c42e8a2e38171e0caf424b2295810fe093b5b68017990c38382c02c0a108055dc2e9d0c98865e030c013586da489d642fd02fec0a8419260a72053c053f85d6d187c06be46bf233980ce80cfb06878345c1a3e0d160349026e8139604784477a1351134e88bb0234013010ba8266a6fe48bb70312031281896077207d3210016ab437f9040da233c0ac40b4a46abadb38356422e8155c0b3e58aba4e94354c336c6a40b312190c370103e201da41eee0f9f03e903e9c1e36076a07c50336c6e58372d07cf2de5d6c4e967602250ded86fb684221bcd04008200a241d0c98b7c742460df210d880d8707038383c1c9c171e020b22bac41060caf4228a20dc14ac4be26f8810060802b7c1436201b4008a288366d95090746db837f81c0e0e0f024b22bac171e0534058badc09bafc1005120e864c45cb0de850d880db706ff0381c1c1e0e4e18eca2bac4106061c058ba32bd08520ad645bf02d39ad3c1001080286d00228a20d86d9484221a9e8d8b46e56206e3ffa30db1ba5a2e586ea0375c1bc6a1b100da0376508a5090745d3a19310c3c0db706e7837f81c0e0e0f0717038ec15d637645bb28114963b28b174368a2fdc169c05a60363037586ee021a8424b24af50ca005341877090743262127016fc093a0657a331c0cd21a7e10f40cb8c31041129b13c241d6ebe8449024b2dcc0d5642e9d63b2b53b162f088f022921b410da486c406c78381c1c1e070e057582c5d0ad216da120e8d874b60a1b100938485e0ba285c46e6704014483a2e9d08940452436821b450d8806c606c3836dc1c0e0e0f07170395c082c849645758875c125c05e645e720909b13a112808a486d246c781c382db415d9b8ec277db13c19c919ce92936dd50e1b438721b101b1e06d2022922299087c087f0200a8668483cd89d2cec361d6e291d2f09000d005300c06804c392edf8200210050b04044a1ac4ad820087c37031af0810590844081b4673a4a4c303c86740c12b6e79adb1ffd85a712bd82002dbf5081830b2275b04005b72a1538153c040802ec02b6d19b616760350a351d0d488ce6033b033bc0d140d7a034706781869433980ce80d17068b30d29b24b678866db5218200224190818045404550c2c861628cfb43402482419cc0cef06af835ec8ddc14c9b64c16459604373c0dd8d3ea1b9e06ec598d11c5030b05818673019d019f6068267f1168d08030907432627ff461b6045250c6a1b410d880db707038383c15d620830657a29580cc44fa66a7a3d9e08028ba7432621038087c368a5b4f02a696cfab67b0238a1124171e05d145bd832bd18f611d002f3215702340119e0210a295d09f804d0143504014483a2e9d0c988a6605338125908e20caf42df05bcd118c042004f304b950cbc061602f3231f858801926120e88e61b3ea15046d02049650e2a2e3c16f61746120e848c02df05dcc29b42a69257a890742df024d8b79c467130100ceb068301ae0240008ef423c2c9d50ce48cee4673033bc1a2e0d6604d3a1351131e7f3a0994269e09d090a86ca70a970806aca40228c11286a7a0f66428c014c8120eb6534362036dc1c1e2083058bac60c828c241d0da006f807138114515348ba642e9212704a0241466b9c8a7704ad0c678bf941a0419fc0d1a68050acf03048ae7853f85d6d0d7c8d7f4673033ac19f60d17067532ed820b22e9d159e173f56640ae7832c01259125c824219b6d8b60acc2c5e6b4a0c8f5b088c8e9773b33484a70496830485718b3b0f46998430db8200a2e9d1c9eb22c4363025bc09700dda63ad08ba09e80d85c191e8c5a09d18bbb86afa1ac519cc0ceb067d834189d0c100118de06360f91a78f019cc1200067d8345c9f843ffc1a3496903881044a6bdb0b1a458ba15a861dc2e9d0c98861e05f78d79519c4357c1a360d476beb0caf45bd816016b9e2bfa08009375026a2269d1776841a02fb0adb82c8b2da9af22cd8166ba35b046c782c5d1b5c0b8f2f1d0cce1877090745d3274899af4241d0c988d8746c721b101b1e06d006dd01ba00e500451592c021fc09ac0496589f22e3c187486d20c2c2aee080089064c04023bd08f08466020c011699abc2fbc61dc241d174c93914713a38ad0d8806c906db8369808a488a642231216826b012590a6813a208028e275ad821b10109e41a20c2c15fa120e8e274715a1b100d920db706d30114510fe0496429a12bd820024f4108307c9a6ad616da120e8d8746c721b101b1e06d003830389c1b740496443f816f82e80845142c485d1845d05f7447741001120c884a04650269d122e978f1a2f090743262112808a286d04369236990d880d8f0364836dc1bfc0e0f07270396c0e1c0e2b0e8da16d90b8805d142df02dec092c8caf429a04740234c4af60c1804ee6abd09074326211280b8805d142df02dec092c8caf429a04e48187411d03f750cdb6a91040044dd220bc26e419c96aac33aa08800a4e137d0ce60675833ec1a0ccfe20802888704478272d082c8d2644171601845321149111e7f5e0800890643102bd081adc86b84673033ac0ce40681067f123397982c51890042fdc56b41001120cb5290647a35d91af693d04673033bc117408b7033901a040d00081b448ba4800bc041001120c8c5a092024a4c274691fd0918928b9a8ba35d91af693d04673033bc0ce4068103400c9d4944c323d191c8c6f092f12409a810cd58191e9e3503160327d405c8d7f43602339819d60cef067d833a81a0ec9ee654e363a4e4e323e1aec8d7b4e9da339819de04ac033901a01095c1358274436bc24147b903d4e890646bb235dd0d788d7b4673019d019d60cef03408349c1a5e06c2069d01a00240034dc064fa14b818dc054045238245d1196047658a38a0e8483218b00a480c27065d216f11ecc35dd0ce806c21a68218b00a48b4ce401680b20a90d05a683a346b1a3a0d2a966c08d8f036c8d3140ec2d0c20c5c2e3946bb235dd1af48ce6033a019d80ce40d5f034b01aa81ab60d6b068d8b48508008906422a022ada2a410010978097a040da2eed09980564272d347c43170b8e51aec8d7746bd233980ce8067603390349c1abe069603550356c1ace0d6b068d8d1ec69048e971a4581d453f2a0a2f1a2a2c95108b218d8424122e5c825c10010c723481425e025e810368bbb426602b289cb43b59690c7ab909920bbb430901561143c1d4147148d8f06d501b640e041fc619fb33da828c8c951201a8e4e439521b101b2c0daf036f33358483a2a5c0a9033e01a2f236bd0db2904b43620363c1b6ec69a0d7c118b4e7f04824240ad0d068743425689f090758760b51943ea0937663f09f6427d225e8148e26de177704014483a1d416258b0ec16db03d3d11b60416441d811800840049646dba1b100da0070007138227d0ae48b160ba5046202308b5450d8806fc03802d5599b02363c684a33b71a070ccd81e9e99e046bb235e919cc067603390357c1a36c4ce5c728d7646bd233980cec067206af8346d690c36391b1e07280806b32d825d01318f574cfd9986c2a5c0a8cce3a0ce48cee4673033bc1a2e0d66448706de4e91236580e544036148c04ba13ef0d6e435c2339819d60d5f068d17e3890032ed99fc077c877b83bac0ef40eff03c083bec1df4b34166111200301509660e99054a0806a5c850902a1b81c9d09074326236e81c54104e45b702dbc5cf41128cddc10050ae88ae7455b23329690875099d6a84983a94b366435b0400448321150115408ab022b33c18200a241d0c98b320514222e3c171c0caf45bf012591b6e86c4036701b4043dc0452445322c58110c883e0ae50c570525a036831702918097413e6100e080e02428243c16aec22a0da00e271670a2bec5d3451259b4c748999ac269d0990b3020d388d3a4673033ac0ce40cfe068d32ed8ea527ded43aa45ce120c851c028f0ce8967340f3f44ef885e109fc241d31020f2f42200c8c821d4848c10ea92d99928889898d642f784c3c480016bccbb633d0b78633d00cdb0515ade182780ce3867021dda080284814241245b910fe043e020b2231d08582d5142b921b1015f684825ae20b57062321850184c92ce0d00cbb62f8e175a0bad8c4398d641005120e8daf436ca1b101b1e0db703690229908a4887f021f101082292215820b4323d18ae0c5a496705be174d310f0803090742e92253cc7241711663c1ca0201acc9220a0174a1c1e8708436201b181c4e0e4f3a371859122f0d5f4358a359919cc0ceb0677833ec1a0c0cee64f707025f7d173d1c550b2e17de0cc9166820d8f0381333483262337c0cdc32be2ca240361b1c93fc46c7836e80e5030ae216709b60615a13010d6c8ceb0d130a2f47c10519625b040145d3a15d115ce855a055b0c2302f34241d1b1c93fc46c782e3c1b7432f351ea849682342d3b86dd038a80e5031da216705964525059605d3242cd46600e274715a363c0d8806c906d701b641b6e0da60240a8f80113e888f11cf186565e10599189faded8302ae59845b82dd859dcbcc8200c19310cf20d1e06ab81af813540c9f4663818d8195e8b4645a5214a8170c0468022281ec9406a07a14299218d8bb9064c98a4110b8c28308b97df2363c1b74ca02134eb2e809a904bc5e8b0599646b086664a904004477a11e11094041810370c2a0f3530da08010400425a025a83d5c84ee38810400425a1e2c82002cb4d0a9c0f6f056f213b9136c22fc59dc1001658084b404b5013b8134c868e467781a915fccc7251b0e8d8e43620363c1c4e0dba635321bb422921124c60413b995e423bd64ea11e218ecb5c2120cb2b542450cadd0a7cc9c26556324f0c450cdb19558caa815bc856e45558701c0800867206afb272855513e58a240d4684d72ca9026b45dfc806c1a180d387e6e0b2c044a651f06c406c781b241b0e06d906d308764241421ec27141005120e88a642292111808540496424d047e8309031689fa459443684241d1b0e86c546c721b100d8c0d8f036801c201b7407040228a2bac10fc2083626b0e2a635309074326228f8147e2a6a11de8478420022419116c045c24e9040044832233c930c2eed158c206e19b631ea63c50400456f215b9155e5d225a5eba7e0800890647ff81028102c04340435021b81cbe0e67073b039e80e840e8743a301d2409dcc94a0880044a08a321540e710a36600d2d2f5bdf30db201b0a2b648f0c2604bb9d3d86b721ae119cc0ceb06af8351913ec363c1b1cc72619b6c91616cec8d663d80e7e591d2c9010b54c89a63dc0c46435c233ac1a3406bc26770b570e200269d44c68beb3aa52f340c328befc816c10050a52052a0868243f81b1ec81a0802872850aea363c0862085e26f704015887039ad63dc0c4646b7a1ae10ce80ceb03972623c1a960d1a04b304fb009a884b905eb825e815ec073843a022938088032021900240351c9c872843620363c0da00d8e0228a2299109cbcc60a320b5e0e6310ea42df02e991c4e87144715a1c590d8806c60364836581b9e0dd606d3037dc137c845153db8a9a82f48710026a4c75516ac31e5062324f8d0d708bd72ad105e802f484aec56f4898d0c44a26d035c215b919d605f622e9087b082d30ae0ba50e07070782bac58d41128274418891adc86b84673033ac1abe0d1a06a302eed134e85f6638f0d8f1bd50401421731c685ab056e8218041682b722b7908f088ef420c8212c40dc1001134e84d4426417bd8200235b90d708ce60675819c81a3409a7426a21328bdec346826ea4672134e856e51e5180385dda1889131e8f6a120e859602e922e38171e3148092d0d6e435c2339819d60d5f61bb090646afa1ac519cc0ceb034e03418240052ee0ea885991f15314846c7836381bbe0dea038101c601c94318918ba0bef875541005174e855102a901d512e923e2a62fa0a9a4483a193114ac093a2cd3064c437c237dd0d880d96072701c58195e8b7e174d040145d3a193143aa216918aa232bd16fc0a5605d32389d0e288e2b436201b180d920dbf072b836981276ac69022925c792efc05e642150267c13cc0c7e0a1d0b3e423c27470355419312e7821690657a2df814ac0ba6454d2389d424c06c4037b05368e42864c84f504f18340a341919cc0ceb068b833a80d62c4ce43aa5c86120e8dba06ed812590a68044813ad0ddf06f30279c27f477710a68125a134ea24142002269d26eabd160974134a61b8120a0ea089df1e7d04014483a2e9d0c3c059604ef8c3b06216a330024b217781b6e86dc46ddac3540d8806c60364836bc0dac0708038f01c14090288e7461d82bac08548902184c0c4644bb9f3f8200a241d0c988596027808cc061d8049646dba1b711b7486de436201b181b1e0d9606d3836bc1b8e06f1071381b581bbe072a0240a2e9911ce8caf465f01038130e44a2171e04490b5d2412c11ae04824200a16580ba493fc0715a10590d92083b06d3089f868d2d2191ef090782cb1fc6825a025a82694100112d4096b3a870b273a451023153505321535099a134f052e141d04ee185aac32861560a2b1854b08a866b82a5c201aa37a472721ca10e5485d4051581b101b1e0d961162a8d6c1b5e06de0ea98323947c00d76504d0ec6875b2c2c5615e853e5fc508eb453d88ee8a240cfe8483abec43264b4bd707414f86132c22a613a22635851a1ae119d60d46611f0c464821017a00c2405e9099f12f395dc289b51374125911ae105a2eb686be46bfa339819d606a103588c23c1776a26e57710b2a03b4a155856f415a020b4bf4180343ffc5f9e2fe017f9ac1e10cd8175b46bf235fd0ce80ceb0356035780d620bbb5819abeac17d48cba6098b06c5839ac164380ec0d20ed2afd049fe2170418de2feb481f85a485dda357d0d608ce6033a01a780d520d5a06bb01a800d58305a03b4abf4127f885c105a3abfe4565c898d0802890742c883a5d1dac8430021707488082c8d8e48980363c2da4125a1ffe302d181701da560640bbb46afa1ac119cc06740354835681adc06ac06af018890b200591181c215b0beac3ffc16948b4743320b8786abb02f86378b4a86378c0bd2d1c323a18de8c5215aec0720a90051911bd21d850c5c0c8f46bb235dd19cc067406af81a580d540d5b06b582eed4dbc13ea60200bbb46afa1ac519cc0ceb06b7035d81afe0c8f4647218d8fc44bfad19cc0d2f06ab81ab81ffe0c6f17d581691469c2e1e120e98710c328bef90904848146c7836e81c5410b342e9224dc129e125a1ffe22634647a2c7c18ae055925e10eb657f1023b919f69209231b0c9a030a069f83104343c1a2e0d760647a32390c5c0beb0f572bea8260429fc5fa45d6e12ae04b210af233ed19fe8ce6033b0355c1abe0d1b05dda269d17d605f6169506be49a5a15e97e1840197e222f5c0bd404d4468ba346d19cc0676035f035e82eb6323e19b6bf0610be0432082d0c5a17d60c8f86c781c601c94bbbe120e864c471721c610d880d8f0713836e80e5010b342e9216f816f610cd092d1a830c4121b81b6f117c2d4b0c6f467b069e0354835681adc06204311230a80c281f8a02ac8b3b8200224195e7a8a7f029c0256809582f4217c2a11501154045607632622111dc84c9067da19f919fe8ce6033a019d81abe06aa068d82eed5d901352120caf64448b01ce508d02f7117bd023b90d008cef06bd99e0845d8606109920bbb49ed233981a4e0d2f027890368da58d5f830a09ba8c0b279dd0c782ee645dda1a5912f4067403461eae82f322add199424195ea28a3b03d8211a00800af500c412132409900bbb57a20206d0ce48ce6068b835b809a885e90c4117ce5e13040046afa359919cc0cef067d8345c19dc08ee44d3a22e80990206e1174232b26eb0c9e03a283b782d64978d24012edc1791a3da908d008ef467f233ac0d700cdb2d6504014c28021780862105a080084680477a33ed19fe8ce6033b019c81abe0d1b04d3a132009925f7e080089065787228e81476073a03d8211a011de8cfb467fa33980cec067206978357c1a360a0e518fa18f009905f7e5df407390c030bc1108cc0906466d874bc5dbe956b122f08ef467da1a0119cc0cef035f035ec2eb6bb7e103684ca177704680477a33ed0d008ce6067781af81af6175b33c104c909ff0bbb85d3abb9c47108c974573a15d117f405f20bcd17f7174f063c063b82eed193e897a0318014904fbc3239191e8c6f2ddb040044832115008ac0ede10af23b1919f6867e467fa33980ce8067606af81aa81a36156a44d3a132417768bd605eb8b3e848323dd80ed20e7e122f117a465305992e790907511e8442d1b1e0d8e06d501b641c8c04824240aba41080289074326291595d4288da0d48011b0129e08c742e9220ec0e2886c606f58ba890ca00cbf15be064291140a578483a940424b4b7bc5cba8b1e0885a363c1b1c0daa036c8120909028cdb1739013b8120eae8e054d264ccec5486c8120e8b57174003c680fa207c407d301da41cfc2501024b28f80093cb842120e8eaf03ac83a9c0e5c0e97074d89404092ca3e0024f06a40118e882e343d090742a082538092c8db7489181b100da01b16075521644755c19b00a720a7f0badab4a50d7c8b76043b833980d08126619b6b94e16b41f1216b43e9a16b41f460800854e054f03dbc0f929d3a0cc8327e5bf82e464312031281f4cacc20643a35e90cec0d4703acab83857f23eba08008a2b171d212d012d4096b025b039980f100792040786a98e8d413b971a4323d191ca1624316018d89e9c10015c020b571710a1538153c07c903e222b69350606a146a3a311919cc0676035f035e8191e965b191d09075704ab8381d5e23d3073f02c9c3a44110b424b2363c093c113006d501b6447c004824d48092d0463c16602216a2514b90a45cd1e948b840fa20f9e4d418981c188c8c2749670bce0bcd073a07b783dfc1eecacc134b3040044832205c08180454022b012281dbc077203b4a16b8145604ee461b2ddf474ba241d0b32238a4b90a89451b1e0d8e036c86c59436406d04c99910d85ab88d6c6474b70d0c480c4a06258336c08028b2a0885a363c16ae0d8e036c837ec0e04071807230321d0904848156b7835d908c82d554673010801aae0572455f0b4a85950442d1b1e0d8e036c837ec0e0407180723012090902845916b7adb4852d01318c4cc1005174ead55441d820fc08c40420051586474324a233002f32b4c8179c04ee16d18336d6b9c336c120ead5016a507fb45b0c2d46424f0253c4508075156cb01d016cac1cb96ca43aad120c875045ab874bc0c5c19e04d418245d1aee862045bb019d00af006aa167f1fcd11ee236dd4a0206c41100013880df00e27054d217490a58165942e0819604e7e8ce606b7092843104b5280c448b57350704cc17dd04014483a8cc03a44049651f00253c129c08d70c99a1749082c8e27438a220ec08401176036201b18324a057243208383815fe919605871e548200a2e9d082c842c59952400120f040042a7015400f54862e05aba6508b5923d6d16ae062e259904014483a12591b6e86dc436201b181b4e06d60463a1038473c1001153c055003d922d5c0c7219e04b470b4a86138cba866d82d5d307c8e783264241d0918092e066dad1c856f215513d342419193e8d7e4360219d019de06850683a24f96602269d099404d444bd0bbb8483a19311ffe2ccb449b024e8149e0529052b012091b5e86d943620363c1c9c06d20715032bd198e2ce05681a276c1e6e8e9e42cca44c968022c7848989f5a59f82cf247ff8b3c43df43ffc1f768f3b47af29131165c0fae46150145016ae864e59e08b2a48990fff03ee01e401f1e0f3747ad2145016ae27255162a1af10ba80ceb1259a1ae0b9642cbc45343ffc599a07dc07dd81e400f7c0f8f079ba3d690fa089db1669a2c7938e42d580a2822c542ea08b9d0c2892ce171c17420a289c9616aeb2f215ce857242f7055e82b305a9826b04ea85958eae831203128322416b87d3416b87bb41001103684bc09a90b560ed30fc75400aa88509dc04015611a103808c0048246d7a1b610db28db6436201b181b1e0d9606cf81b981b9e06ec06ef0379c0dec0e070707838b81c9c0dbf0379038e81cae06fa071501c981534a481458f0b0fc59262bfa59090ba743262194054c08c7a0335019a414d423d0464b216f80bf20aeb02cb022682c742e9d0c98861e0657a2df80ba0893b42e0821d80884171e02208135858d205e6461b05e5447aa09e602c2816101d5e2c485621a119057a2072e58cf0631083a8cc68200224190be82b7c431908f5457a82c57422a022ac08ac237a43b0a1da512f40a27575f2c4f11ea81e6956048f9e4615012e8148c57fa15ae2bd402c28161058908c7e15e724b285d3a14d909d48bfb10c30c9685d3a31f8192c85fa0a1d04004200a19310968096a04b581e200f240f2a1617032bd16fc093b4df0810780f0a863213ff0ba743262194054c08a6a11e821778322e0f0742df0778c3c14241d0c98aa51458f0aa44580286501530231e847ea243c454d2118414ce0a6a0241236bd0db086d9436201b181b1e0dcf06ef01b901bac06f2071d08f41135c09e7024e016f84f7a610a555885f41561a1190379c140c15fc216583acc155056f41005120e864c55e5a40c918fc08db06c7810590dd00dd7037d038a80e500d8751c902a69195e86c4029902df81b5e0dc704d701741090485c1023081268164e05960262026f81d5e2bd115e821ef11eec97531e5f16dc0f89249f47552155827ca17961e6d2b6614ab21960578c85961d5f040044832aea5081804540455811580914237a43b0a3b190a20097a15db82ca83b4caebc21608d8f039602c9c41028ed64308224a8315027d91a5c855606778355859f4241956fa851c028f03dbc0f6087a842880ae48567e8422157f85a6108008b2703de24cf119cc067206af8206d17768aab27cb04014483a193108dc041646c3a1b101b5e0dc703750391c090484c415be212680cbc0b27027101ef11e5e84ba3a832b3456f710ac174f2b680200aadc108440416559fa361d0d882956471382df8bc1c100556b2863e0237090f1082c8b7e0bc60d8782888289c7a7c193108c2048246d7a1b610d8806c606ef039380de409e70657a18c84ff4ad5c0b2c1d465660048242308ad1d15ae059615a72abfc164eac0a164e0eab42aa04cf119cc0d5f09f28bbb859503d5955fe179d51248327d18ee13e656790401420b24e04473c24190d0206be06c30245d193e8a5b05c30666820021538153c274d281b04004200a19311b5e86d8436ca36d90d8806c606c7836581b0e0721072701b901bf406d2071501c98082c8caf421102df847aa05d042e0888e90b041aac059382c1c0c64065e055d013105614854e054f2a9395812abfc55f807ea03f481fa01f9e0fce0fc10f5647aba694d5494100112f404bc207907e147eb23f5d0fd88fda557683e7944920c9f463b84cf119cc0d3f06ab82b2c5a5c3aad0aa8224903f12327d1fb68c7703f723f790fe087f247f3a3fa91fdc87f8556823fed0ffc8ffe03f3219201f948ff603fca3fbc1ff407f607f58ab247e5c1ff01fee07fa07e5a3fbc0fec0feb03fa01f911fcc0aee03f883f7c7e3410050c98848146d7a1b650d880d8f06c381b300dec0e4e037d038a8082c8caf454d22df80ba0856a02c28216d2e2e099e0a6d040145d3a18780bcc8e2e4717a1c610e3286c403630363c1b2c0daf071b0391c0e440dba0365012090902a3a411d40105911b60642495d21d30f89224b17770ba742ef0a9805298863105bf0a99c1534aa76032528edc46708e474240a363c0d880dba03740376c1bde0e2a03960174141028584061701359245ca5e820ea0cc64bc5039591cae872c436201b181b1e0db7039081b6047c0297c090506f9437d21b181b1e0e570725041d5040c241d0c9886501210a19a0199e0a9a437d237dd1b1e0d96036c81c58090489370ba104014483a2e9d0c98a1f5122e863901534841652408120909028461049b810a811b6046e0859a2e991b1e0e27438a237280e300720072301b100d8c0dcf037601bd81bac2a2d42ef08ce10cd0190a174e864c42f3242c109881934432f013880ca004d61247a2fd923cc1005120e8fff03ee03eec1d0e0edb03c801ef81f1e04ee150382a690df086fa46fb21b101b1e06c906c381b641b4c04824240a11800934a7d20a5804014483a3ffc517484600230824dc09340f5a54f9238b90e3286c406cb01b401b5e06ca0240a10590854a136174e864c549f0a5610ca0298e42fa01778539e0fff14f22303c0fa08a275325040147ff832591c8e87244725a1c990d8806c60364836581b0e0dfa0703036d8082c8481446d810b00f6885105331040145d3a3ffc18fc063e05fd017e017ec07b442880a6f4082c8d874362a1b100d8c0daf036b24ad94cd2363c0dd00dd706ed837bc0e080709071301cb053560481436c21b690d8c06c906fd038194cc410050854248f426b2a69022ee0aeb5079064c432f01389098886e446e5a1b181b2c0701037f299886fd81c081ffe299203e822b9d15cc8b260abd1a5305dda5e7121e4817e174e85e643188a5b952f41075066325e281cac8e57439621b100d8c0d8f06db81c840db010320240a8ea0321410051c8e87264362036581b0e072106db010590902846e046d86428200a2e9d1ffe233851db88ec00c948d8f0240a10591c96872c021601b24238a0cc647030184017b40ae60623269dc3e84a07d4ab460b028442e9d0c988caf54a6239390e5085de03620363c1c7c64d20802864c4657a39391c9e8728436201b181b1e0daf0391036382064291546710ba7432623ffc163c2909149801f414e38a8f84369219a01b1e23f742ef233885d3a1931524e8c0f1489a19a017f40caf4bc10ae78200a2e9d0c9885e643040a44d0cd00caf47272393d0e5086c403630363c1b5e072206c7040c80902a33c0c85040151d183259472404814725a1059085806c907030ae78200a2e9d0c988fff03280a3e00fa0a8df472b2395d0d8806c606c381c90082ca83e146685e68200a3ffc4e388eae436821b490d880d8f06c381bd81c1e0711039081b64206404164240a14d9111e046e0216017281636861c032123388200a2e9d51a605e646078a334082c8d8751c921b1017f4070015cf0608141f247141c96857443648e068200a2e9d0ad00c0f0573a1c011c0c86c403648383c0e2206da072581205192c846e021502fd80b942c6e174e864c47ff812091b5e86d8436ca1b691b6c86c403630363c0d920d9606c3836dc1b9e0dde037b038b81c9c0d9706df837580de40dfa072b81b481c2c0e0603930a241163c271c03e828e8d0cd00caf541f0179917f405f815cf064c47ff8a04c1eb4a81f0657a3ffc50c0853204d70418c50e8093b544001f4150fa9f22174ea3a3541f17de87ff83ab910fc171e479ba10881854140f455593e38483a2e9d0c988fff024e02dfc197c0660027083ea90c948c97479ba31f8185405e645e7018202bf4a2810fa104014483a2e9d0c988fff029b227185098849c065f01929192e85f802f3217b817bc0421020b2225c113c3aba08028ba7449da21d85060a3a3541f0179917f405f80573a2b995070083e0abd063103040c9785d3a18f817ec05ca0b1d0ba742be02be8198c863103240179917f42b9a1ffe27c707ff818781f54a82042cd221f81e6e8a46025d030a83a8289bb44d5a4be468fc3ffd38ec3ffc198e0a67053501ed10f48851002630269d1a2e8d1a467322ce8483219311ffe04f41401a18c8195e8a67053501ed10f489079048ba1444098c0469303109fe4ba789e7938c012091b5e86d8436ca1b100d8c0d8f06e7839381b7e0dd60379038e81cae06d2037d02a690a580a2b020023ffc4fbe84b404b5025ac096c0e6603ae01e200f20879207950203ce8d43ffc4f6c07dc07dd83b6c0f7c0f8f027709f31163c9c8a174e864c45bf832bd14ce09e704ff227ed17cc319a0c98a73b13e309dcc657c3ea910fe3aba1ffe0cc70533829a8458a87b443d2218e0132c6256174e864c430f01385137c866031b509ce135d2481458f013b80800a7ab42a702a78153e0f6f03e481f313b4c9e914326861013d2a30a8164e3eba4e983cee4efc8906428e014781efe278d049da8f414f2e07bc457d033190c54512a28920c8f4315018b8198c87a844ffa12e409bc1d411e5f064c45bf016f8195e87bc4533829a8289207b044d70323d191c863813b808660797c9d080c98a77445bf032bd198e22c542ea08de847a692da47a086581259a51248dd4241d174e861e05bf012704e9298da137d064c53a783e2d4ebc8b7e0657a331c431e8610061509d243ccc24ed47a0887613ab21840198c862a13a98c8f862322bd927c235be1af4867606a382b68a06c2cb80f88a26d15b52749049da21f83acc241d0c988b7e024e032bd09c28a6a135d0ede11e982ca83e8c357c0d7c0d86093b8bbb832623ffc0fb80fbb07c789ca513b409db03d223cdd1d5c8a6a043f02279195e893b44e701980270c5125392c2dfc49dc18b018b692ce191e8c8e462da3d787ff83ab9114c84524447971e8d998eae87ff816441f54a0651d5d09064483a3ffc08b204600230824dc0934265a03ee03eec1d0e0edb03c801ef81f1e0f5a428a018b8191e8d7646bba1af119cc06740675819c80d020d1e03488349c1a5e0d4a03530355c0d5c0d5f035f036180cf00690034b01aa81ab60d6706b5834e81a9e06b8048ba996d163c269a05dda17d009dc26c8136c21490148c12724fc5030ad0af02cfe120c8fff027d27e3009e48a5b031c015010a10893f0250017d82d620620433308b182c94100108028ba747ff816441d5c88a6436821b450da48da6436201b181b1e06c906c38373c1c0e0e0f0717039381bac0e0e072b81b6420640df6020b21799090287b4454d21088111e046402160296c0c70081b428429594132c0f3744d582918097c8192179c04ee05d3a19311ffe266f03e8299e90a480a46064fa3cdd198e0eae445321b410da286d2436201b181b1e0e2e0727037e81c7e0e57038101799195e8c670c8ea45dc2af4100108028fff04fba25fc12fc081b479ba1088082c98c01d5d0fff02c8815580b200b3f475722de9193406580292018443f1ca1c8027d27e4c3f18097f03d2213c92134489e09dc188a0800a62d1318214504c72264e1315215380aa0062e0647a45f059f43ffc0c480c4b03130326c191e8d77435e219d019d6069603550356c0d7004fa459f2167914ec0b7a4577815e8623418300c5c0c8f435e233ac0d700c3f458f08754757c3d781eb607aa4c550400425a012d8de5496fc4a880582130222c9c1654261d453d014500f50076107ab21ce1164498280ea08eaa4755a18b80aa80c8f46bb235e919cc067606af8351c461c2eee120c851c051d81ea10c5c80360ba80eaa42ab11c3918083e793506444608028ba743262917431c80ba64859a8cc0153484164713a1c511b1e2481036201b181b5c0dfb038101c600e400e460819012051b9e06ec037b0381c1c1e0e4e06eb038381cae24140215010b04a9c25d212e722f380bcc8c67083f014d9195e861c02752163109ac917715d70a7a051308d7c0f608f5a4b94873a0763869647bb42e9d09dc255a51bd08c040bbc256511eb839f80c8204d64a8704004200a2419163c245d0c7202e992166a1d5054d210591c4e87144715a363c0a582481036201b180d920dfb038101c600e340e370390039182064048146db8373c0dd806f60707839381cae0da60232011b810ae042a021609624477e8a26031c867811aec8ce6069782839147608ab0277258085d3a2f380bcca54e030f041f80a6c8640030e224c839702419477e8a26031c867811aec86bc4673033ac0d020d2706978355c1abe06be069d0245d141c850845dda13c50bec0b4b425002e18203c327e174e90874326226b9139e0a6a02c6232bd15d691c50617058185d3a19310bcc8c6702fa041f817768caf46afa820519cc0610249b0ba74326215c915cea4c842f70157909ac89ae4535228682cb21d58200a2e9d0c3c24eb111e8442d1b1e0d8e06d501b640e040718071b8120909028464128c2207c0bc00bc6128e08f4c486c8609078da28ac1aec86bc4573a92cd19cc0ceb055f032683aae0d570357034e83f262d2e0c94a51944fd08c78c99a4498200a241d49eea1b212808125947c0049e0d480253c118e85d24417020ec0e289a1f4363028ac1bac0deb1259a92140cb0295e0c988db7436f21b101b2c0e27039501749174c8b8e21ff09074326264cc092c8db7436f21b101b2c0e27039501749171c92e6080289074246087d44898245d0c7202a69490204824240a118008c2093710ea82e9921668e27438a2363c0d8806c6038101c600dd806f607078375849820416523c810b0085423d3075522e9d0ae48ae742f70179920fc0bef491f040145d3a25b80f0c89be0783212e838804082195e86580515a4b3859501658755420b8d0fc8991131c241d091824ac42cb074e83050c96847384819255292411dbc241d090484814230024d8126e249f46c78924119c43a7918543aae0802864c46ed837bc0df40e2a11e822a690ba0865002c281610491e041651d8217d1131c100511b60857027505368200a361c1b560416446d8906c29b410050840083f0c9284e08326236bd0db2904b43620363c0cd40e4e390904014483a2e9d0c9884824240a118008c20937020b22e99216688db0713a363c0d880dae03900392846708db7037601bd8192ca42545f78906c0ca014da120e86fa46fba363c1b2c06d9038b21f68200a913022168d8f06d501b64486a8482520301038463c241d126c093a31b10907432621259447a0db74891819290d880e1e071382e99197c17020abc15ca120ea3f746c788f41126e23fd09050a2b191d040145d3a19311b1c06d9039003928467084164241219290bbc0cbf478f064c437d01ca0ece42e9d4842864a42ef06348483a8ce1476e0d8f0241224dd1e8410050904848151d408f194828042a09d50401442b88e78483a2e3c165405d24713a38a90d880d8f070781b64163484a6090309074241227e80c948e4743620361c1b6e1a90092d06d846db21b181b2c0e3f0393216c8390039290b641005120e86f8437ca1be90d8806c606c78361c1b6e0e3f036c8392809048481432528f1c082c88d7024b2118431a4120947b8120635200461092d090751d49032888789a7848ba296c80f431bd131c8c047b3c2df8165442ce15ae8c061b1e0d8e362d064c437d038a80e500a9a486d85d0820022b790834135208c418d208028907424b2239d08c006d650c004168200a241d085408d7046d812590ea2849a113d0ba746d7a36d90d880d96071701c9919ac2e9d1b0e86ca4362036581c8e0719466b046c470704014483a11b91c2c8e0c20b42ca91ca436d9473a8d96060781c9864b419882e042e9d1b5e8db64362036581c5c072602f32182064b4241d30e28cee174e8d87436521b101b2c0e47038c85fdc64b4166481a42cbcd5a4392846708c0f192d0416446d0118024b424190a48101e462f8140814b604fa422f09178200224191ffe04540455011581d74076c076da3b7c1dcc232f03b4a8d850b680eb6428b0898d44c8a35b0d4183239188c8d7748bc232d91aba8d64806c28980a280ec6480e07618637818d9162c2ca83f8c3a5e0c448d6e46730355c1abe0bbb4637816910b828cc608028b4a42d222af80bec05c1066581749209605090715212091d8c8d8f0381040c9084015ca158e2d2a08dc105a090490b3449b910b85d3a1c601c9405e6464b22f6c32542b3c20b48a1074bc1711193c8ca9131c2e1c2d2432dc0cb2167a300423ba463c8c9a0a128a6f141f1eb3464b05612d23090742e205ae908dc08da0dbf0496828905059189818891adc8ce606ab81af8462a327e42d21ffd3a37063a02b08b4a865b81965188428a875b41889460835be0ac22b6a461422c54a24948d913228c090cb20cb70647a35dd0ce806aa0b3d2267188d0907432628b85147c0a3f0290839d80f820a9a466d81be50d8c0dd611788898d44e089f2145622645173a1840184e061407bd21e6109c284401d4d0c46435c233ac0d780c8e45f51691916421d1419b622cb516b031190d708ceb035e028ac230e899214562264464d019643a048c8f467301af10d7c0ceb035c10679131a89c00aac4f8e45708f9645270c27193f225944c3040051368418c0c448ade42b7235b90ac00ce6040da357c155e2eee45268c170306030681e4e0fbe0310a336c1adc86b84673033ac0ce40691068d035180d781fee07ada2b790adc84004757a16584532a29c4212010984e5410011036841a20410f4a509fa14a0431a85320cf00f6a9148227c8ffe8ba68527218d913808a3444da15ba08009a544563089b420c617a215bd0c5a0bd90caf4633917782cb07ff42e9418e85f7410012d2293e3456317a28bcc856e82002336c188c969149f1a35b919cc067206af8158417768aaf2f5305e811368ade82b0856e8350a351919cc0ceb035f01ae082bc1ae119d606bc241512700c450bbb4e038d5f864fa740919cc0d5f0f9182eed191e9189208506be46bfa339819d60d6e06bb01ac4243a311a205a91310903094b122f051605130778860b0bfe830902aa89f1c1af91afe8ce60675835b80d62444a134ea05f02648bbb8216058c85d3a88cc3264241d1c8ea231221b0ba743262325d0c9485f806278333c32143138189e192a120e8e4a43932363c1b2c0e2a06db01749129e12060802890745d3a193122168d8f06d501b641b9c07200725064d409028482446b8253c08d804a60463a1749107e0e27438a21b100d8c0dcf0376039381bac0caf4270226b94408064a464b22f6c31a4193118f40cce026889d78483a1ba91bac86c40363036dc0db006f9024b26498240c40d42414241d0934049c024122e9921a21b6625e84af6080284524c6c81059118e042a11fd0ba74326232bd171c1e54461b830e8844c1b411b4c86c40364836dc1c5675461b1e392a3242125a362c1206094c125a0ad4061c0b190907424d1ff0848322b690d428ce603408355c0d7c0917464fa11a418ee2d2e0c98a15d0876218d8483a19310da08da6436201b241b6e0e4e06fb0767024b4100508a498d926f906c403681b1685c7829ac2d761746233c179a120e97214240a24d8362c864c46d3243f90d92066222df0907432627f183ffa0caf45c7017450b808e1e470fa1b100d8c0db70368901286c3836dc808430a83a7a8c4645eb046346b74189018940646466d939a866d869f8623474cc153497b346fb222380d927fe61874275a174e85fa09a30e27481121268389285fd0d8c1b160e228712436201b180da006dc36670bde09fd090745bd82e991c4e8e2b436201b241b6e0da60229222990890485a0c68192a0da0903d41110e4e439521b101b2c06d0071381b788154858107e478d5180c060017771f6e1d6d0e4e439421ca90d880d8f06cb01b401b1c06de3667205e1097219600a48062c0647a35d91aee8d7b4673019d019de0672034081a580d002011109f83bb91cdc12004257040145d3a1931089404524368236990d8806c903760381c1c1e0e4e072d837d81c56100d41c11ebd0f8ea11f825d0c2b820024f4111de9d3b422e17508713a38ad0d8806c906db83698d99c389c5d3424190b0420f90777239b81d7e2102064fa52351aec86bc46bda339819d60cef0340834e80d0012000317084180a808a47048ba22ec96d4241914dc052e02982031835f235fd19cc0ceb06bb01ac4191e8c8e462d91888200a2e9d0c98844a022921b410da286d246d321b100d8c0d8f0364836dc0dd80e070707839381cb60e570387037d81c56100d106e832bd417e8aa6410704004483a8220415c85d145d3210180e6285c105c781710092c8a56054d214b00a6407394234067810c720d764673034bc1a7e0d57028422d2d0bec0acb456b85b68483a1931195e8b8e0535030e8410685d14f2a22a6913ae91d0103807ee915d68a17049d12cb820022419120ea08802e8a1704171e04964497029581534852c029908265115408ab0763267810c720d7648bc8a0e90482316c191e8d76467301af81b0c0c9f431b06669040233981adc0d7603102323d0c20062a41030907432622df80cc41d33092d0b8e061d0b1a852b1ded8483219310d020d5f035f03618122e8bbb464fa14c0198e0c6b0333232bd0b820b7e0ba3040145d3a25bc09700784422501149337213aa0b04164a0da41b6b443f88a68483226dd13ee88be0497843c84bd04d4820026460408e1f0b1029881501d6c10690810212f040dc5710b3b41001120c886b021b080d519cc0d760647a316c253c0bbb491313d38292018b0191e8d7646bba35e919cc0674033b0357c0d2c0d1b100885f8d2cec1cc61776898f134f05ba19750691035f0327d14be272e09e40917445b04fa86af81af8f5a424191ffe0d76435e2339819d60679068f01a441abe06be06c30353c0d700bbb464fa18890c408a5f0635816491854066644d504f492d7204a4088b0400448321150115613ea191e9b3809f50fff062d8323d1aec86bc4673033ac0d7c0d4f035c0327d20808592430906208715a7fe10d92088f06d304528713a38ad0d8806c906d301149114c84492e3d09370d5788a6828a1fd48200212d012d4096b025b039980eb8080f398f0c6b193f06bc4675834381a747e6e114c971143682236c111e06c403661717871721b1071b41005087c087f2e3f060c03e8a336c0c0a062e259b063a193f17b40c4104014b90a40d11b1e10324207020ecb88c241d1c9c8728439521b101b1e0d960368036380dbc04524d5610118225019313f4e845242e201b411b4c86c403648383c1c9c0e5b071582c6d201a0caf42e92169814d4335a0c98844a022921b410d88072107270396c0c82100d0657a29a8da5424191ffe0a3a04870122412b661fe120c8a3b09e5090647ff82e1d0940094a0a81062c13ef0c57167d0906449f127587ff815e45bd4627c64fc7c593ee687c90fc007a4509dc062e3efd04ee0fbe87c98647c7dd03eea67823a9486d148b9a1b180b7c087f3863158d1aed0c6e3e4f1f670647a35e90cec0d1b3ed10400448321150115411da203c8501369d04ee204104004483213b83e8284540455022ac1dbc1f4d03b0a28b81d8c84c90fa9811d90a701b4b069787c8d18dc283a19f686804673033bc3e468d7b3bcf062c0f8e813e114ee0476467da1a0119cc0cef06af81af81af67ad23e581f213e7d15680d711f2e0f9807cc43e729859240104004f9b22128ab4c7ccd19cc0d172041068a0b22099a85f59180839ca28b839c418b03e16408209921f210da587c8d18dc4602191c8d7a433b0346c8104357c0d7c78da2d6486b8467583468810434ad0d2c8ce6033a0357c0d7c0d773d690400448327bdd081808ab076f07c0109dc1f040f7e27ab91a2e8d1b4673019d81abe06be06bd1eb482692346919d606b8313f0c8f46bd219d81a367aba3d4684d24f188345d24e2411208009ece440b01d143db884ee02692345d1a348d1b4673033ac0cec06be035c035e8191e8c8e4c4f9be2835f235fd19cc0ceb06bb01ac4191e9e2e191d1ea34277013491a2e8d1b4673019d81a4e0d5f035f035e809e41e350da70c9f8f65213b809a4910f2d651ea54f58813b809a48d17468da33980cec0d27035f035e809e41e12191d0d27434a234a919cc0ceb033b035d81afe06b20f1a8c9f82e9241fc6dbc14003d1e1b4e37ab04ee09a50d17468da33980cec06be06bd0323d3c7e323a3d4684ee36d91e910277013491a2e8d1a468da339819d6067606af81af80d700d7a0647a3239313e0c9f463591e183d9228b83d5424193c9612000f3f227ac13d40a470647a245d1aec8d7b4673033bc1a4e068002792232c23b479b93cec8c6e0f28a14b819cc0d2f0234050883d9013c91a4e8d2a4673019d81aec06b23c6b1e6502792349d0d288ce60675835d81afe12f5191f09064f28a33981a5e06be064fa18b0191e8d77433a01a5813ee88b6048ba296c119606390a11064c47270396ce91c33ec1aec0c8f4647213d8140e11da0d028d064683a339819d60cef06bb01a500d800c8f4647213c90c586f8a316e85c627f90d064683a33ac19de06b10360047705ddc323d191c8c5b06358bbb8297031b820706f9618b606381777040044b3825a812d604b6073301d701e2e079205d707775125c1e114277013491a2e8d1b4673019d80d7c1de106bd03c39191c8a2e03c2a6d38906424190c989de20277013491a2e8d1a468da339819d60676034081af83bcc0d3a035c035e824000917464fa323d198e05300315015010c408522030802a690df086f9436201b181c9c0e570657a2df8663477990a640ce60787235d818dc323a3a9a1d431e0f06100c411d490f1d04ee3b3b09064340834bc30b6245e09dc77520c9886fa03940741454d4377c1bd409e6143506f815351da04ee68773914dc1c41458f1dbf8e091dca8da701e15145c6db6193e92b1467301a0424001dc2466504aa8647415011a748ceb3a6b09064483a4ac519cc06810ea186f941e0e8f0e451701e1509a48a47052301a311a348917433a033ac093c0d6b035c012591b6e8dba43620363c0c4086d006c707580615c76641e0e9d9a495511878657a29ac54d44ac8ea1c75d43b129d81429105235120c890746bb24f4119cc0498034087534122e9b631535110d0df10c9f435f21b0119cc0cef067d8341c2400755625640681090004aa8191c8cca02a0234e9297e0ceb067f04908477c75cd196c6dc63adc92004340a33981aec461e120c8c570647a35d90d788d7b49e82339819d60cef045b81a041a7406803a9f040142c883a6d1e34844a0228a1149106c085e082d065c065b139b848325040a58433282892323a20a2174a198e32be122e927511df052c029906f9478747500200c750518540a4b0623235b919cc0691035f1ae186151d3d822922299111c59de188c95fc09b9090646bb24f4119cc08b6309316761e0f0d1a09a5088f2cef0534022402a693250114a0d028d074673033bc1aec06c00647a323918ae48320a808c8e46650531866b0caf86dba1b790d880d96071381ca8e8dc19d033f45cc8326473843a0804ee0e20a2c78398e8e9b4c4ba277c1e0e84d2468ba1a3119cc0674034881af80d201072064fa292cc29414a8657c13b839fc71061adc0d76062321964647c1005120e8b1e0e2387170082c8d8746c721b101b1e0e2706dd01ca0092c900d0b61219310b6808f6078d216441d36878e45c7811240ba2971545bd829ac657c1005120e848c0e6322a3c152e100d472721ca10d880d8f06d78363839a29c470e2e04168200a6e4d0b9c1bca023f26e08082c98f103c12276c378c6cb6395684ec0e5a87105163c1cb842da03c690b200e9b4d582277c19cc13641e0f064c4c2086358dc9c100538828b1e0e2387170082c987c42da011f039443c6a39060f0744ed06cb5392285b4023e03c6938828401458f0711c38b80591020b23a6d0f1c8d8746c7221fc0b7c06c406c7836f81c4e07282de70401432627105163c1c470e2e010591b1c9c5b49fe2363c0cd407280b7610b38e2d071d4379a1bca023f21b651b1e06fa054d214a40f0489db0da7a2c78de34100509dc1c6342da03c6938828b1e0e23871700b220416474da1e391b0e844a043f81b100da0114638828401458f0711c38b804164de69c5b82170e9b8e2709078200a241d08c81b820e1fa23d809dc1c41458f07118388e041646c3a36390d880d8f037c042cd12742a6a08603a6e0a580532078721415256434be09a494481a351c2a423d06f3438601a8544ed81e091d368529043f02a692f6686f945cd18c186df893b858f06f191d3689db0bd9a14a43c147044384e8b1e37331c2244ed81e090a521bcd153509074326270140f0a9b4e0e0582a69126c0a560241236bd0d880e4e0657a331c193e92b20d7d06f8437d21b101b1e0d87036c9b938296014c81e1c9be54673035b83114193108c20a4f0241236bd0db086d9436201b181b1e0e4e072b81be815349bf54535107c832622a690a580a6a0299032bd1e1c8b7e0df2a33981adc0d7606232323d0c20062a198d0d2f035f0141918dc327e08c0093b443b011080882078e43c122918201c8c2a0348240f8623418e433c08d764673034bc0d7c18660a0d05961d37052c029906a207874116408c20785428a1b3b8483a6d6516ae1b9942da06d241e348591074da1e3908940452436821b451b4c86c4036301b241b0e0db703708373c0dd80dfe0707838b81c9c0e5b06df838381bec0e2b0dd0012591456087f02df06cf8b79c12780a680b8f0cfd25cad332a843e23711b970daf1b8e8483a123030821b810200a120509049b82023004168200a442d1b1e0d8e036c8120509049b82020b211880f0a851436c308db36b106d946c7840d074dc10050c9885b20c5b8105908c004824c6c236bd20968b7e036201714bbb44aa8647c15a8133c089710b70f0e495519e08483a1b481b745d1e08028d8e036c8105908c411fa0df0849e221b110b46c781b64da8c241d201a872a46cb01b78d88c2d5cd42c3c39144c6d56149c2a6a08c808db35190a9a42940caf824121164d9dc6a0c311418b0361a9b38191f117b33c10b8e19ad100d472721ca10e5486c406c7836580da00d8e036f06ccc74dc116408c2078543170323d13ec8d77433a06968200a215c0854275e08028907422922299111c04482e350f074d52a2c78361c900d472721ca10d880d8f0368036bc1b1c1b1942da03c690b220e9b43c721149111e59fe09028482474da100508a488a64215020ec20b41259093c0b5735391ab33615051403160149027cc6c150b680f1a42c804d94d584241935c01ae7048ba24b822168d8f036c8120509048464022c86bc0193e90724348a349919cc0ceb069581a64d7541af91afc8ce6033a034ac0d30106d078724070d5bc1a091a0e8674067781a480d801072193f1abf03c2a6b6d08c217211d3709074885a363c1b1c06d9080e06a4009028f0e424b21190144c0a5a06dba63390a0a86c402910293818ae0d2f471381e0919cc0ba6430a01b040b7232ea0a28062c0292013e50d2c867406bb82d5c647c1e150a280a4709f10440114d0a5e0a9c233981a2e6ab61b4c9689174d0a2b09a5040142cb01149114c888f043d041682d70f1a8311235b90d708ce6067581a441a3404e4453784d28806a39390e5086c406c7836bc1b1c1a930d4819fa82d9016d00b9c69d20802848142412235c80b43c3933c0863908bd0a0f8cf0218e4306e35da0c448a2b035c269f919d606362e45108517770d6e435c2339819d606be035e14ee852704d6835c233ac1a8c5ea219ae067002a202a3c0a940a97066f02e6c0b9819dc0d29010050c98875a03aa01d380eb00caf4727a1ca10d8c0d8f037103638082c88d7044b09568cef03239191e8c6f062d02eed3494357e0802840e040f81040105c0758030303a9cd24433980d425ea2348c04ee3473064c473303cac33f48caf4ab3839390e5086c406c7836bc1c7c0ddf33cd0759032621d68195e956707272393d0e5086c403630363c1b5e0e3e037a01c881bbe19e604f3067fc344296b247b521ae1232e67821d2e072e0755210011ffe075203a821d450a2806390cf0235d90d788d7a4673033ac0cec067206978355c0d5c0d5f035f01ae01a8e081b423501588169697ba42c802e1d0a5c04c80a110ba742360286d0a188bfb18ff04004483212d0096c075c03c401e150a28062e0647a35d91aee8ce6033a01a040d2c0917422f09f686bb2473435e4118808fc846c04f384031311a27fa144c0639191d0d764bd08d7a8200a241d0c9899a80cd8a20b8339a0caf472721b100da00daf022922299094c630e174e864c460d83078183e0746076f83c980f8007ca07df81f490c0a19b5079d2276c337016eb0fad045244eb242a0368410f80b0092db114d18d9443d81b4520d61386174e99ad45e381790ccb41931195e8e4e436201b4088842e9d0c988bca05e58311c189c0629065581d241dcc0f2b07c303e681f7c05e107d3a1814331a04490200a11490da086c406c381b84082c88d712ad04014207020b809dc061e0cb681e7932f216eb07d7a10f8114c86d04362037f81c1e0e3b056b030ec08922c6e08900452436821b100dc206e606e781bb012ac84d602360134427441001120c89af0c6ca21ec0da086d1436921b100d8c0d8f03708373c1b2e0dd6037901b64327a844804ab211b008f40f6e44ff028980c720f5f4647218b81aec8d7746bd233980ce80676033901a040d2c0d47040da245d0ac40a47022f027dd0972042145538adb87a7226b83234047e44ff011b01ebe851432411075031a10b08483a442d1b1e06d90240a253c129c05d2454d21c591b2c37de1bec86c91b4d094e15350ba742ba2647417b4179a129e174a1edc8cdb026318ad85d3a15c90bf215d231a010061af4323e252647a608028907430f06409083c083f0241236bd0db086c40363036dc1b9e0dbf06eb038e8092c89ae049da16f80c321386080289074c7b012591b6e8dbb436201b241b5e06ea0374863082414110408c0048246d7a48ac36c4241d1c9c872a4362036581b5e0dbe036f0125908820460049da2e6c2414241d1b0e8d8e43620363c1b5e0e2706dd0120930702e9a0be2186610f6229a0904913121670daf436ca412d0d880d8f07271846841d820fc4df419311b6e86dc436201b180df00e2706f702a690ba4866a0a6d083b08fd083b213712f61277090746c3a36390d880d8f0368036e8114c887e092d090743262363927f88d8f02e2836e80e5010b34b76049684d3a345d1a348d1b4c4f2339819d60676052f81af80d700d7a064fa323d0cb218821a2e8ce6068f01a441354139219b60639312b0e9b427807828647235d919cc0d270697813c428341cb909e039ae130c319a1a3c069127ed077642780e9a820022419115408ab076f01dc8305814160ea484f01e5f0906428e0336c2a04241d1b1c8d8f06dd01ca03090125a08d006390477a5a4c647433bc6bdc36bd0db28db643620363c1b2c0e2e0727038a80e4c5ff2185426ea0a5c327e0e008702470321b101b1e06c90717039381c540e4b2ff908cb052d85058340a341919cc0ceb068b81ac42f9e13520c2813720ce8345a174e86ca4c1b236580c100c0f038c85e683408917832624ff12ec842ce098c182c0234050584c389fb8483a361d1b1c86c406c7836bc1b7410b34241224dc24b445e42834361d1b1c93fc43620363c1c8e07280b9890b3874d2277c777434bd0d308ce6033a0345c0d6017cf134f040044670232c10369070433922568c02419c919d48ce60675833ec1a0c4a26134e93770693834bc09e214160eb289df0f4d0eaf44ef8f4a8753a277c3d0c5fd02004484468bc231849dc11e1116e5f4a19f6918c2fd30d5f4be723398a084109840dc5d3468dc31f88cc42e9d15ac8c7e02fc864985d3a2d9c174c85d24b98a303c0c10179a186e179a0ce416b8103709064bf485eb10d028d064673033ac1a2e0cea2fc70cfb467fa33980cec0672068d8269d0800898f083485a985ddc31f82f3410011ffe08cf04750206d155c0adb42d082ced167c865a16f508ef423c21198ba641808bc0c24191abe86b14673033ac19f60d062f590d5f4358a339819d60d6e06bf841002c08423620d204d444bb081b8340833fca5845e602eb60ade42b7231190bd05e660bd22eee153486f846fb21b100d92171e06d308a6848ba480008cc23be0ac4206e08008ade42b725e71155c056220770aae10370ce6033b0357c1a8e5e72164e3e7a15bc856e42ab015845ddc301c0c022eee2f283aae0c64331a0aa81753456f25d6d24e21a8619cc1a060b8811c627a21a060d880e272f07064c46c3a36390d880d8f072b01ca0a85c17102e845944380418105ddc2328477c363c3944193121668ba646c78389d216086c4031903938657c2da816ce1df2171c17460e500caf4715165a86d7037a808e2287a2bf4862044c7835b919cc0691035f0405064fc2df88864241d0c988496425481720113e8caf45bd888683361064835f235fd19cc0ceb068b8467112ec13520b220c2a2e9516040c4108ca1037064a450b09fe833b0cff8467822e8838415509f1c2d9cb9fc158040dc12590890114a114c92db15fd0c9f430a0315cac5c21fc57f440d10ae48d8f0e0506f846fb237dd0d8806c906cb036dc1b4c0716205516760f4511390ba5064c464ba3259197c0ccf195f0614188d064c4229225591b4c85c80364832bd1bec0528153506bc191d0482489890348b6084168200a241d1b0e0db7020b221e824b4223c2294267c0ad4216e120e8dba06e30444c24b41005120e88a6436821b451b4c86c4036301b241b0e0db70370839381b7e0df6071581059201a16fb024b2299808d84ab6120e864c423005bcd12740b7e054d2299c657c1931127685d1452b110c84c301570210c31685ddc2df8657c30a80b22055406232503d0d70856206758351856d4241d08900532024b2293c54d411283d0c1001153c055007c5a1e65168e8c2a02c88355d27a2311a0b7c42ce08028907472721ca10e5486c406c7836581b5e0d8e036f01059092c8462023608ff85c785d28483a361d1b1c86c406c781b40809c2dec657c412c240c5acc200410010d220d5f05dda3068265e272e0c181882160c8b1f15d504004b4e846e91aec8d7a4673019d80ce40d1b09ba881b862d0b3e87ff832391aec8ce606ab81ab8170e2d2e18b40c8f46bd219d81a3641a616543dda080088ef423c2233c917435ed19de1a02222e311a0b248ceb1a9f103f1aed041646c3a1b101b36219e0d9238ae1ffe06b8435d233ac19de0d460354168082df1173856d85928200a39390e5086c406c781b401b1c08a6421f04168200224192c9485380b280599d102c086b021b01d1427a48ce606bb13d485d324200657c48010d028d074673033bc1adc0d76036003239191e862043060196490642e382e94241d0c988a66053381259195e86de46cb072a83620e4e8200225a812d60e6609002422c341410012c888404040782eb80bb256e22c40162a0b1a0586918340baf03102572d1adc86b84673033ac19fc08ef423c21168ae4c1001120c886b021b01d14100c04060a05856e123144a7a0800890643060586910d60436040301018281612a32b71040042a701014081005d602ec14fd82002483411de84784b00211682b969293040da21281096084609cb231ac2c069410467301a4413948d1e035f026a90c28327e0c4086b84675919c8aea257dcafdc26ed0c40903e0d2115ca120d0bbb431024f446afc4fa02bd8865c026d048391a3c8ce6034d035d80a4c89ef191f09064a820576519cc0681068f01a441abe0d86048ba26a917768a5e0250825180c2804e6464fa2fac33341a701aec05404647a297c8f9410012b928ce606bb022e82b969293094f2211840dc5708a6ec4b38905c24190d020691048ba29789344100108184eb60800880f0204056e50c180620435c233ac19fc4dda241a4dda08008fff0ac1a15382b4c14dd44b5025ac0e680ebb03c483c780f208792079303cac2ab0955d2b3f0400420501d141776920d06afa4e6423c410011ffe14dd44b5025ac1d760f1e03c821e481e5615584aaf2297c116e13d0023c2323d19f68ce6035f14ed8647a35d91aee8ce6033a01af80d840cba193f040047ff853f50968096a04b5839980e680ebb03c483c780f208792079303cac2ab0955d0aaf2297c27cc06be064fa315c191e88b727a1138408f1138411df0ceb2abf06f1437921b100d8c0db7072701be4209c4af21a341352297e1502120c8a6e024c011e12a7233ee120c954a0647a35d91af68ce6067781a040d220680048ba23bd14bc04a1138f090643150550008f08cfb467301a040d220917452f04e4822c8315c2a1485220537027bc2a6e8ce6034884e48483233ec0d340d6e0477a14992a4e0c9f46bf21b010ce80cef03490341c138e84a1122f09064483a1931198e06204272218401854069243c7219d025de068208270245d093c049642df03a6d10fe093b46df21b810d880d96072703968201a0cc6195f1504064fa297c0a8084e44908869c848321af90d808ce6067781a701a0e52ee080089064a762205810d6043603a282eed244c0d5f4358a339819d60d7606bf8323d18ae327e080089064a6ea2a7829ae8adb4350a351d19cc06760340833fc11de8478445b920b82002206d0ce491e9467301830926c24190f92144b4a30a52f118ae1410467301af8193e8a5f0a5f8150109300a470525011e10cfc8cff433a019d80d100d1b026004d4869d233ac19fc47aa18ae52e6122e8a5e0a8109064a578327d0d7c86c04673033bc19f60d07090588ef848323ffc14be1490023c233ed0cfc8cfe467fa33980ce80ceb033b01a041a3c0691069b034e81a9e06b8068d8245d0a80862049070272d08880592426a230a813dc149a29188ce606bb018d8647424190d020d1e03488245d28f813054310249490d7084a106758272d1a3409aa426c04d48483251c40a808d3a4675833f81a3408ef42508272d20d41352120c8fff04f784838139684a10222023bd0cfc8cfe433a033ac1a6c0d4f0293230a82c942419191e8d76435e235ed27a08ce60675833bc0d020d1e0348834e80d7006800477a22dc122e8a5e025081501241e1882288c0c8f435e233ac0d70188a120c8c570a0f850e519cc0cfb06b7023bd20800c9f4360233bc1a0e482e120c8681034881af8122e8c9f452f041011ade86b8435ca19d019d60676069b033f81a340d3b0477a11e10a8084a104f78272d09a884d80a4d09064a08233980d7c0c9f452f841010d7086b94675819d819fc0d3b023c212602a0433ec8f54100120f6206e16541f120b2c1cba0ba80baa05d581758175c13ad08f8847a411de88cf02002241927be206e193e86110c410d8746c721b101b1e0e270394104584d51015856785728647a17b11aee86741acf106e08f10fff02cb02cac3e843ffc1cfc85991d0f10510ba30bcf061312fc8673133c82c88184815bc9116188d06741a9710f215b7086b021b0489827b28ce606bb11ba835f04868193e8c8f4308918a894f122588428c9f834889cb86730d6e86bb235ed19cc0cef034081a009d0c10012772841909cc233980ce4069106af8206d1776899709de04a2d27404e5e120c8a3a028f04e4848324eb91474051e024484cb919cc0d6e06bb048402670323a2746490208008906440b811501154048a076f01dc8946433980d02480223fa12090900047886bb21af119cc0ceb094411dd8647a4624623433981aec059c191f0c8e45f7235d919cc1ad214cc4dea080290b346c783638082c843e045321b411b4c86c40364839381c5642c619fe8676068d84d48362a1b1836b41149114c8449242d088f082d0d8e082d09074246011c0965c339868bc233c477c25ec26a44d292646853809af84d090ce806b005dda4d8815b68bea02fb02afc191c8d764673019e40d224a9e1a8e867606bd120a820024d4415b686a146a3a33980cec069106af833fc177688ef44cb821184e541001158c084b05dda23bd1abe8ce619f71339429c018810d708ceb067f035180d784cfe0cfc06a206bb84910477c19d00d1813521a2e1352191e8bd609a91253265d0400463782eed244a86b0433a019e80d240445442384e4833c81a441abe0bbb44e5a1391132e0beb0222a323923124842262a8ce603488357c262e0bbb456da13911a8e8beb033b035e864742eed0bec1392080086a106b7035d824200c8e4647a2f3c15b68bea05dda1ac10ce8067a0912a1090222c297c0c408d6e435ca33980cec0681069d848002a04323d13548d7646730d1e849da1b450d8c36fe0c58327e0d881b421ffe06aa06ad82de859dc19311b6e86de4362036581cac072a0806832bd16f6331a120e88a6436821b450d8806c606db83838092c85be0b0310eb0da3046608ed0907427801100114c86d04368a1b100d8c0db706df84aac24b4494c340c18812312323e08028907495ea1b100da008a64229210f80892088f024b210591b748d8f1b1d12b0120f100d153506a4467781a3826a43ffc0d580d5e06b784840170e2d1e19cc0d1709a50db7037081259171e044912ad05be12770d7a433b0346c26942419139484e444a38445894f235d919cc069104c789ca86472323d17d60c6b04e521a450d248ce6033a049351afc47ca0ce48cea4673033ac1aec124d46bf91f5890688ee88fe84824240023be0d0206be06c3048002412047848faa24190d788ceb069d022dc122e84a204a3015010cb80c9f4635866682510540840da232848bc49c03104339835f435b90d708ce6067581af80d780c9f46358c8e825089cb8200224190c4085e8056da212c10368466022d0917820022f3c0bd412540929249301036884b056da47786a3419c919cc4936249a8ce603408480023be23be1adc18822490895a022d0477c23c4490919cc06a106bb02b6d0b44323a120c868124170400448322eed1abe86b146b32339819d60cef067d8341819dc12000477a11e1116e09174465022e840dc1b410da286c403630373c1bac426e0c722d2e14be09cb4348a1a4919cc067406b7035d80d60478a191e8bcf1777058915fd0bcf062b0485464fc1b40453421fc24b4297c0c4089cb46b723398348c16403114272d09b426aa241247c60c6c327e08cc245e18de323a19f68cfe43402339819d60cef035f01ae01af647da120c895a025609178340a341d19cc0cef06b7035d80d80062046472323d18d60659193f0cfb48c6a1a0123be8cef05e7835ec647c22dc23c419c919dc8ce60677835b81aec0d660647a2eed179e188219fc8ceb035c0620862b0c9f8483233ec1aec08ef4647a256818b4091745dda341919d61ac6174e907e461b91818673033ac0d7c06b820e30ba742b50216d0bf82c6e174e85f0237305ae056f21a851a8e8ce6033b0357c1af40bbb462d0c8f82f90cc685d3a2a692364861c058da17f84ebc1005174e864c42f324698195e919642950157009ac0416442b84e88200a30e816368cd64216016a056b426180984295e185e04c209c1040046750346820d2206e099c287a19d61af20c988b7b0330858185d3a2ad80ae8857248c3017e42f342eed19cc357e14be327e0c40910e0d790c6f17770c57191f0ba742ba215c917b40b0f15ff0bfa19ad0c8e426a2346d0cec35ea22f035de19cc35da1aec8ce61a5f06740d550618198d0ab605670572868d09a786d3243f90d920b7b07158ba68200a45690b7c10b345d32363c0e288e2b46c701b640d8c06c906df8369812768460020b210b8113e842a090304014483a4541085c0430020b2363922600d8f06dd04968483a450c209605d24240a389d1c5686c40364836dc1b4c04964253089f8483a1931226e049646dba1b790d880d96071381ca8174c8b7b2219090742548253c113e848143692363c36cc19311b0e8d8e43620363c1c4e0728086790b388190120913ce04fe118f084f08a5064c46dba1b790d880d96037c0389c0e540a9a45d32174916f6436e0adc86b846758d46842782e3c4ab42eed0c24311a0892114a1a348ceb0d71103d092d0b8e195f09074326236e80df40e2a0394042cd092c85d242550172015348662195f0907432621b411b4c86c40364836dc1c9c0e2b024b232bd0b90174a0d488cef0d1d090743262333c217432be14d432be0d8c383a120e864c486902e990ba48b7b086d012591b6e86de4362036580df0072a054d219a8657c241d0c9885c80255032bd15348e4e436206f88863090786c78e2a8866090782e922dec0b9032be0da40dba071501145092c84a90ba50e274715a1c590d8806c906cb036dc1b4c0df7024b2114509502a6a1c9c872a4362036580da006de08538451871501ca0201a2e9a174e87180725017990c9485f8192f04e9437521b10376412a424b4241d0da40dba0808845184ffa1bc51bcc86c406c78373c1bae09ae137d04004483222ac103684f1427921090084c0c5e052d017b1202a897e1355104008320c46833a01a4827241799135c04e142f889be8358a33ac6bfc1530201a8b9f472721b10713c2e38186e2c6e0cb032be0ce4907720c70681482ea33980c184086174e8bda05ef8c97852f84e4882010678200240144834106026a42968144c14160d8c375a09b226aa131c269e1b0e105a0c42862243060336864fc19c919d48ce60675835b81afe415e0d028d074673033bc1adc06c008200327d19b4188a120c8fff03df091785c7849685c7816f824b4241d12bc04b0092d0daf436ca1b101b1e0e4e0715040342e9424190914327e19b40611188d066c0c450ce61aaf06741adf06c41b6f0bbb440da359919de33ba19cc0d76191d0639141d0937174d07280806902d8200a36380db20416446d84818369036e81c5408a642292241d0ba48ba642548127024b4299824b41b106c3c35b8310c28ac0c0c13520a4805100a81040146c701b6409028482446d8118820b427684e3c297c273436e808a48449092d04964223041684ed89b78800864c8200a36381bbe0de6020b2279c08c427ee103689174675233ac683433780ce032be

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17867 21962 == pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17867 21962 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 36, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 0 (by decide)), (sz.holeEC 5 (by decide))⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 18 (by decide))⟩⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scIncC 5 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 12 2 (by decide)), (sz.scPropC 12 3 (by decide))⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scIncC 14 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 14 4 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 3 (by decide)), (sz.scIncC 17 4 (by decide))⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), (sz.scIncC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106)) (b4 : f 4 = false) (b8 : f 8 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 16, 41, 65, 85, 87, 90, 99, 110, 113, 121, 123, 168, 193, 207, 212] := by
    by_contra hno
    have : (pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b42 b43 b45 b49 b55 b56 b60 b61 b84 b96 b103 b106
