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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42334217805837)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 43433863667727) (leaf 81605370651179753903570950)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 79724190736521))) (.fork (leaf 97316511015053) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))))) (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119309428007063)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579275)))))) (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))))) (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (leaf 59926403964965)) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131404458746027))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 106114751783085) (leaf 106114751783057)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))) (.fork (leaf 64324987412501) (.fork (leaf 64325524299813) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680295)) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575969)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125705)))))) (.fork (.fork (.fork (.fork (leaf 119310502109321) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 100344827885064449117683724) (leaf 121509793849485)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 121509793800333))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 100949364644899552838074382) (leaf 122609573945547)))) (.fork (.fork (leaf 131406606508239) (leaf 122609573945487)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62127843434573)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 114912858317001) (leaf 123709085573325)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 114912858284177))) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250521373594038632592) (.fork (leaf 64327135158341) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 47834326425623)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653)))) (.fork (.fork (leaf 141302345490649) (.fork (leaf 123709890961617) (leaf 141302345474265))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338227769512) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 70926084186193) (leaf 111225898279995991999184976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 151729562424653919393988822)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (leaf 4260127)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4227409) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4342097) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424073))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4555173))) (.fork (leaf 4407719) (.fork (leaf 4473255) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4538821) (.fork (leaf 4407751) (leaf 4473287)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4538831) (.fork (leaf 4489681) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4555261) (leaf 4407807))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))))) (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543928876) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 11677425710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))))) (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37716295688) (leaf 38387613732)) (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39595999320)))) (.fork (.fork (leaf 39730249820) (.fork (leaf 39998783592) (leaf 40133034092))) (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 5046879))))) (.fork (.fork (.fork (leaf 5128809) (leaf 5210739)) (.fork (leaf 5292669) (.fork (leaf 44162933309) (leaf 5472915)))) (.fork (.fork (leaf 5554845) (.fork (leaf 5636775) (leaf 46981849669))) (.fork (leaf 5817021) (.fork (leaf 5898951) (leaf 48458424905)))))) (.fork (.fork (.fork (.fork (leaf 5980881) (leaf 5997267)) (.fork (leaf 6062811) (.fork (leaf 6079197) (leaf 50471936591)))) (.fork (.fork (leaf 50606170703) (.fork (leaf 6243057) (leaf 51277341265))) (.fork (leaf 6259443) (.fork (leaf 6324987) (leaf 6341373))))) (.fork (.fork (.fork (leaf 6406917) (leaf 52619682389)) (.fork (leaf 6423303) (.fork (leaf 6349397) (leaf 53290852951)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6431319) (leaf 6587163))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d730ae587b443d120a290b148205413a63dc98fc98758c166535c98514820524b931d810a9887a22539321c904114c7262ce60bea90e4c5dac11d616730eb982fac13d61f930eb185c4a45930c290e9c4f326100216090411822f43b6a1d211864c760416620ad10f444bd2610021f3d055e89524529226490ec0874843b6a2f710b154952614e639498b398d922529336490b398302c40123f710fb84d9262ed608229324c89242b520ad11fb8823c2449328490b39830ac2dd624498eda828b42e2528498b048302c741120498400858243bba1fab0635859ac2ce61d730fb9877cc2c16177310048e6263ee208f118c4c7b443d1215311744c57443b013689842d8316c7513091b058d87cec2d763b209e44c338c3a592c898fd28d2263a720c4b0525859cc12e6176b0b75821ac51e137098f8987cf43bb93b09864685fd256131f3d0b518d4243f253d09842d859425a131fe105a44d4263f4a08230e9c85dac62131673062548426109a0a229f04c74e45c130ad90aac4d826641231f09304c2d8c3f253a09859887a2254131f630b894c8263be617f30405859cc3ae61f7305f5823ac3bd62df09004c58242b5209a90f444dfc618161e0b0b3987dcc2ed616eb040d8b7c6104635f18b8987c4c3ac629f1866987e4a63e31df31b188202c7ee21f730f9e877ac3e252af18f68823c265e30a730bb9859cc3ee6176b0b75859ac51e31f131878c777441e31f3d04114fdc62fe62f718eb98ddc611d6082293b8c5a8c3f253b718b04877cc2dd61f710f89856a42b461e890eee8582c3ae60c6a90b8c79745f821ec318184d9c62ce61d7305f5823ac638132718f2e82ad43b4209fd0ec64d1c63cba087d19d84e1c6175a17b50615878ac2ce60b730fd5857ac77631ddd15d8c568c3e2533b1853e858ca47631e5d0aca8a6c413861d8d05fe87ae253630c010f2e8264c167a2cb10fa98b4c4154a09d505ac82d043d4208b89658c30042b861d8d0b5982684115a16b49058c586414321ea49798c7d0c143208389398c20042ae6158b1998ccb043b01233185cc85e127a631d7304f54b4c613261ded06198303272631e5d0b6a825d414ea2c31067e82cf26c631ddd1318c59cc3f553a318fd287e4a546308231918cb84413d522318fb18777278631ea30f894b0c63cba0975053a856f43e1a1ff49818c57f42d6520318b89825643b160b730af549f4647a21eea9de8c59cc2dd52bd18b758cf462ce61f4a91e8c25cc15553dd18461858ca5ba316d50b9a829d24ba3158b0f2c4e7462cb62fe1064d877b47da31d470b2e4bb4618022b5105f68e6842cba1f1b04a38751c2e360cdb058d8326c3fb6165b0ee4820c416820ba10fc882a8418112b5186008782442a20ba1043082d042e3621910f8d8576c169121518f048e14474820a5d06048791c3a8e091b064d87b6c2cb6345185a48914616521f909c28c782413263d9105a487b6c17b6091b0b4d8791c154e33918b2e877b44c213d918f04832a43e521f911cc8c302414b631918f8d8336a432309930f0d85c6c12361f1b0f238229c7cc239a09148ca60414121e7905fc878c249231f2105284e24613261edb05ed8246c2d3608fb0f2382a9c2b2a165d052e877b476c13d1185da8b44611d61d730b15494463e4239118f8e85aa252231ddd1888c290c2c4521118648829427c23158b1708c75cc11d536119bc082d224c23171d0fa94e8463c1209930aed82bec2a8e08a71cd082d2414ba0aa9044e856547fc30a330fa94bf863c120993042d8596c12360c9b0f6d85c9c3a8e0b490fa98227414b929e1849587dcc171521e18f048264c3e662ba10fa949b862aca1f529d70c2c6c2e0d2ae18f048264c52c2165d052e877b456c20b490f6d82f6c1236169b047d82a9c2b2a3b61855987d4a56c31e0904c98227415521f530aca85c9c123608fa94b0cb1843c1131618f8d8551a42c326610f044f98614ba1ded1b30c22743ea52661852d8576c2a8e0c5105a4832a414b92c618f238751c168e091b064d85a6c3db6165b0f7d82d2418a208a90aca4ae862e4e0aa7048d85a6c10b60bdb1e50831427343154704538c6866c02165c90d0c7974118e1527059e89a86152608fd0f494aa8619720abb1150c246c13753ca1865482d2259431e09052d8576c62020c509450c7fe418f6167b048d87c6c3e761ebb1d90c5d642fb12b218400858243aa21d81063c829e412420b210bd185694137a35010bf4855626c43204112608588a744309730525824e264430b3d0bac8f08618720c7d0bec4d08618d624218eb987faa704309951b0087e74404317271fe0c246c3c8d2fc18b8e87b0c3b1927c1846987d4a77830a731ee08e30267830c0b1ba08f7062ce6098318404d7063cba15bd0fde87a4a53831fa5049c4c70640823cc090e0c2004680216089760c230412b136c18ad2859141a093ac1858d85aea55830cd90aac4cb062e321e589160c786c16813cc186118288c130624c18ad987e4a71830a730ab9859cc3ae6176b0ff58f5026e830c0b0f05859cc3ee6176b040d8f50640821f930ad98288a4a8316090fff82fbc3d1131418f8e82d2242831f1d05f682d225c831e090bd4821a416913a418fad8336c12361f1b0b938551c68833601052e491062c120a890fc94a1062b660c430b114810613660a229fc0c59cc3d552f8184b987daa6f03091b0f6d49e063bba3b818ec0859ac3ee6177291c0c59cc2dd6171296c0c338c2e0935818f64859724b0308a71b008da0253030c010b8d8336c16821db106044da0614b615db0aa38aa062ca20a510f04829742cba0ca904e482d227103166505a44a20612361e1a9840c5dac184520818ea282c0c12b12f0184928211410292701860085c6c19b60c090504876c45a030a3105a04d4062b721e389280c7e94167139018aed8a40614a23101864882d2242030b49058882d025c031db90f6c4d806600209929300c30042e361fbb0b3d82d043cf20a310efc4d0063b021e890ab9875cc2c1530018bd9821cc3ea5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ad5921c823c265ab24390fb848b563ae63f549e6ac31ec14f6091b058d87b6c2e4e0cfb172089ea27eab158b04ac4bd567f4a08149baac58242eca08c904788ce543be523558b048a9543e2616eb0ef5859cc3ee60c0b06258202c3d121f710bd2830a43c712a558b0482a8c40aa08f10ef9859cc18160c4b0f4485e9412712055866887a8c542a0a250bb287de47b2a33958b3988e56189609389ecac58243be60acb0bb587dc4164a3c950fc985fac103609730fb98292c3c161e39061487a22792b16090f048264c3c660823049c8210c2a860a4b05c7825cc7dd20a0b172087a2417920b4905f68765c3fc21dc90bed820ec1236169b0b938569c6c023a158b1987d4a542b24150fc987e94102a093918848272a482b160905f58206c2ce61f7304e58782c774937e58400858244dca16810eb082d841a2e1ddd164487eac18d616730eb985bac3fd62ee58f898db963d461f929372c20042c1237650bca8f5943b6a0c2b0f15859cc16e60c0b0ff987dc411e21ed11d044dd9610021d8105398cbc42ce609831b244f5962c120c9f1d228c3144f4a1ea31082859cc17d61f930fd28fe94102a08c90f128549411e20bf30ff9825cc16e6088b0ec58206412b13fa58ae5875cc2fe62af093d2c7a8c67493ba58f4485e94102933a58b048fa943f260beb040d859cc3ee61df30f058869674121f709f52c58243ffe1fa51092823c43be60bf30bf987fcc2ce609730eb982dcc1816178b062585b2c2b961f2b04758762c3d12081504118b8243a7209110526825642a8617790592484964c4a16730b758d89616c617129312c58241816178b062587a244f8a341904118a52411d60c290eb9874e42b161559046c825624f8b160918e2820542b961d730bf98562c3ee20c290e9c8ab0412b131c58b0487ffc3ef22e090e9c830a412221f7105f985fcc12e61d730b6587cac164a154305264c3162c121f130b75827ac3bd621790b39875cc3ee60c0b0bc58312c2b9608eb040587dc43da21e890bd2830a4102a3e0904114e916588a2a458f898c91613d622458eb9823ac14452c458b0487a8c7e0a33850b39877cc2ed61f71102087e4c10361f730f058e822670b160906058312c17d61e890fc985e9440821f6b0475833ac12e61d7305b985b2c2fe6158b0ee587dc411e20815061487de43a720959046c82c927e0b16091082859cc17d61f930fd28810411d60ceb0eb982dcc2fe61dcb047882324102921058ef98abc27c0b08011de0876026c0b154d048f49816169a0ba69d02c25742aba1d5d05ae85d746d7231f1197887dc43e6208010b048fde43b012ff98fc98310c104527f98f0d85c6c12361f1b0f238229c68812df98aac8d4026bf31f35053a497e63e2609bd0f75825cc3cd521f99760823c27df31fff05a68753410bd26f98fff85f9c199a1e16997ccc50418b922f98f9e8590c4fd12cf98b3989e6269f30c4d05218e3e62f6a2d110b114c3e612e61d2a907cca7843b693f798eb082d84591233790b398ade62dd62bb099bcc2fac56121f930f898310c5461257997948d22272f334210fc94a5e618961d3898bcc59cc2ed521798b75877ac2ce61f7306058202c61712a7984008cee4198223390b39829cc18961fab0ec0877743d3227b91d14882e47a7127b98b0485714178a093899dcc58245d7215c505e2832245d3216730bb585bac421223990b894bae6717220489b5cc20042c121e8104a885544151217b7053b898a269731673060588022717337f119048c2e6401208f0905cc5bac13d616730eb9888a46ee13b398f898ace664621622999cc59cc467316eb1e9cc27343e252d398b8985df42dd6167304b54a4e62cca2bd8989cc300473421f1b0b8d82d0417c21651042d8596c12360c9b0b938751c634124398ff982dcc3b160958981cc346c40730b1b05ad4ff6614a2165106488b4224fb31f1105a04ef662e360b4095ecc7824131208711d344f7662ce61e8a96ecc7cc43ee135d98ef4825624bb32a591c4c823947eb2285904b9821ac3bba28d90eda855f416fa1fd50b8985bac69b31673126cc33cc18963ca8946cc78ac16e615eb15044fd66100231590eda830ac3c56167305b98312c3f561ff30eee87dc43d3216210a9c4c566100216350e90877743ee21fab1d2cc59cc3be52a5999cc82394104608eb0eb985fcc2c5609eb1fcc4a16617e60a2b0f758fe6648921f7097ccc25cc1316095893ccc7a2c12b13b998f8985af412b133999ca48ba62473308010fb1877746912086b04b982bcc14960d111f4cc788412712e9986798312c3f561ddd0e9c824e43d321d7d068885c4c646221089c4ccd4642ce60c4b0fd58f4643bba1db5049c878ac3afa0b730af585c4a7a331ddd05be824e26a330801061585dac2dd621090b8987c4c3e7a1db50abe8777410d6097305798d22412420d109a0cc7e941046176b0675859cc16e60c0b0ee58dfa64012081493f4c7c4c2ab216eb19f4c59cc2f1523e98ee48316c5bd30b1b0fed4d7a613461f9292f4c246c10b539e98fff82aac3b5621e98af6877327dd309930f6d82f6c1236169b0b5382a9c6c021f530ef6858ca69d31e090b288216c18b6091b058d87b6c2e0e0b4905f68303276d33ae1062d4ada616620b7099b4c782410f208110b288216c18b6091b058d87b6c3fb63aa905a44b9a672920c0a9b34c208c4cd332310f894e9a618021e091bd48246c10b61651052882f8419221f1105a482d042bb61f1b0b8d4dea643521e0893d4cd8042b293ba9849587dcc1716095891d4c7ffc135617ab0fb5884243c3a1e2c94d4c59cc63531e8b052c486a63db60c3b05a48daa63e3a0c910b544eaa617da1dc89554c57ac16e61d8b052c4f2a62c121539049c878a41a2138a9979485bac2ce60c4b0f8c854e25e5317130f89875f43ac6153906258292c2ce609731b2485fac53e139298539855cc2ce61d730b758d9243fd635f09314cd8242ee13a299bf88c824645320090fb8488a618160beb0b0d88024641208f11af88582413d6) (ReplayFast.packedGroup 6 0x3dd91681c792c3e960c7906824e40e19ae1fb905974c40e3eae1fb90a974f80e3cae1fb906174d80e4bfa08009301cc4243d153a038b1887722540708f10f688a5f244071df313188cbf258071fab173e8900e2ce621049c01c2c843b0128039b2e8762a600717e311984800e3cba16b50bf1833f4192527fd8f2e879b42cba0a5d18ce8f7f63e060883059e4d7f63d860b3c92fec29cc475a1d8094fec582465fa26bd06058582c2ce61d730f45855cc71f932fd8ef987fcc2ce60b730539893f63b1638fd8f2c8a3f610021f1919608fdf6595a1ddc97bec5f8c1679377d840087ffc3e6215710ec085d543b6a0c2d1abec77342f9a0ad30af64a5f63ee208f10598899727cfb0a03181e4b9f62c121fab0635859cc3ae61df30b0589af278fb1fab0635859cc3ae6176b0ff588104481a36209fdeccb0412b237bd8b74876024f7b0c0b0ff988692577b233d1dae85ed4176a1623045e8ccf24b7b0cbd0eee4e6f62b2a08fb0b7d8246c19362f1d0b2d859424d7b1e89100482cc43ee132bd851a87602457b08010bda82ed44e7a1755051a8ee02517b17550ec04c2f62ce60b730fd5878ac4e79373d8f2685e7a4e7b17b505da82d54667b0c350eee48cf63c060c030eee4b4f64a7a1d569a9ec298c2c65253d84aa8e5742f6a3b5d109ecc72418553e3d8b398302a5c7b091d06384d8f662f20c0a931ec246c3c8e383c951ec264c3c36171b048d87c6c2d4e08a71d0a4e0f6123a085c941ecc534100d303d848187772407b15310fb84ff763e3608a697eec264c7342165d0f8d8791c4342091b05318b7762e4e1f529aeec55b43cda09f69ceec5c7418b929dd845387d4c2a8e2b4c9f6ec5d6c2af60c710bc249b7657ea08230f8c85dac2ce63cdd862582fac4a021f92926ec5fb44c2138dd8f048264c16920ca9044e87e443ea61ded0b084ed76136624c095aec2fac3fd616730eb987a2c4e6216e904ac4e576189a1543152e4c576481a082290aec54c43b013e5d854985a142ff1365d85b987fca4cbb1f310ae88870254bb09551c7c4c9763cda3f9c912ec20d43b013c5d85a48224414a1345d8b288eda42fe9385d8fc98250c3d463a34902ec7f842fe93f9d92c08be7614ea379d8f8d8281a4f3b08fb0b7d87bec12360c9b0b4d87b6c2cb60b4715404e6765b9a0a2e94cecce4414b9319d84c987a4c2d2617d30f9987d4a4d3b09430b114ea7613260a510b548596c113a0c9b0fa985bec114a1594944ec27ac2e25309d85048c6444b013f1d983682d025e3b0c010f048786c3db62b1d85a0857841691231d8f88829427a3b1f99055a876826a3b1e090aed858ec523b391105a44c47618021e090b288216c18b6165b048d82c6c19361e1b0f6d830ec2e4e1fdb0b7d8751c168236011df682d242cca09b11b544efb63c12099304188e7b42b9217ed0aca879943ea539ed84c98772418ba16a513084fbb62c3209d506104dbb62b461ddc9376c5fb43ea53aed8aa18313412aa16231f02823ac146a1d730b15856d251db1e0904488299416921f250aca4ddb615220c2e93b6c20042f2a08550e8f8333c3c5a1543062687aac62f2162294b6c2fb47341316d8600878242e4e08a705538246c3e36169b0fad85c6c17b60b4105a4828c413621ff09436c7c7414b9306d8f048786c2e36091b0f8d8216c72013bad8ef687d4a575b3a4106044ceb6735a080091d6c200418961fab0eee8560c735b3e990e9c4a6b61306082298d6c58343f1a15749f56c20046e5a2bb10b75857ac2ce60b7305398762c595b35d90ec04d2b62b4617cc9256c7ffc2e2616eb0b3987aac17561e1d0e964dcb62b461f130af582dcc3b1632c09196c55342ddd3d2d840087dc411e21f3117444e4b63bd61f7304054c4b67a2216229096c29343ae61f2a9716cfe042dd5362d85a08786c12361d9b0f304c8b619361d469116c7ffc11d60aeb0eb987dcc2c5608ab10164c0b617da39d09016c76d414993fcd860085c9c114e091b0f8d8216c2e3616511ee6c2f8416812dcd840085824549a08e510a68f3342d021d6105b08345c52f216730b75895e2659b165d101087d4a799b200906058782c2ce61f730bb585bac103617130f898208c13063b4d866989822569b171d052e4cd363c1209930b328799416921f5305ed85a6c154d314d848d85c9a429b08010ab4875a42cce20091d108282a549b08011226824043e02175d066e88ed2489b208d154689634561a15830fae8208c74ea176b0475859cc3ae617f30fb8823c415a2327492c6c20042c121d6105b08345c2c020b011d0288ed454622f289546c20042c12098315868758416c2160105808e814715223b49046c2004172a0d01044082d7411ba37e49586c20046c121f7104788803415a23a751c94876042a421d210b108b4e43ac6380d1082859cc189615390bc582fac2ab2240d84a187e4a701b082304758c0363ae627309006c95d47bea3bf497fac7764104627f597c08212a77eb2a750b044afd63bba082318bc87eaa7beb22f9137a8274c15b22e090bc5859cc159616eb059287de43e2526f58b048905466ea1673060585e2c18961fab0b0d87a242ab21ddd0bd2830a42c520943059c87e4c3afa0b3299bac272c2dd608150f8987e9453e1257584008c9d42ce616eb0ae88e9d472522f290b108760274eb28751bb24a9d65cd23a08993ac582418160c4b0f4485e94459124758400826046d712875840087c04110233b504c18208c11d61d730bf98b762676b360916ec48ed610021fff1c1a82e54596a37650ab4875a412ce1dd7064785e3c109e0a4f0b278753c46aa37551f9a4b2d610020a81068b877746c121fab199c823c27e6b08010fff8dd942ad21d690eeb85e3c109e0a4f0ea788d545eaa1fa50f68885e411e21f130ef98d8d62ce60beb1b724e8d63e2616eb0f75859cc12e60beb050d8574c3f253835840087ffc6fca09690ab4875a42cce09670eeb8323c2f1e084f05278593c3a9e23551baa8bd543f4a2cf905f587e4c3d461f131d6ac7b4442f1))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f111fe64cc6e18120a090ecb8b46e18020a510b2882a843b820b40988dc2d2417921ead13954b86e73562a1a9b0dc251413460925067c4a86e6836096d0ac78213469b221aa9a0dc582441d63ceb0f4485d2474221f1b066d83024141209310668887ac3f2629c106258592c2ce61d730ea58332c55d521eb85f585fac2ce609730ea58232c55d736c10b8789c047b553ceb85058782c12e61f7305258206c61d729c10fc9483ae7f560d0f1db5830c4613a1d969db5c782474221f1b0b8d8336c4e02212b060485c3c169209310b22856943db62e6306828246c144a17250f5187d2c3c8e0a0f0b398597412860c1b06768574a7f57094504d18249419f20b4b04b987bac3d5a1f129ed5c343c128a1e25047c496ae102216509cd5c5e94472a167310d5c7a2c6d553eab8b2d8c8b42cb936ab8ea2829624d570c0105a6829442ca21f110af082d0259570bad0ac74d2ae1446176b0475859cc3ae60c4b0ac5824e43eca0a589395cd8042e4e08a7048d87c6c3eb6171b1c95884ac57e5392b8536825b4173a25ca9095c300418120a090f588b4024c57170f10798338c57a21f049115c83cc19c63d830b754d0ae14461d451c15c23ac5f961d7305b18a2727f9734210eee4bf2e2ed608eb0b39875cc17d609eb177248f2e2e4a0b589ee5c23ac3ae6162b115e4972e3d660873048a87c54152a1e950bd987674133a277314a58300413260ad704ab82e5c11ae1f530f938229c16361f1b051d85c6c16821eb10b4885aa266972f730b8987c4c3ec615a312a5c777472972a4b0fd54a52e18020b810fc0821042e8208d705818795c44952a4b8b39830ac4579224b962582ee467152c4b84c98599c3a9e2bf30fa98f3542e4e08a7048d87c6c3eb617c70fdd8b3ca67170cd704c982b5c3ea63cd50b9387c9c114e091b058d87c6c3eb617c704bd8289c3f762cf30b3c8ffcc611629ad0ab7823ac7a6220f29845c7a5c174e3f0b8aab8bc2e10021fff052b8215c18ae09450671883cc2dd609eb0af5859cc3ae60b73053987d2c3d560bab0fd582fac11d61e2b0ec082ac4146a1d2d15de821343c3a0ba5044c822127fe71e5d04d887614130a1dfd0ff14afce1002160904b482da413ae088f06878251417461f130b7587bac2ce60973060582d2c3d120bd10b7c48bce2dd6367104f54b3ce14620bf104d8879e44c0236230bfc483ce2c8a0ce30b894bdce2dd630bd0af549dce18021e0904c988acc636617411b3987d4c2e4e091b042d87d6c14a2165105948e18a6ce71e5d04c98760c2f061f83058b87edc2c9e081f054f87f7c14be0d031ad98573c3b7223b31d7682d7a77670a510b5c8cece4542085a91d9c2f84101a3b690b284d6ce66c61de1062d8eb04187131b38f2e8dacc3c7a093d16994dace13261f530b938246c10b621109159c79741326153d0e9e8788c2e460ca30ea98325c2cee1d4f0b0f8567c2fbe0c3d0f2f8340c6c662d3386488d4ce18020a51042d8246c3c360c3b05a087ac42d513633860082e042e820bb905e18db4c179e33d31d7687d7c17c21651042d8246c2ff61f070ee385ad43b860c910ec64cf4e11220a51042d8246c18760b3b0f9d826ec2d520b5904d883164117136d38400858243eb233630ef08216c18b60a5b048d82c6c3e360c3b0f9d87a6c2d760a7b066d8de4c112216a904d882bc42ede17f90b228338c3f5e171305d185bac3dd615eb0b39825cc16e60a73060582d2c3c561d810f44828d43c4a0bd10f7c833a418421e550eda4de4e2e5e1759158982fc42ff209b10fd782514412535939ae08964e12c621a09cc9c782474221f1b066d830243e521729052e85654168e169b0f7d48a4e2df60c9b0b2d4b24e2e5215949a49c797412ea37130ade82cf261271f29052e4824e2ede1db3058c8da8a6e271e5d053a833f412e92b1390b183002662715eb0f8948c4e725232f09e89c30043c120bc3140982f043f820a090fad8236c12360b1b0f6d87cec3fb616bb0ae382d242eb21dc905f68330c187128138600878245bc60b490f6d8776c12360c9b0fad82aec1976286305044b78e18220831050487d6c751208da98f1c78242e4e0aa7048d85a6c3eb617db05ed82d24182208310ee487674141124e38f048786c2e36091b0f8d87d6c3c8e15db050488e0c2cb92b63863e8330a66c71de10b2848d8e141231911cd04b58e3eb60cdb1d208246c3e36172716214858e3b821fc10bec4b98e13261edb04ed8246c163608fb0f2385dec2b2a0a5d055982d9270c71dc105f84a18e3b823b209831cb7a43b9120638f048786c2e36091b0f8d8216c2bb616510bf082d227b471e0904c985c6c4ff21f1b068e8576c114e39a1137682d226d471e590f458562c3b162f230b39875cc16e61fa505f5823ac2bd61f930f898fc8e19a608229791c7a2c2ce6178b062585564127133238ed98338c6a453d238ecb821e4141d35238b8985bac2ce61e4b0fa5831e416093e2385d3821e43acd36238b0c8598a4c47178b06258b7e254470b77043c8565a444708010b04855443aa217b7053b8a08e4d060d049811c295c10f21f4e9fe1c5824138a1db3040a49f0e3c12171b0f8d8576c114e224305a44b70e11620ce30fb88e4b42e2529c38fb9877aa63871f5b066d85b6c12361f1b0b4d85d1c2e4e1547059389ff2798715430aec4b30e174a1f929a61c201c140e1607048d87c6c193617470b938551c3a4e27fc9da1c74c43b4a0d0499a1c302c2c1616730eb987a2c18d63e7d04ac4a50e128609d898a1c25cc2d1521438f2e82a6c5b06169b044187c0c198e0b3c9921c302c3d11224384c989fe4588724dd1cd04d10e1632268304588341250871e190efc4c10e3c121e1b0b8d8246c3e361f5b0aed8e684141223838f6482d227b0733d105824b60e3c36171b13fc8246c3e361e2704538c67473412e838acb87ee42eed26838fa58232c2ce609730f45821ac7cfa1e589a41c20042e621d310ec08870414e615a912014bc0e14e615730b39875cc3be6160b191448c0e3cb2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17130ba28343c521f2e5b13044c43e2c120993147b82ee414b21e8b0ac58762c2ce61d7305b98302c17d62cf70ae5823ac2bd620090f4487e4c3e261e33043282a8c102a082305128210c2b2a08fb067d8246c163617270f5387d4c6def17ed0b1949bde59ee0a650b3985c3c2dd63cf78bb185c4a59ef36571c2b8783a49ef084304114e3de64ae0b8e947bc2ee46e6d30f78b048302c3e963b430f444ddde1772257693bbc264c15f608a71a0b8565246ef1fbb0abd859e42b093577847d856524aef20b71b3b8b9dc2eca30470bc68feda5cef2907153b4d9de5cb60d0f0ba28db6a54ef1f9318d4859cc18162009143b854cc55521712943bc20542b961d731acb4fede2c121e0918d4859cc181638571a7d8783c2e1e17450687829643c4a162504c58562c3d1209730eb982f243ad608eb05a487b6c2bb6091b0f8d8208c10b6171b106b8750a416f33370f078acdc6e6f2aa91e1849cde3ea61d650aca4acde53523856999bcd75c646e303705128d8942c121e090b75885e42ce608c906058d95c3d1238db0aca4a8de6c2208fa991bc7e4c17d6081b0b3987dcc3be61e0b10048d55a606f29a9060588024555217130a99820542b963fa50eb985fcc50921f709aebce75c2da631da9cebcbb5c40120c0b0b3985bac78612ed78b0487a8c3e2616eb04f5877ac42f216730eb987dcc3da20c0b0ae58202c7cad20d78600831343b2e158f05488314414a216c10bd082d027aaf09d30b698ece26aaf160910828869272af153314abcc9142e25315798a08297242af1e330fa94f95e3d1235c90fb84d95e134a0a651a7d85c3a54af205706004c95e60ae15430e928588c2ed616731c2bc312c17d630ea982bc550c6f2d20578528859442e223dcc9bcbc588c4fea09d89dcbc58242dd621790b3985b4464852d9796e68783a6b2f158b052c4965e3e223dcc9ccbc2594112215951149829427d2f0c0b0f05859cc3ee616eb040d8ca5e3e2617130f5189822592f08150b89854cc18c938978b5987d4a512f1edb05ed8246c2d361e4705538ec5a4e2f097305f94ec5e533a0992958bcc39c482e0bb9182385e3478ce25178ecb8e45e7a461fb90f07829643d16098b0b39825cc18960beb04258a7043f261d2514a14d05e154a1f52920bc2ee45fce3046940bc5dac2dd61623066987c4a5fcf0c010f0485e34788e274705a08786c2e36091b0f8d8791c2bb608a705a48d80450da099304b685bc42b1e0c4d0ecb82e3c3e3a0c91062e8d4743bda1d650fa94c39e18021e0904c48b19c3e2a1e951b0085c9c114e091b0f8d87d6c2e3631671e2389d1c1681316786008e4ec173a2a7b05f88a0ec168231e30507876e478cf2c7b1b4d4b19e754e09b91ad38c11c2f1a23a704b68563c109a1d9710d587ee42ce624d90f0748e9e1326304316b18e4ea6b4f0c01182385e34788e274705a089f0c12da09f114538563a754f38270f07856e46d36312704b6827c42b1e30471453c30042f1a3c4713a38313416821d9705c78786c2e361fe105f68246c3e3617db0f238229c73d9312786008264c608e178d1e2389d1c1682171b1da389fe43e360ab31a13c229c484f26ed1cd04e09e568e35c71b3d8a9ec17e20cdb0f8d82bec2b2a0ca50507876e47cb6178d163d4d71e18020bb91c63825b42b1e30470bc68f11c4e8e0c4d05a08765c171e1e1b054887f841236085b06284e31e608e0c010bc68f11c4e8e0b411b3d8ed1a4e8f0ba10ecb4ed1e5c8e1e0895a3c30043c120931141d8fe1c2de20bb9182385e34588e3c4705a08b91e3c36171b048d87c6c11f639a11123c57242b293c4784308765a588f09a5053285c3c1a0a29a90fa54c11e14b2204791228562a7f0f2a8705788d9ec430e342b0edc8283c3b2e0ca50bf085654737a0cfb0ace8c18a630f1fdb0ee44861e2f1a2c7b0ecb876e4737a0ca505074aa1e620e3c870bc68ccea790f28870edc8283c194a367b0aca4a21e3c1209931a038343c5cb63a070aca85b242d4a0a090fad8246c2e4e1f530f1987e4c520f29a905f54c41e11f60afb048d87c6c3c360cdb1c9d4e81e134a0a650b878d3ec780f16730bb58288a680f0993061887c9414121f5b046d8336c12360b1b0f8d85c9c3d4e0afb0aca8d7ec2aca27c09afdc264c2b2a09a50ab2829943ea6170f0bf68d3ec2ce6176b0b758588c3e2608430551858ca69f71f4b05f582c1451f717630fc94c3ee10621dc90b708284418220b8f0507858945c02154304258be042c45357b8671883cc2dd616730fa582fac59860b04973dc2d343b2d367b84d2829944456170e953dc334418620d0f04a28ee6a58f71e0919ad87ab46676096d192d8563c189a1d9705c782a4414a2085b062d8596c12360b1b064d8786c3db60c3b0f9d826ec2ff61f070ba385c9c3b4e1fdb0b8385bec3a8e20bb05a4875143fc20bed17cd8e7b241770bc904b287c7457e63a9d1a9982f844761333b9e9d8bd6c5c753d3b8f04826246086303b1c9dc300418120a09141d820c416812e3b86008e8443e36171b066d830241412283b05a0828c41a1e0945186d4a0ee3b62235a981dc336c3e3625810ecb4bf6e1802099305368f68c16820831050488d8c3eb63a410bf68246c1a3a2ddc98edcaaa43e2521db855a85e643d221da09b6dc5c3c4db72aa910794eb6e3c120a5b0aed8f17245b70c010b8d8336c16820a3105f84e36e11f60bc91b084c36e74221f1b066d8c56a5eb71e091b0082a9c2d360bdb188d4cd6e3d5a342a91adc5c3c2c8a355a96adc5c942b29355b8498876c44c55395b8aca822943ea5315b85048334477353e5b9c158288a5cb709a31b0d88e6c3e253a5b9de8883ca54b7171d0b594c96e6c021727045382a9c12361f1b0b4d8216c2e360bdb1ccd8765a5f370cd106188343c77370ba30f8985be447371eeb04b982d2a5b370c010f5082a843d71399b86008782414a216510b88822445639369b8f078d2ac2f1a2e1b1b0085c9c114e091b0f8d8216c3eb6171b198d825b42b1e0c4d0ecb82e3c14a2) (ReplayFast.packedGroup 6 0x41218f2385972fc431609050699f042eee17670feb940843f2636250b75827ac3bd616730eb987dcc181615cb04058802417465821040a878943d121dd115b4560862c12176505d282194c601502185f587fac2ce61d730b75831ac9f831f130b898768c446167c186008797413260a9105288216c18b60a5b0b2d8246c16361f1b064d87b6c13761e070f8385c9c3b4e1ea705c385bec3a8e36013760907063ea67f410b2a9c102dd8308010f0491104ba820c5d0b2e82c0418ce0c1d0f8e82474169216a50aca8269414ca0ce70458883cc19c616eb0b3987d2c3f961eab0442874b416fa1d350f5a82db2fe831e0904c987d4c2e3a15650ae19c10418ba254f0aca87ae442e2438115df875d43d0a15c91d3457506100216090f049110418ba0c1d0f8e82d242e9216a50aca8269414ca66410aa8875442c6e20f3067185bacac8333d10b825990684821da30f8985bac2ce60beb0b0d87e4c16c60b32a120d01042ce6176b0b758208c3e26084305519810288831e0904c985fb41466399705a45c1062e3a15c30ac6581062d4a36f6a020c582413260c0b0fd582fac2c361e890eee87e4c10ca1e330eb182ccc3ea60c1d0bf68317287030c010f2e87da411d2090f05488294467660ab8a2c0c283414997981852d8eb6cd3031fe10b28526062c121ed90f7c85f443e9209e0bf40c57a412b15e81840088c4cf1023a1f394092a042dae32c11040827a43b014a81923a8b732e50308010b048758416c26b010b3985bac3e261da317948777459123978bc40c249413461f130b7587bac2bd6167304b982dcc3f560b4b0ec59880471fa2dcd063351c063bba1f190f2c56c0615da15d2b580c312c17d61f930fd2874e2c6030a790f4485b4415f15d018fd582fac4b5d4d018b0487ffc2dd609eb0b39875cc19e6178b062587eac17d6161b0f95823ac3bba1f9305118208c3f4a1d6305268550c1666155914bc8ceb412520d10b100c20042c1209510ea882be2d8031f1311cd82be2e8031fff0ed187c4c2dd609eb0b39875cc17d61f2b047587e4c40820a4d05218208a6fff1d4711ff8326c3e2233ff8b2d8294247ff1e470ea38246c1936165b05288594419222f1c90ffc7b247d561650977fc25144afd36ff8400825a42ad21d6905b48599c13ae1f011e334d3fe3ac61f92927fc27ac3ae6170b0ae58ecfa41ff1651188e8216c3b621f11048d8266c7a39337f8ba38246c2d8d3d7f860082f843fc23f1c92bfc260c18be1db3068182e8c6cd13e7f857187e4a5cff25bd04114d9fe1802309d12c087c6c53020b810ee08c47258ff1e090b938229c154e091b0f8d85a6c10b6171b05ed89efe14a226ab18804aefe152209931e5f82944123a085b0b2d8246c19361f070b938769c3a8e1d8d1b0087d4c14ba0b2d0ab285aca797f099305488294410b6091b061385c9c3b4e0c131b0087d4c2aca2a5a9d9fc58243ffe15c50b84832243b523fc29a9fc58243b8a0a789c9fc58243ffe1e1d0414854a410292e3f84d187be26c7f1ea30be6498fe2c1217c91ae44a8fe3ffe0cf50af6488fe7e461f929e1fcb47c73be0c9f101f8c4bc17720ba317ef480fe177237df17efcb27c3e2537df92ef8d77c41e53bdf952b8316c73a20b1b05f687f84630d35df9b1a85baa4bbf17631e4f4e77e79be1f130af582dcc3b1622de976fc20042c1209510aa882dc255bf2f0106028b96a45bf0bb910404f37e1002160905dc8c17c12a215510ea885edc6cbe0c370ba2858dc1932395f05b88239474b61f4b1c4f85d8c2e09395f8ef98202c2ce61f731c4f877ac79ed365f84d18dc7c11f21ee505b8877cc101616730fb987eac17d61deb12d74c17e4d3e309f17cf4fe7e45aa08ea97cfcba7c433e319f19cf8cd0c4011339f84008b67c2a4232d496cfce67c2ce61e8b10404e67e1516244d0acc4c67e3afa203090cfc339c2e8a08e6974fc268c743e2080934fc3264613e3a5b1c4f85d8c40613c9f8b898b27e2bd60b730ec588202713f1fab05f58b63a613f29ad0475875cc2b1620809b8fc752c1696167304b987eac17d61eeb12d74b47e100216091ef7826043aa217b7100f82ee4483e27ef17578e87e3d161d8b0b3982dcc3f560beb0af5896ba483f0a590ac5875cc11d63f22900fc7c4c2bd60b730ec58baba4fdf38af052c8c63c3d1631c912204f7be10022e6f0b408345c4ede0bb9052c87a2c2b161d8b0b39875cc16e60beb0475857ac3e2617131f918a3ea49df0beb0ff5859cc3ae616eb063587c4c5d1e171293b7ce2bc17720a590f458762c2ce60b730f2587eac17d615eb053c8d63c5cb61f929737ca9bc17720a591f088a6b254df34af18d782ee414b21e8b0ec5859cc16e61e4b05f5857ac14f2290f0b894debe3c96094b0aa5859cc3ae60b730b7587fac14d625af9ac787e4a735f0a5d1fe087b6a635f08051f178b96c6af52eaf85dc829626d5f1e8b0ec5859cc16e60beb0af58f2be3e263f8f0b894d2be715e0bb9136d4e2be625e0bb9052c882be3d16158b0ec5859cc3ae60b730fd582fac11d615eb1697c7c4c2e263f230fc98758c61e1312f853785d14155d3e2f8b048e93c40122fcf0ebc855e43c4a1f130f4485bac3bd616730fb98792c10160a790e9882dc25f9f2ecf16e785d8c629e0ba50b3987d2c7b9f08b104424b73e14de0a790f258552c2ce60b730b75829ac6b1d2ecf9a67829e43c96094b0b39875cc2dd61feb1af487c4a699f160918a7859cc3e960beb0fc98268c3e261eeb04b982d2c3df216d10f44876943a620ce304424953e132617270ed38e25a629f1df30b7587c4c2e260b790f0282dc2749f0c0b0b058782c2ce61d730fb985bac1296081b0f8985c4c14f23f8f84d18a3ea5f1f3da3058e89fe24f1f160b0f05875cc3ee60c6b040d8b63e4ee21ddc9ac7c7c4c2e261da30eb187772631f0ba50bb188e0469f52e8f8ed18238c3bb9268f8400879a42ad21d6905b48599c13ae1e8f052785d746eee1749188782ee414b21e8b0ec5859cc16e60beb187b857ac2e1e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e110f2c59bc63d121da517805ebc63ec67190ad78d80c43cdd6af18bf685534734172f18f5a980c2a5e31f1b0b8d8b46a85e30993057d8551c114e15951db082172a9e308010bda82b0412b178f185188258ab1e30c010f0482d243ce2083105ad9018416817f7186008782415421eb10ed882d2418ae0ac90bc85edc63cba1f5b0b6d8246c2d36174705939acc286e31e5d0f0d82a6c1236169b0f138331cd661657184d89c1c28ae30c010f0482ec4d0e16971b83882d0292e3154d25385c5c62db66e710b4d87c0c164e1692af38c28cc10396e718f2e87d6c2db6091b0b4d85d1c164e0b3d044185a4a94e31e0918e19dcc2a4e31e5d0f0d82a6c1236169b0f138331c7bfa1692aa38c33344b0164718fa6896aa88e31527239887c0c2d25687185a0856c4e0e3083105a4541c62c120925178087e8c140a1da5057c82f443d1157b18400858243ffe09510aa882d442bae09b70edb87edc2cee7d31065b986c412da16d705a29c644932276b11c1585c4c2c461eeb11e89b4c2c3637ab133588d802fd63164504a2858dc4e020c36bb58c7d8c16c668d0b358c553458fe1e96bd58c288c2ed616730f5587eac3bba1f63049683074c6615cb18600854b4125a17d505be830743a660a5d1d20832142a8e0a090b1b87c6c140e29810410829d2de631e350a9653cc617620b40bb98c282473421ec91d0851cc63cba08c70a939acc6167a16930ede82a4aa6631f3505a058cc690a21e96a198c2474f2617d31aa989c642ba631e1d04965b4c63da60cd305e65d4c650061770aa98d78c4b2616531864287d943e0979319cd79a4c2b2630c3518965a4c63c12091d15d682ec42b622fdb05a45f8c6148a0d04af18dc8c41446176b0b3987aac17d66a310fc95e8c6cb4237ff1d8b5a8c615c64a31861a854b2e4631ed30669908c2c46315450b6b508c6144648310fb5570c6186a15b4b618d50c4d1a232451b12550c693225031066987b4c3e261eeb2418c25cc15560bcca818de6442c4560318f048264cc3a217c50fe2830942dce0c1f0aca876cc19f60b1b0b5d98f44e322439127c858f463a8a49913ce88210c3c8609430af78233c187208110b2b5e7462c4608eb0eb9827ac2e26157d18965874689a20d170ed99d344b5a216230475875cc13d61d451e1892642b5a31d4524c88564c19a628170f89859cc13d65cd185f5875cc11d63cc0ba68dc64487220b551c7c513468ea2169f3928563463c861f92b468d9a44c32148d184009b64471820a230bda82ed42ed608350b39876043f561f550eee51d46e4a21e8304c18560c3c9e17df0611876cc2ed608eb0b39875cc14e60c4b0ac5858ac13d62eff0ed785ed4176a08010fab82d34cca24e51049082c842a714e5184008760415822080b328c54bcfe4208a536308299441e6156eb928d09449f2152519bff85972c4a3172536305094687226c5136c882ed2d8a3080112a5858d4db2238c1145e85ed2f0a315a304de561463ea61e631ee852146169a37ff052e5414615c6177cb028c2004625a38f90b1a8a2f2df23333d05da53e4610021db30b118c4b471f2176b0b39829cc3f560c350eee87d5465794391845e9b6442f695d91861a82ed2db230c2b0b15859cc3ae60beb04758f502f32308eb0eb9827ac5411499190e48288ae3231ddd28c8cf01c3f5561918fc98a05c2ce61fab1c4f877743e263231142059a4617d61feb0b39875cc2ed616eb06358dc242c4562919b408c64418117c918e9487a22b9230b450b22823da992316830bfe5d246148654918aaa8e3e2c9230beb0ff5859cc3ae6176b06358a442e1231e593f409824619321ddca048c268413197f118f2e9cc4413256f118f048789cc6223610ab88c797413261e930549823f43e461f3305095cc462e461f23054958c463c121527059387c6c2d3615470b6d829743e520c08a288c30043c121e5d04c98e8443e36155b066d85cec104e15271ac98302414121eb10f94826c416521e31052e87f043c8e0947048d82c6c3e7609bb0b9385aec3ea608390bac92044152616930ede8258a902309930af185cccc0230c590f5c500463c120abb0b5d8246c16361edb046d833ec16922c93060456f866b020a08b5f0c7824159209c905048597462c20cdabef0c97a46f515de186008294466c60b410f1882a842fe145e18f2e8264c3ea6171d12a787b0c2b863220b0f0c216c2cb6091b064d87b6c3a8e3156bb70c7c6c2a4d56e1984982d22cdc32d1b060451b8616520b48bd70c2ad41386098cb570c7824159221feb970c58242b6a0c2b0b398302c3d560beb0f4487e4c19621ee30e965138613266ea113709b182d1c31e0904c98216c2cb6091b064d87b6c2e4e16fb139b82d22eec30c0105288cd8c4fb14761848d8216c5a355b618f8e8759496c33bad062e5cd865e620b3ca9b0c7824613a0c090b648b46cdac309930b2d8bf8419360a331f68515863c120993163f8dffc3ea6171d062e820742f0e1f87048d82c6c3db60c5b1480559863c361edb1080519862a8637970b1185af46c62176ab930c248c2a460b130ed98ace2f8c31db317e58588ad8c339970aca8e6f42df61711064d8cffaf0c315c30b5c561863cba0afd062c521863c8e28812c9054186148e7fa12030c2c6c1a357fa186238291c12360b1b042d8276c733567a18bde82fe28f431e090ef6859743c8e1d47048d8326c3db6165b05288594411222d08a6d0c258c152575a1842d8de04888165a18b9382a9c1236169b042d8791c17b62a80a8d0d06849f8161a19ac7906862c0608030eee57a865dbe16d6b750c5c9c114e0aa7048d87c6c2d36085b0b8d82f6c73354aa1af409748411a6092504d187c4c2dd61eeb0ef5859cc12e61f7305398302c1696080b31009fc842eee176710049d482fe430c010f2e8264c15220a51042d8596c12360c9b04dd8781c3e0e17270ed385bec3a8e360120e0574866f5e371f3f105348615d21d42ba90c200442f21f711dcb8274442b959218f238751c12360c9b0f6d8596c7335) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92f0f6785d5c2aca17e10bc887d4c3b9217390419830e2ca733245349c514e63fda1dc8bc9cc268c3b467348b49cc7c4c2e261da33d78544e63ffe17570b28829443e222f1cb71cce66c2ead4e398fff831342abe69810bab518e62c121e090fff8334410620c310f6482b24ad3209df0eef8785c3b6e084f05f787c7c2b5e094505d187c4c2dd61eeb04f5859cc12e61d7305398302c2f160c4b0f2587d2c2a560b2b0f5582eac3f560beb0b0d823cc10960b4b0555876ac3cd61d6b0ae587cac11d61e893b4c85e34acb21ddd04be82ee489b246d92f6cc24942c4a29c9151f8750c11ea1fcca36cc58243ffe0af9131f829e43b4a08e3040a822143f92082905be8c6b410460b332c688293289b308010600879743ffe0c4d0bab8594410b60c5b052d8596c12360b1b0f8d8326c3c361f3b0f0387c1c2e8e17270b5d85c1c3d4e0cdb14c085bec16820b3d0604825bc2b2a0a210f88824c413421da5047187604110a69a90b4c87b3c3ab2162505f492602acb3173d05dc8797413261fff3ecc8217caf3209250b1287e4c3d9e1e330bab8594410b60c5b052d8246c16361f1b0ba385c9c2bf61fc70f538281c167a1f530f318dc4c7ba20bd4abccc200418021fff0f7c87fa42fd21d810f6782884168220630bab5f6663ffe0c4d05aa821343f9a17570af68564c11a6092506218b8fc89c20af91c9f898fc3fd2092f053c8ac847911769985dc8288aad330801368c90c64128a67192e4c95464172a085505d190a663e2627d10be6572663ffe09230e9182c8c3b261f130f75827ac12e61d7305a582aac3b5608eb057c85f34179a16e50af687dd415ea1622b38cc260c17461f1304f5875cc11d61fc30bc69ab843ead43198bd7876bc155e5518b68cc200412d20b69153d55466fed248a90506920643c9a154d370c85794128a08af061b85abc11ce44d0b70cd506410ae15570eab82e8c12aa1f130b75857ac2ce60b730fd5878acb8621ddcbe0cc5824138a1dc5045782e8cd801541984ae8555c16aa3870bc0cd80c42f3e382b18885206618021e5d04c99ba2449c6165d1cd090cc42b2a0b410f238251c3e366049048d82c6c2eb61dfb05038231c104e162714c0830243e7609bb05bd8781c3e0e17270b5d85c1c3d4e4a09055082684b95252e92e7485cf4167a1e6317e082d943ea609c3055c8263416b23dd10eba54ba62bca16453f58821bcb5e15ce9aa7482b9c3c6e334b0b77553a63cba0bb92b5495ec4c0620bdd34d49ebc42fce0c1305ac9c2a2fed308010600858242f1a6e8912718597473426ae10aca82d043c8e09470ea387c6c134a6049048d82c6c19361dfb05038231c158e1ec704138589c53020c090f6d87cec13760b7b0f8385c9c3d4e165b049882ec43d420aa104d0991a4fee216450671883cc2dd616730fa585c143b8a1d5105dc901a2c8d31e5d0b9e82cf4b9520bc317e082d94102609c32648501a6174e16093fb88591419c620f30b75827ac2ce61d7306058792c3e961eab0fd582fac2b961e890b82822143bba0c7905be874b41052161d178087e4ad3531e5d1e108264c2eb21f390ab2826343ea61d751a3885d0c181956a98f2e8264c167a1e6304be8bf043bba1f530fd5981042ce608431b24572a63cba0993053a879d489920bbd05ea82d642eb215652c28522a6169a6ae0b854c30043cba0bc33ae49bc4474221f1b0b8d8556c19b60a07046387b1c14120c090498918a43f02083d0b1e938a4e5e25b0906418763c3a8a16eb04f5879d4e69216730eb985f542b263d570f5582eac2b96393f0e96538a6152666290afc878c2cc5339933244518a618021e093de494d84c0520b4920f882f2442561f290f18829742e821dc104a38fc2c16361d450b5d875ece6926849046987a92c05309930f6d82f6c1236169b0f2382a9c14ba165d0b8e8ff82f7931e0904c98e64c16921edb05ed8246c2d361e470553829742e3a6748bae4c30043c12098935f093224dd1224e30aca9812414120c090418830c43d926ae10b2e8e6843c8e09470f8d8246c16360a070463826ec16f61f070b5d983241682678904d082a84e5e215572264c797414ea1e7505de82cf45f821f7d3e245832618021e5d0bb482c3c2fb2160f05748811c410167498fa98234c3a8a7348ada4c5534169a1556a5a4c5d047e157349a4c89c642a6931e0904c493524169a0b96aea4c2a0c2d256d498f38830229a93554921249edc2aa931e09050483024106216c90f649f9243e3642492398585262f2e15430eab5f926180209930edd87dec15f6154721788565410ba0853068682434f8920b4121b89092612fa7190be24c30043b621ea1055c82d92e8930c010f0d8756c16821db13b0482d92d0930c01041087f0469260838b024c264c3eb60cdb1d208246c3e360ab30b938909acf130c010f048797413260a090604820c418621ec905a08597473421db10f2387c6c1236175b04138549c8e621edb04dd82dec2d2669090fbe9d82410a60b64b744c782415f61efb0f8d85a6c19b60b472df056a2618024c891d0887c6c2ab60cdb358482824b0120b810f18532263c1216c90ae488d8ac9131e0904c982d24de221edb1c4882a4c123617870f23859742fa6081cb784c2f5414e94f098f049efc43e3642f10f649bfc414115b098ea285c4ad6130c010f2e8264c2e360cdb04138549c8e620b41050482a4c17ba1fd33c785142613260afb045389cdad2131e5d308482a4c17ba0962b084c78248e627b710f8d828243d9242f0bb04c300414120c0922b8963c494120aa1055c5282618021ea10f38548263c121f1d0aa6829743c8e1547048d87c6c3e0e0cdb0ac682ca4181158098f04828242bf20a930f138246c80131e1b0f6d884ac16916ff1846d85b6c1636169b0fe382c9c9b417bf184138549c9b416bf186008782411f60cfb057d8246c16361f1b0f0d87b6c3f8e0cdb0a938282418120a933c7882d043d620b4906188258a83e30a09277883022bde3212b061882d229de31e0932b88a602ade3) (ReplayFast.packedGroup 6 0x91ea92add2443bb962558f2e82f74832a4ca5063185fb4f32a15952dca82a4cf6e247310f13830243e36091b0aed822ec3b761f7b0aa38269c10ba6041048685d0c16b27448adcad5e946b821633151e85a9c3d4e09a7048d82c6c3e361edb06138236c83e24fa505045e65619f60afb058d87c6c3d4e15271ae098102832b1e0904c98214cc21208b30f998565415f61efb0f8d85a6c19b60b47050487b2410b962958600878243cba099335f09ba2449c6159505a09812414120c09061887b2415421db105d88e6842cba1f1b0f238251c2a7608c704138589c12360b1b0f9d826ec16f616bb368a82f748e6208b305095b4563cba0993059e886841232259305e9828e410a60b593e2485bf4cf1161158600878243ffe09df0eef8785c3b6e084f05f787c7c177278150aca823ec15f616fb048d87c6c19361e1b066d8596c14120c09041882b2497c9781584d2830043c121fff2ba2820c418621ec90564856bca7ca174706638246c2d36085b0fad82a6c18124be585a082a84d90953e58f2e8264cbe4a46a504299719412fa0bdd3e7287ffc93ca1f03042f87914a4c949e5860087ffc2d261e2704938749c164e091b058d8326c2d361e1b0afd8581c2db60b410604876c41342096f042291992f9cb0c010f2e87ffc2fc60be30afe823f42dfa096f04229bd9416821e1b068d8246c16361f5b05ad9b522decb56650f8d822ec3d761dbb0fbd8241c190e164704d39d594181208db056d82c6c193615fb0b0391992eacb0c0105509f12416b249651ee8875d49e09496584c982f4c14720919049d874ec1636169b060382fec8cc956658efd8281c8ccb1fff29328217c3cea16750b2682f52a4cb394b0eee89cf453c27e80ae32c7974167a0c632ed295e946b821633151e85a9c3d4e09a7048d82c6c3e361edb06138236c53024fa58604915c4142557a586008789c164e091b0b4d8786c184e16db05a08302417621db105095769618021e5d0fff91cc4f6e24371054987c6c18120b410e938269c13420c9b1a38858cc2c0e08430ade859d42c463dcb042f51a96fc0a5aa4bd52c9a0c11095aa58f2e8264c3ea64ca50b938229c17ba091b0f8d85f1c4b254ca586008264c3ea617270f938229c12360b1b0f8d87d6c144e171b14c09a8948e615f258f2e8264c3ffe178d321290c9410be4e3923e28296c11661f1b3df882f748e6143258f2e8264cf24a1f033912822cc2bfa1f53141e879d2f24b0c010f2e8264c167a08833912822cc3ea617270f938229c12360b1b0f8d87d6c144e171b14c09a89618124f3105095c896180271710b49949c418121d2705a082684193616070f3a5909618021e5d04c987ffc10a647c5042f9fb142d4e1ea7048d82c6c3c36092705a097c14d98a0b3ca3e2c30043ffe4e390bab8216c14b6091b0f8d8786c16f61f0706238309c19b6298105a08302416ca1f1105d882684153a1d8d04e18284c8e617ec5860087974e58a0b3d0f819b31416821e1b29388246c2bfa08070f3a5cb1611065f051a388749c12ea0c9b0b035b31618021e5d045a87c0c3cea08070b038246c19361f07062382b6c3a4e0c090b4982ec4154216fd054e87632ae8b1e5d04c987ffc14121f5b046d8336c15b616db048d82c6c3e360c9b0b4d8786c3db61f3b0bdd82dec2e8e17270f4d87f6c2d760a7b0afd87a9c14b616870b0382c9c848a178d271c8217ce2e208b30fa997c14167a15fd047e879d2848b09930fff9c8142b5e7e050fa987ffc830a0a650bac8e304970a1dc920228217cdf0a44f8a022c7974e2e25f0517be5be163ffe17570bf08bc743d9e0a210aa18f8143aaa38f8a5c2c78243cba09930fff827243fda17d30419830e42abe0a930f4987b3c2fc61543059e85cf411062bf530288217a830b0c010f048797413261fff05b2858e4990a09c90be982a4c3d2608fd059e82ef42f7a0c2105a087a44d90b17910bab5321618021e5d0ee485b84860a71712f8282cf42bfa08fd0f3a859d48e0a17c105ea57c1618c608830f4953c163cba0be30b7e82a74171947058f2e827d42bea163306318224c167a15fd0b3a50c163ffe78f90fff82f0c2abe4105056685f843d9e162505748550c60ae1dd90eac8cfa43f1541058fff9b8e2fc0b1fff0f19879942aca096f04978211416321e590f458562c2ce65cd0b902c582413261fff04bc9c01414c61f530f328559412de092f19e087a24188a0b19065888c0ae00b17f91f2e879e2c00b4639050487d6c11b60cdb048d82c6c3e361f3b0b9387f6c2d760a7b0ae387a9c14b60afb0aca826943a8a08010fff9fbe412d215690eb482da42cce09d704478213c149e154f0f808ac5afdf31fff2dbc8277c3bbe1db705f787c7c17724cf92d7cc5e34a2716af98f2e8264c3fda1f530f32879e42ff21df90b3e8598a99f309933b9c963e4e7721f52a27cc557cf1f31fe10bab563e63ffe1e330f3285594d1a2096f04978238c2d323522b7bcc797413260bc3061c85f6410662b62bdbcc5ce42eb15b79b02485e34177208013abc82e542f2a1f950fb78327c133e65b8babcd25e4e4c2084334bc8550cb2f31e4d0baf5a5e699721dcea4bcd7ee42c1209c505e287fbcd8f21dc921789e9e413de15f50b1982a8c54897a79992287c4c15460ba30b19822bc3ff20ce905ec8c15c3e9d6c7984c985fb417da1f5304f7879942aca3245043785d643e261713047190ee48cc21f4eafdcd42e413264bb90bf687d4c3c6668d104ae95ec4e5e25b48a5dcd0bc4e77308d339a48c914576143b98f0487974178617ed04e4992e456c617d8b2dcc264cf9721d1f2f5c85fb43ea61e333e308210c2a8664b9066757ae63b9242f10b7096ae41086163305519cae43e255ab98b1185bd461f21f6ab95cc57ac16e61e2b0ada8d812f973174d2e5cc247cd9736d910ada532e6c9721dc90bf08335ac9731e0904c985fb413921f53061c855942eb150b98bdb9cbc42a9a0c5ebf9cc7eac17d6161b1ee487772ee7309930fff8277c3bbe1f1f329c856e43b72))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdb0efd8281c118e16270f098282418127dad0b75824c4d55a1673041087aac14ea17d50a965c3b62a9a3a110f8d85c6c19b61dfb05038231c2c4e0a09060483344fb5a4b6cadb6c569416323322a5b6c30043cba6aad0ee087f04146208210ea28dc4c69264331059e94cb42e7a0bb938b6876cce759716d8ed987824855a54ad1b7f961b4b15a0bc90f949214418ae5a6d040b9a9b2b4db0ba725365a9b63aae4a6d8b048215c3d5a3e9705d1883cc70561e890f758208c2dda0973047a82aac3f99586d9b3f93bc43db66029048d90044147208fb0f238565414ba09a519a68307411a67f390b3985dacc2920822b9d6d52b4144663ad8f568e0aa875b09990bbe5f6b618021e0921988a25c169241f10f9485ca43d623993052e82d043c8e09470ee0820845ba2091b058d8d24c14ea0c130b8387fd45a62170d12a75aab618021e5d05a082684a99962ada00487822855b080105ca82154155e0ba30f5690a62a95b29ad0ed787ab417462668ac56c30043c120b490f6d8276c12360b1b0f2d82d6c3c620b810f385dcb610021795042a829bc3d5a0ce310798b8b42a59732d8f218574aa65b1db30f569f062865b5e7104c95f4b63c1209890ba4876cc9c59752d8bda82554b2f1652d8b0487e4c2fd6081b04b987dcc1a161e0b3e48584b6819a1e59054c825642bd21ddca716c782413261fff3a6685b242b921f25065285a9414121f5b066d8246c3e361727052d8551c3ea61e3320e69c0b43b721ecf0bcb833349911702da01685e3499125af8a016d3f34a79a1fff31e682fba9f9b1fff0eef8773c2f5e4c890ba685d7c2a8609450f569c982a79b43cd31e6c5534991143cd8fff8277c109e1f1f0f67856bc128a1ead349c9a34413d6095d0eb99cd2411d6269cb0e6c7d342ca141cd8fff9b33413be1ddf042782fbc3e3e1ecf0ad78217c3b7272cd0bc6938e2e59b16ad04a29a34412ba79d104a19cd22d99b171d042e53336128a6938ba66c7ab49e9954cd8f3a829d4899b0bbd05ea5e336166a0cacac66c2d64157168cd8ea685d5a919b09230a918244aa19b0bad0b2f58336175a16eea066c20043b0209e904ac5bd362d5a0cb6a7a6c78fcc00a611505dc83004e21a0b810418828243eb608db066d85b6c12360b1b0f8d85a6c3f360b3b0f9d826ec2f761e7b05bd8781c3e0e17470b9387f6c14f615c70f5382bec2a8e0b270aca981242f1a7f0d392695fd49099724d8f2e8264c10a641950af182acc19661565217885a4c17da0cfd0eba82d342b220b8ca426c797413260bc30fa985fb410ba1dc9060e85b8414222f1d060882d64cb1a0b3d0b618d4f4d5e216790686824343eae448d3846824c4c5ea0ba73cc65963618c635c10b195e6361002160904be93ed414c66af1257a9ea3412a21d5105a895ec4186e0cb70af487914fae97a8dbe469abc4159e50350bcf8550c15d2162517fa5f2363d6a4af5068682434891a17e32e7a94d22891b1e5d05b282ae43bfa58610b495c2363cba17e30b499023615fa0b84bf86c20041802099304b4855a43ad2088f05278553cba1a1f530bf68772461f60bc106878298c3ff15d0d8f2e8264c10a641950ab290bc417ba3d130f0782fb471ee0a0eb886c7824132662950bc698954c01a085320ca8578cd7e24f090aca830c43cca1565050487d6c11b60cdb048d82c6c3e361f3b0bdd824ec2d760a7b0ae390bc42eb21e7904e482fb4def22842b006d355412fa70d504988b9ec4c0a47f52bfac2d3419ad67f584aa85ed28feb0c010f048264ce9ea29810bf1876c43e360b41045d87aec15f6154704538786ca4e215950fa98246c14ca17ed0fad878ec2eb2085d05048307418620ac90f2682d34123217d90fab98bd485ea4af584f785bbc72ba1f4eb17ac9db4123d42f5bf248555cb9eb0b551a7c8b4f42d9d74f5acda96a9411a658f505a687d5ab1eb08010b04995d4130209510ea882d44151257b1061b858dc108a15e93dba91dd62a9a0cb6bdbadf5d443421f1b04d387934c08216b7042195242faeb0aa30b7c85d2c16aa1f730b5585f32caeb160937da82714178a1f6f0437822bc108a52753f9a82884ffaa232d04008793413de27990b39829cc3f561d810eee8755469f1527586008782413260bb105a08786c12361f5b0f1d82aec3c4e0a09048c93ed415920bd30f26828e413de1f4f05748c15adf6b4b353bda53ed64d421e5cbbdad16d4180243b5051082d04fe6a1e1b048d96a943c8e17ed1c1e50ed6180266b505f182ec49e120b410bf6898f43c3545b58622879143e5d59b584c9830c414121f5b046d8246c163617bb0b93829ec3cf21f53053185fe2cd6b7ab505a68315af56b43350504830c4f16a1eb505a6972d4ffaa1e4d281a572d63c9a1d5704aa89e642ce61fab1a7c87772f16b154d0b579ff546e7a64910fc987b8c59f24f34bf9ac3004168230390f3853cd62c120c0b05f58586c3d121f930ed28587416654b35840082e542f2a6cb91b0250cd610020c0104c987d6c11b60cdb0b6d8246c16361f1b0b4d8786c184e1727049d857ec14b61547059382d043ea60a210bf69abc410ba0c1d2b88828344d561e4d0f068298c17a615d5048c950d4172a1795392a550d6a06a7fd527ea82afc197e08bf0f9f85cfc107d50358b5787abc72965254bfeac20042bd209e913c053f56187e16bf0f5f826fc2b7e6dd50bcf992443f261ee313cc859cc3f961eab0e9a874b2dbab1d5704aa99244147e1f930edf87b8c177e17bf043f829fc3cfe157f0bbf823fc85aa1dff05ff85ffc167e08930a9f85bfc19fe1f7f0aff82dfc3afe64d50e9f50b5613fe1eff057f874fc3efe0b7f0ebf9935612fe093f0b3f85dd418fe1fbf0b1f5c35618020993060487d6c19b6091b0f8d8786c13360b7b0b9382bec2a8e0b410fa9856542fda085d055a834343b423d1d0bcc82d929aab0c010f2e82f0c167a17470fa38231c198e091b058d87c6c2d361f5b0b638789c144e15db054d828241812497122b882d043b620a132ea45c956e5c2) (ReplayFast.packedGroup 6 0x5ef10f045db0e169a2c7eab61c25a42ad20a58a361c20042ad21d691c2b5ab0e3c9a2896a561ce2042b2972c3853285652a58715990f2c58b0e174a1704a161c2ee4d68654c33aa187514ca865442aa61c7acc3d2a36012bd885c9c114e0aa704ae8751412361f1b0b4d9a344ed621f5b05ed8e55c2e2641f10b75959042c6d6b438b6b98d0cfa86534385f2947f2c6871d710ef285dc2fa8722450bf95750e3c12637d04c95350efa5a5c1cbaa1c2f94cc865442b2a1db90ce32271430475875cc2c567c42b8a1c588c508208bd0521832f45f3239e8b721d1dd4db225d90bb21c2d243d620b40b321ced7417d61feb0b39875cc18560c6b3e2187774bb224774be21c5534196e0b550bda5310e116a0b40ba21d0bf4b00554438fff9f3f483fa73fd23c1826cc76ba17eb0ff5825cc3ae609ab0bd5831ac3bba73033abe855f4ba614783a6419360ce70666831e0392c0ae7070cb7217e89fe4183a1f633afe8fe0412594d838eee87eac10d6167304b982f2c195615ab0b75820ac13565683065b90bf44ff20c1d0f1699ff43a695683b8c899a0e18021e09062687a5c2d6e086105d08a25c1682171b10c887c6c52da0b48a641c7ffcda065d03065b94c0c3bba1fab0435859cc12e60cab0ad585dac135617ab051182134189a470304da8d5f28e071fff0a96878b412661e1ca581c7aacfa0573038fb1854b2a6071f633e818b8b42e257d038fb1928c2ba071eb527015b40e112a0cc52bd8830dc17461f130b7587bac2ce609730fd582d2c15561dab0eb587774bdb20af8a701d080c3bba1fab0635859cc3ae6176b0b7587fac3e26171305b1888fa840775fd0b3987d2c3d560bab0fff87d8ceafa092d2e5887872b0071e0918e18d30cbefa0a09060487c6c2bb615471cd0829743d9257fd8f9482d22cffb1fff38c887c4c3f1a1ea3066a887a2e7fb16d728fe85dc43be632091b18577f62b26094317e58208aebfb1f0b0f4585bac3e26171305d1875f45d5e557d040c547f63fca52fd1dae507f63d520a692f50877cc3fe6167305b987aac3f561d8b0eee879643afa0b7d0a9654bf617d63a592f5050bf6e1fa0c00be7ed23f43d7a0abd04ac87a2c3b16167305b982fac2bd63b5d0f89523f63b6660fcb87ec7e8414c20b40b07ec568c9afa1f12bfbec7c6cbefb08c70a939f7729efb1e0904c985d1c118e091b0f8d8791c2bb608a71cd082974c6fb0bed0ef68d98416915d7d9c158208adafb47610f6d535f64fa234acbabec7d8cde61557d85e5832ac2b56176b04118288c2a860943151f833543b99417d840085824de7a1fe50472856a4135250bd343e825442aa20b510b1b8888c2ee20c990ef982fcc3fe6167304b982dcc3f560aab0ec58777489ba0958b43ec5824937a16890673822c4c77a57bd0bb88202c3ee61deb107955ef63ba22303064c8777456f216730f2587d2c18f22d80b1dece96c3f5543bd84a185762fb7b2d031ee78278cb3ba1ddd05a5857a412e6098b1757566f6167a1ed52998526f62c1262bd0ee2821bc11620801215e8a08c193208990eee922f43b020a730b3987a2c2ed60959295ec32f4104562bd973e990f2857b08010fd5859ac2ce61f730ef987a2c2ee617710f2c85744d17b08990ec0522f62ba275311aec542f62f260d170bdb8a6b46c7a2008b79ed3b74e27a156f045887dc42fe61d730475876cc53594b3d86008850ca67b17a1319ec31841681433d8400822c43ee21df30ff9859cc16e60a730fd58762c3cb20899064c8fdf2e27b08010b04970f42b8a1dc50573821bc11621f710ef987fcc2ce60b73053987d2c3f561d8b0b829f8c413c608991fbe570f6afba0ce71601920f41662643d8b04876cc7d2e7edd1d6a87a22907b1f710ef98202c2ce61f7305f5877ac76ba7edca7eec760415321ddcabeec22c43ee21df30405859cc3ee60beb0ef58ed7441e563dd864c8bfe43bb97ddd8f2e9e77488e21e930f3a825d42bfa0a7d059e5e7767bfa1e5caceec278c3dc61ddd0fc9857a410c609250f7c5fb762e261f130fb18dbb29dbb08010b048254416a217b72f50858dc3be60bf30ff9859cc12e60b730fd582aac3b162ad50f2c832643bba44dd8b5e87af42f9958dd8b0485bbc196e17e70f445437657a26530b06ec33344f3940dd8f049bc4474221f1b0b8d8556c19b6162705048302484ba0c010f048264cb512615d0ad8884ac13621f290f18829743b820947058d875eca2ba08530fe993ed41425515da28887a92c2bb1e09301482d22fcbb7ded374e85e3474221f1b0b8d8556c19b60a090604876cca73a0bb90f049717484bb15951cc98a8dab8bb53610f0487ab480ba158f062f8247c2cbe0cb70bf3980a4169241f105e49087280bb1e090fab8335c3cae0ba70f4b8765cc0520b4920f882f2442561e310ba08bc2aa73b1e09060a85ca416921edb1c488246c10b62d1b32cec555c189a1d56bccec26cc19ca1fe51dae994b417d616ed0f70859cc12160cc8b74ec76cce5394e9d8ad68247aed3b15ad0b2f55a762b5a0c5eb34ec2004172a17950fb78327cb9714a9d849987e4ae53b4fed2c4e8248c2a46165f28668784c2bd60b730f158335cb83a67f50baf5627610021d452b8e825a42ad21d6905b48599c111e0a4f0f808b2ac562d571d85dc92c72ce3b1f130b899468413466b1d85b18e5e2963b0801300e87ab4c23a0b950bca8327c123e15b51c15830ac3c5616230b3982dcc17d615eb0f898ed342e25611d8f0499074b83a1f57397885f9c3c9a28971d0882d243e360bc910c88556c19b641f105049087642564b490f1857076119a3a1131488c27473a252f0b20ed874418be179f1c159e0642c461e4339a4540762e7a0b3cb00ec2b9c3ede1fef0b779833466954fed8400858243d02098104a882d44151217b7053b832dc175a1d4505dc9b0c2fbdb7eed0f4b9b7b63c120ccd2a388c274c5221f1b0b8d8336c5a365361042d8e64c6c2161ed8f569dac42e257eedb8768248c2a461d230ed9830042a9a3a110f8d87ab42e36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3368ab39d8a4ca3224d62a339c5ef43c317a73900485eb4dba56a739179987b294e722f30ed987514c3d96273843c971ccc0e60b76ae39c300418120a09176887f8417c20b410f1882684c55a0a75048d877d482416073b1d687ab42c4609430b219cd229f67080b36e95dece78fa2b5d1dae9708c9ac57bb38600878243eb60cdb048d87c6c3db60a5b0b2882944db671fe105f088402eb670a512ad9c5a84168165b38f8987a8c2b467348acd9c2fb42cb969b3be118300293671e09052e87ca449c561b3848e9e332836708a71b00924cabd672141052e5bace3e0e0887048d82c6c3c8e1f271d8b5eace66861e88ad59c7eac18d6166b0b39875cc3ee61df30b0585dccef256cb3850397df29967379d0aa35d2ce2e9a4f7d2499982cc3e360a0725995a2ce13261fb305d987d4aa167314d1b00582ce2e3627f90f8d8576c114e5d431cd05dcce2db21d43040c82dac3ae60c8aad99c7d1483e16b3386629b48a96670c010f2e825d43cea0ad50b6a9310c16796d338f0485c6c4ff21f1b0f8e8576ce7a66af105a45a4ce1162772ca499c576c2a8e08a72b718e68282670b4d29285f8ce169a165d1cd090cc43c8e1d470f8d8246c1936175b066d87b6c2cb60c0920f887e443e221e70ae19cd30c87a56c3386669fc8cdbd97433868199a72a8671ed10b76877328867533d06005e0ce13260cf30bc587aac17d615590fc9878cc16c61f530b16854b4154a161d04588344414de6b01061782994d8c173d394ee8264aa7a744a31d0858f4e42867442a1e9d7df43e365dd38aed9014adba71e5922e982562eba709e9345e5574e199a6b12b2e9c5984952545d3840087dc411e21521046087602e3a7154305675474ead860800b0e9c200412d21569175782ee4408d4ed38400825a44d1d56d384009cb4c172a1f6f0bda82ee4db214ad38fe887732e5a708012069825a42ad20bb90b2c82e2c3ee6092b33fa5534ec9c664d38f0d85c6c12361f1b0f238576ccac570d3bbb08294419222062a069c2ee49ea57f538fb89ae4c11e16f538b7190eb29ea7160935a982a24f6a60be521c95ed4eeaa67c9305115ad4e3b6675532aa985ed4176a1d551e038200414e61fab29c95d54e2aaa34f8aaa9c89142c5565538bac9254c16b179539fee8d802b2a70b0b04e58ecfa92a70b4d05489f14aa2a7091b0f8d8326c3c360cdb0b2d99b84141176538ef0828e2aca70c010f048594414a20b11055082d2415920bf0a929c290c2b4625f8a129cc53410b57c538f048786c1a36171b048d82c6c3e36085b04438576c120e0c510eba85f84e0826b22a029c551ccac57f938f048264c2f8a1fc50aca5de4e3ee208f10400858242da209d112e45ae4e100216090f988c322a7271ddd0b1a8760287271db32af19478abb2708010bda82ed43eaa225caac9df4b4fcb965938400858243ffe0a810b40825842ac217610fd38799c2dce15e7050b8785c162e0c9705dc94a4a8d270811054883142b5274aa104735aa4e2d8a5802a549df4b4fbd97293bb618d802a5271d453c4958a4e2c861ee91bcb5f24e2ed608eb0b39875cc3f56162b37c85924e3e36171b32715e24e3b666892ac49c79b4d6256893a6f185f9cae26409305569644a81275de30b11823ac3ae6158b04f58ee62ae271ead102387964f62771910ebe8a55ad6274b3d1a619fdf46d015313860083294154a216117f087c6cb0254d1386008229cdd421f1b063085e8477b1591386009708c3ace5de30b1187dac11d609730eb982e9c7c461d2b0ac5859a44df20959067487af42bd216f504738205c2e4a081128099004c6c02172704538246c3e36085b2c09c5c6c18a216510b9098cf2a0270cc50bd68319a80272ae105f6859743c8e09470ea382d1c12360b1b064d85a6c3e7616bb0b2d87bec2fb20c513dbc85652bbc70cbd1023825629bc76ae30b569578ed3c616231c7c823ac3d7a22d4b4f1c22f4197a3ba90bda5478ee3220a2336c8823ac176a1d7305be89742edc71de105a055b8eba860a5cb371c781c3e0e1d750ac656b8e152208b8b571c288c2ed608eb0b39875cc3f56158b0b15877743cb20b7d3c715538e3e36157ab271c3004174258e2bc71c5ab4176958e3843082d02d1c70bb50bda823c43ee20cc10e9087602fec708010f2c82564113237bcbbb1c20042ed608eb0b39875cc14e6158b0f2c82564153237bcb1b1c562c6bb22730beb1c7964176a6d63aa788e00a9ac71ddd051187c64ade165638f0482d34f2c70a5d2cb1c5c743e3a44a305a45c58e2ed608eb0b39875cc3f566ec2af31c58243f560c6b0b39875cc1396160b10048ee92b4c7095706668547a94c744a30f8d85c6c3f76157b05038231c2a4e646325d197df42aad646386008797418aa0a5504ab8c9742a3d7063b7d1856543c1209930b528572465996fa384c9823ec3df6091b0b4d85c9c168e1f530bf68597297470c010f2e8264cd5c265a1255187d4c2fda16a50b2e8791c128e1d47048d82c6c19361fdb0f538596c3b92658d05288bc745fba0b3d055087e642cf217e305c25ea8e2f9a08f1138b82aaa9547099313ce996843ea617ed0b52859742b2a1e472c908246c16f60b64a251cd09c132578a38abc831e2b1470c0b0b05859cc3ae61e8b0ab9831ace6457f23b5708c272be471e090aed876ec16920965044885ae28e471fbb0b3d879e417f16b2393bb82594169173238f2c98244c64708010f2c8d764d1795d23857482962da474ec305045348e10ae1fb90be75548e18021e090f2e82f0c169a1fb926e19d08c86620b4905ee87b6c13b61ddb35618246c16360c9b0fad82d6c110e0bc70683830243ce21dc30eba9f08e15424090ae11c590c2c461ee91fcf5d08e18021e0904c982d3410f2433126e182d243db609db0aed82f6c12360b1b0f8d85a6c3cb61f5b0f1d831ec3c8e0b5b0fdd82a9c1812165d0f3887d4c2fa60b810f0c88a429b871f1d06488aeb474821eb1050483004169a0a5d13fc8751c16820c9b0ee08596c3f216ec38ac5984b29d87) (ReplayFast.packedGroup 6 0x167137cd83054c0b60b49347087c743bda0c5cb02dc782413120bed1cee82d92df3715951bd49de6e3c120bed0b648e7b28f3727311101875cc2c1608eb100487dc411e26b93053985dcc2ce61f730f45859ac3cb209590f8c8b9fab3370a990f2c5a66e117222a1394d5c66e3d2a360121298314283370a913795859bc118a0a650f049ca6c12361edb0f839c1043d1a706318a05ca6e3c12085b047d8791c18a215950b2e829741392602918a05926eb9d61ee50ad49798c53f9689b860585fcc2b16500aa84dc7cd419061e74a04dc7f9476ba0beb0ff5859cc3ae61df30f45855ccdba57b1b85a0879743e6a3f9d398dd13343ce9531b846982d242e924240be8dc76ccda355d1b859a87a32da37696b0f899886c2e25551bbcee92ccaca37172905a45146e19060c74bc8dcb7342c5d591ba2199db0ad2370c010f2e87c9c9a260b1b0fb4823a42b765ae2b70dc574442f27a1b0f898568c71721ddcbd0dc7eac18d616730eb9877cc2c1630b8b10dc20043ec60b631c4f89e3c2ce620090ef987a2c43f1441b8fff8562c425a2046b40dc2a44dbd5481b8ac687a34156a1dc2b00dc797413260bc30fbe9a7ac8e614feb8fd58762c3c566beab3f5c7d4c3bda080d3e7585fd2d7d708011aec825643cb21ddd056082df43b695deb862695b4adbd749eb20d99bacc86d61f1b0f4685d6c3e3a2e3cb4f5c5ccc3b8549eb8f0485974512e5eb2b0f5c782413261e1b0b8d8246c3e36085b0aed822ec114e0c51234987f8416b20b492f9187c742b864b60be75c2d0c3ba95ceb84008582444061f71047882cc411820ad13d59563ae3efa1dc2b475c78242cba31390f238751c12360c9b0f6d8596c9ed70a510b2882c445a11676b85ac82d2412ca08b8adb5c30043c8e436b048d87c844581636b85a182fd286d71e090f238751c12360c9b0f6d8596c18a21fe13cb5c2d2412ca37a8b4b5c200442f208c1164f545aeeb560b6cb0b5c78243c36171b048d87c6c10b60b070f238576c16921fe105f68817418a20c8d062e549ae2ba2377d0bb8509ae100216090a90854c43cb21e891f1e87a2ac8d71e0904c982a4418a2085b052d8596c12361f1b064d87b6c2ff61f070b938769c170e1d471d8b82db4123a0c5d25d5c2fb43bda0b490fa98259442e22cb11bd45b6ae13060bb92f555d6ae3c12099305488247418ba0bed0ef682d243ea60965149c8570c42e22bbeaf55c76cc89556eab8400857643e8209d8ab55c29ccb5561572a355c20442e4a17d8ad55c59cc3ae61df30b0591fcaa5570c010f0887c443a720b410b2585d04601974ab8b2882944c9571f111ebf512ae100216090411942f42ed608eb0b39875cc14e60c0b0bf98e622de57433d2c5188022ee571efd0b5a55cae10021609329587c4c2dd61deb10bc859cc3ee615d10f68829cc1816080b0ec087a244012203cb295c20042c1215a310248e4a4717237f118c48e8a2c2577a2b2095c5bac3bd621790b3987dcc14e60c0b04059ae4c64517a2b8f8985c4c3ec62f4910245c8aea0565ab30f898d63c13461f932e8087fac103616730eb987dcc3be615730f059de4a905779530b8d5c0aef2721f12a815c5bac3bd63b970b3987dcc13520a7304059d482af970b59045c59f2e3eb60a08a3e5c93bc795e16090b7587bac13d61deb0b39825cc3ae61f7306058792c3e960a1b0ae58202c40124ecb0fc982e942ec608150f1287a243a620b713c5185c129d97160904d1824943c8615d304f699bc2b5971eeb04b98286c859609a304929ccb28597740126805f32e112a5a0aae65db82cd997758b25c59552c83661f1b066d9a32c186e430ab465c2e8cce3a16eb0f75857ac2ce6097305b9829cc3f560b4b0555876ac3ad61d8b3096820042c1209510ea892a2ac697080104f4857a43b021ddd04cc824d45a71554ba7c582e8cce3a16eb0f75857ac2ce6097305b9829cc3c961fab05a582aac3b561e6b0eb58762cef16504b0f4b9d12c18ae353f0fa292a2c95260cd111b1828243d3a3a40ba25c200419c6604b04f4857a43b021ddd04cc854d45a71504b8b5b984b2c0972eaf064c87774148608d53c2853e2e10ae778baa3887c6c2ab60cdb05038b1fcb7e656f2a5c5c3314952636010b9382a9c1236169b0fad82f6cd665758b8f0487a54112a41f32f4587d6c19b63a41048d87c6c3db65962a0c5c2fac74627f38af45c282418124b0b2b859a42cf915668b8f049370cb15a5a8bb5f087b24fc654a8b8b7c82be42bd21e252f6c87772f9170c010f048215c9a464dc32db687cbc3b620b410ee0820c410420b490f6d8246c10b608070f2387e4414ea168d052e55c2e14620c3131568246c13f60807355652c2e83661f1b34859edcc86175c0b2d9987cbc41e616eb0af5859cc16e60a730fd58762ce645690bb38e85bac2bd6167305b9829cc3f561d8b30965b82e2e361f1b04538d804da65660b85749182e16322eaebd05d6fccd8655a0b8f4a82c54b8e54a0b853985dcc2ce61f730f45859ace1215c0b85ed8a25c2d360aa71b005502e2c4a0ae90f7c5102e2ed608eb0b39875cc90171fab0ac58e3f2a017200936e95802e8fe609f6a005c7bdc3aee0af70ffb8303c3bee15f733f9d82cc886547f390048a80af7e7166904cb56fce152a3601184e830248ec21726b1f9c7824132615db0aa38b9042eda1f6d0bce557ce15223bb2b2f9c300412ea1e750b6a94cc2d3e7612d042b527cedae65921152b966ccdac141f384008582412a215510ea882d44c1e556f386008782413264133242887c742e3a1f530bf682d243db6091b05cd8216cbbc20a510b28993ce2d1a16110be0829d2b1e71ea30e9296c0291e70ba30b1282ba419f160f38f0085c041a121f090f569510a9ee7085b0f23987343bea165ca3b9cc914cb657b73944b9accab6e71e59044c9033296e709cb0ae5859cc3ae60a730bf98562cdba56d73952b8ef7cd5c239d0aab9c5824138a0bc528b9959cc3f9e1fb923d09fc82a2e71e09181187d3c10225313157082624d5c2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42daa573c29444b2e1650a973c264c3f267f39060e878cc96c16ce7aca9859cc3b661fab127f9fb7289cf160904b89549c3d8a15c50ee282f1415ce1e370a9b8223c151e1f6f0477877bc3fde081f050f8587c2e120c890b779799c3b665deb04f79359c3f725566a6b3c7f3c7d5a7e66aab3c2a44cd8e0a51229d92184dd42085b048d87b6c3e0e1da728b55f99e54f225d8af33c31b4141a62670fdc8c08c3f9e22032ef59e69c3e3217193e938b3e4d74d62678600977ac13de69a7336387f3c440679a70f8c85c64d74e16730f458256419d27fd53e93822bc3e9e08110b928da2418a20c910f889536c2b82616b29555ae9e10020a730fd58760451fa15d104c582e2c11e209730fb982aac3b56092b29355e69e3cb233950f455a69e180237ff3b619d2ac10b60c5b052d8596c12360b1b0f8d8326c3c361d5b0f6d82cec3e7609bb0bdd879ec16f617fb0f8385d1c3b4e1e9b0fed85aec3af615fb0b8387a9c2a4e16fb2a4387f3c2eb2772705a091d6c118a344304375dc9e14424d270b3987a2c12b21e59067487c64ffaa08af3e9391aac3e9d7d27840085ba43dd22780a693c33cc1a222978aa93c2004944e09690ab4875a43bae0c8f0bc78293c2c9e154f0ea78e45cd44d6e278b049474c55aa1e8b0ec587b442ce60b7313de5a89e3b664ed2a513de09c15ba0d170bdb9b6aa844f1db3285e8a6b42ed608eb0b39875cc14e617f31e965e09e100216093203832042d0215610eb082d843f4e1e670b738579c142e0b17044b8325c2c020b0132c985f9c189a0817276387ee47c46176738e3825643cb21ee90f8c8777418d61d730ff58ed745b9971c78f458262c2ce6097335808212c3a4a43bca763d441cfb0e7a873363c7824152258472a638246c3db617fb0f8385c9c3b4e6047062e9f11c3e3a2d0932355531e18021e09042d82c1c2d4e0c5105f087f84102254db065082284968e1f27065382a9c16360c9b0b4d856ec19760bdb33b552d1e3c121e5d04c99591c18ba171d0f8e87d4c169209db0aed8776c16361f1b064d856ec118e0cbb05ac82ae41172088d04e183054167a347131b55591e1326169d0ef687bd43ea61e8d0ab28570c150e1eb90b4d82eeaf88f1edb0f9d826ec2ff61f070ba385c9c3b4e60472fc35611e3a8e5b6b064d82f842cb60c50b023c78241326169d25d557e1e3c120c5d0f8e82d243fc20c51062d8296c16361f1b0fed857ec2e0e1ea70a9397c1afb0f37ff3b61914ece956085b062d8296c12360b1b0f8d87b6c3e7609bb0bfd87c1c2e8e1da70fed857ec2e0e1ea70a939ea1ca90e516abd43cb7342ecd5a8786008782419221f11325582d2416820bed3bcd8772410423b09062e5521e3c120993054897c1c2d3a1ded05f687d4c16921d6510b88b2c474d15f078600878243cba0993062e85c743e3a1f5305a485a943fc21dc9216d82cf413864d070606820843ba94d078f2e8264c17a608c305ac94b6c2d720afd0efe82854192551078672827943fca3b5d0be182fac2fd6167304b9877cc3e161e8b0fc585a2c149615d90e9c823c43ee209590f2c877441162081904ae85662c80f53fb0f6e8248c2a461d23053b8597c100256ab33fd876043e620a350a9687aacb9b609aab3fdc57442eaa17cd3d518d2e419554bfb8ed9904ac919953fb8b09980ec123e0cb70f7787e7c14be1e5f0ec782adc2a3e1db3269d9b4ec2f3e7a7b3c8d8b73415225b7b3b7d828849df7567b04005dbee18021e0904c99e3ec131244fb048d8786c3c0e1f070b938bc7416821d75382087d4c18a21ec10b5288fa289f748fb06005e3ee180260fb048d923ee10b60c510b609536ac1f71e090f6d85fec3c0e1f0705a4875d43e3a09650f46940ecfd755b7b8600878241326169d30bd8246c3db617fb0f0387c1c2e4e66e30eba9c10413861e8d0fa9832842d6a17ed0b969e5aac2f7080106008216c18a216c12a6d82884acf76f2b368d9d4ec3b017a7b9bff9db0ce976169d215d93aecd8f6091b042d9a6ec14a16c7b8f048797413260bc30f6d87cec2ff61e070f8385d1c3b8e1d7524dd9a6ec14a266e30f468316c3dfa172d059682c6c2d7643bb22b082d246f52085331ddc25943b8543bb8f048264c139217ed0ae487d4c3c660cb317e591784b37771d304115a6ee1522791aa4ddc7824fd760c9105a490cec4d557ebb8f2e99b8cee561e8ca75dc7c4414a2085b052d8246c3e361e070f8382e1c3aea1e8d065a82db285771e090f0d8c1b4123609c91e845d2ee18ba091d399d592ee18021e090f2e82a4414a2085b062d8246c16361e1b0f6d8781c3e0e17470f5382d0416921d753d7085d24167a173d21205cceef2360a91052890cee14b61f1b05c382db2da770b75371d534ee3f72791aba9dc29cc3ce639292aed514ee3b0e0b87048d87c6c14b6713b85288594417c21fe13f1dc3004acc21e08b71dde46c5b9a6e1b251d558ee7d2e200930058b00c101629c33f6e528ee10020c01050682a44c8d6441b05f09c0ecc3d60b410510876043ce639291781825cc690679dab81dd6dac6ffd503b8b968dea2c077080137ed82604a68636b8b7edc2004d3b60b950bca8220411ba1db50ed98b73418561e2b0495859cc16e61f730545857ac171620f329615576e2ce609730f459e76e2d1652c2acedd926c8f3569db8ed9984aa93b708010b048260412a2155129a198d0c3be6080b1904859cc3ee61fab0ef58eec2b5b70a65326d5ab6e189a40d2a56dc7cec137657caa96dc7cec137658cca16dcd1c416860c0cae6dc59cc12e61df3050591fcaa9b7362d06005936e3c1209931bff9db0c14a26c61042d8246c3db61e070f83875d4e0821f530b52828cc65f1675bb795879ba8eb70c010f2e8264c17020be12a2d9796c2b2a6f9b3bcd831c419221f1d062e877b43ea61de310b882cf413aa20b11798830843d4a09f93f2dc21642b095e5b8600878243cba09930b328799416920c710fa982fb473da16310410859e469d20bd305a182cf42fc6408d06495516e3c12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b05f687a7415220b49062885aa417c21f2105a05ff3e93d65dcf06728279476ba17c305f585fac2ce609730fc58292c2bb21d391f119e8c4836e1766aee7dd73ce76e41b73d435d73e3f727a86aae7c7a549fee3600a2e7d073c929e1e510a9b876ccc39d71cfbf409d45cd9ed61cf85dc9d35a839f0c010f04825043ec208e10570825242a9208670f7387c5c2d2e178106209c66cc19e09b90fdc821e43ece0b672c7b8ed74a19d64cf8fc89133e10b6165b048d8326c2e4e1d471d8b5433e462657b6b067c264c18a2085b062d8596c12360b1b064d85fec3e0e17270afd85c1c3a8e67eb0f2e82ee4762e70410b8e87d9c3d1a158d2c7b87bf476ba16b5053695cac14cd494f85dc9593ae29f66c724f55453e14e617730b3987dcc2dd6166b0f89986846bd1564f8600878241326498f0bb687db411da09b70fc7877bc2e3e0adf05298254cd31e0c5d0f238251c3a8e091b058d8326c3c361f070ee385c1c2b8e165b29c79403cc9c61df725c7878bc15221e8d0628832847b994b8fac7b8ed74b3b5538f8f2e82f0c3f7208792ac785fd4101a087d05615563e18020bc305f082e4490360b40b4c7c7acce9ad498f8600858243c12750f0f6282f143c6e0a8f04778207c2c3e0c892d8798c3c19ee6f0f0f59824543d2a36010b9387c9c114e0aa726b38246c16361f1b0b4d82a4410b60a3b0b8d82f6c18a20be10ff082d044a220b48b787d139c93d61db326b387ee4836d470f8f2c8980c4f715b0fa18787ee43b66630f26b3833dac61f0971367350c3ee76e4ff71b008ec5c89ce6ce6ba87d31dc3d661e950bd9821cce41d590f8f0485c9c154e3fcd048d85a6c10b60bdb27b55783e2e4e0aa71fe68246c2d36085b0fad82f6caca55a0f84c98303c3fee1f52b907c264ce9ae15d7049b85cdc3f6e16770fa985c9c114e091b0f8d8216c2e3674ab32719c03e93b616d6a807c791c3a8e091b064d8786c2cb64cf6a7fbc5c9c154e091b0b4d8216c17b674b6adfbc30043c1209930fa985c9c3e4e0aa7048d82c6c2d3617db051d82f6ce3ee54db0f8887c84e33616a916845c7de18021e0905f087b04e3361dc918805bbde18021e0904c99702c3ea638210b9387c7412360b490bed87f84e3361dc90f8887b04a9b56cf7bf5b87c4a99ef4ae706005d3de778248d12ec98ff2c76b978f7bdbb963de17d61feb0b39875cc3d160c2b06359afac4e615f778f04982ccb8162ed1327187f849b860b48bdbbced74bcee273127cb875cc11d655770b3987a2c3cb20959196087c64fa4d55778400829cc12d61d810b8c93a5c146a0b550eee8208c2efa09431f3f579de2eaa16e904ac87a2c2b160b8b0b39875cc3ee61fab0475824acbdce333d0eda509de2ca2302d3475571de19221f1d0f46531de18021e5d0ed988c4c956e5ab73bdb96edc14aa16550b9b87a7c173e0a410f7b8e6743f72681abbdbd139c99ad57b7b04b9d45c2e2660b70f8956edebb6e15d73095875dae76f1e470ea38246c1936165b389d576de9b6e54d6b6dbd06dc93d54db784008582412a215510ea882d443f6e16770f0085c041a121f092a21506de15225846bf5bdc58c3b4609a32e808e87c1046167304ac855ac9a415ab7849b984ac15ed4ab784b89575ae56f7f933e5b823ec510264e2be5bdfe4c11f60afb28a985beae96f3fd90f04552dec9c664b78f04904cce956485105f68216c3e3a3610a85bc786417f160b78fb182d8c3bba389f27cb859cc2dd22798ab9bd0cdcd66e0a170fcf977ac12bd6b37beeb827dc3dde0a5f05369b4da866f1fa7055b977ac3d6d6d37beeb85f9c196e1e5f0ec78547c2f3e1db3118998eb4a3ce16eb0af5859cc16e61fab0ec594f5ce46e64e30ef88796451fa162f24a9966ea946f154304115c8de6ffe76c306008264c12b21e59147e858bc15220a51042d8316c12360b1b0f6d85fec3c0e1f070f53875d4e0821f533deb9445c18ba7ebb0bf682e0493ad7bd78af498c8c2d5e1e6f066296b6aa7af087905678550cbaf97dd7aceb977ac2d6e4dd78ed99d35aebaf1db32aebd335cb3ae5deb0b5b9d35ab3af659306268205a93af0c010f048264c1786456118368214c16821f1105288216c1236099b0f6d8781c3e0e1dc705a4875d43e3a1eb10ac68c9c4c7763532a66bc2dd4ad2d74d791899535ea3ce64d7be4b9d45a89af1e09042d9a38412360c150f6d9f8ec6a660b48a06bc30043c121e5d04c99ae5ce95637ff3b618216c18b6165b048d82c6c19361e1b04cd87b6c3e760b7b0bfd87c1c2e8e1da70f4d87f6c2d761d7b0b8387a9c2df65a873e2b83174ddce171d0f8e82cf43ea60b490b5287f84932e0af10af8820c441fe159505a08876c16c97c578f04879741326169d0ef682fb4c08e1f5305a485d643aca37a910b88d4cc3de20af1059e82f84922e1594a7cbc20043f56166b0b3987dcc3d16177319985ae5e3c1264e304f885bc43c36171b048d87c6c10b617db0f238576c114e51970648876441692499785f69de6c3b9151978f048264c18a21fe105a496d846a394e979960828d441f156978400858244626439304269a85cf62e7c9704a882d4416aa60fcbe4bc200416aa15a30f8985bac2bd6167305b987eac3b161e2b35f58796470061db4b04bd8d8c3ae608eb107887c4c9e2f16eb0af5859cc16e61fab127e5ec5e10021609268b8554416a251e70b75859cc3d561fab3e81877729a2f51e73a8bc20042dd615eb270b859cc16e64feb0ec05245e5e623eed0f525445e3c1209930b8e87c74a6361f52b70bd479c9c2f16eb0af5859cc16e61fab0ec59666c3bb96a178400858243ffe0c810b0082c041612088931d69479c2dd61eeb04f5857ac2ce609730eb982dcc13e61e4b0f5587eac16960aab0ed5875ac2e1615cb0ec5878ac3b5209590f2c94af43bba0c350fb1832643b6a08231a9f85ac4fa061d2d0b6687b34495a4a8b0ac9874ccee660814a8f3c7c4c2e267edd0f519ac72bdcf164304115bb9e3c120993062e85c743e3a1f5305a487f84ef36) (ReplayFast.packedGroup 6 0x92f04a69643ce956085b048d87ced260215af045285c943ea60b590ae1957cb2603502b391587c4c40122f491bf8881237a031fff5a80856bc128a23137c0083134648a4cccda80c7ffc114a17250f9287b3d3202096f0b22a080446267f62cc80c7ffcbbd6155f0f048264c3a8a43930bc696cfb22031fff6800824551002677f0ea282dd44626094d229d9d2ac10b60a5b048d87c6c3c36099b0f6d879ec19b6f8010ad79accd9402f401068c882bc3cb1ca018fff825bd040220813191833a4ea2e4723055187c4b04031e8b0ec5859cc16e615eb0f8985c4c11c617631c4f7d007280222db0bd8875b328031f110ed885e143b420b2d0eb67e006e39eb8018ec58e87c16e609a319896a00613860afd0f5c620063ffe0bf75800c2d14c255d001f00082d14ae55e0018fff82fdc3ffe5deb0aaf87ffc3a8a4393118985e34e956085b062d8246c16361edb0f9d87f6c2d767eff049785d64b1ee60973a8b87c4c2e26739f10408796465820ce90f8c9f49c3d9e08110bec5fbfe3c121fff1ccb9138416921fe10ff69935c3b921f1306189fadc2b5d72ff840087ffc3f0a2313309582fdc198a1f450ad7825bcc9ff36af10409e3feeba61e58ac7fc7ffca97e40ff0fc285b14df5e0bf6a07fc7ffc997e0bf7063491dfcd16674bf33bfc7ffc917d477f8fff977ac2abe4c7f049798dfc129a6c60b1bfc30043c121e5d04b285594129a74ab05489e604a0c244e1042d8316c3e36091b058d85c6c2b360cdb046387b6c3e0e1fdb0b8387a9cf97e0b490b3687f84cc3e1fed054e82cf43b920af104188c9c416814c7f8b1c82534e9564ff7042d8316ce4de091b058d826943db61f3b0fed85aec2eb257bf2c7b8ed74e77d57bf8f048264c3ffe1e450622856bc85de096eb9dfc582413261fff3c7b963dc3d9e0811061c85f6411860ce90fa99a384668609590f19879942e9225410f458262c2b161f9304b79347c2ce609730eb982c6419621fc90fa582d2c2b960885283888c0af97f1e0906049f4b4ca354cbf8aa29a76ae97f094d2c87552fe3ffe0d150b8a87c54182a70bf245fd77ac2abd70bf8f048264c3ffe4d3f0aa287914188a0bf70ad7825bc114a1f2504a696cfee9564ff7042d87d4c12361edb061d82d24192209b12a77534fec6be094d2c878797413261fff3a558216c18b60a5b0b2d8246c16361f1b064d8786c3db60c3b059d87cec1376174706138769c12b616bb0b838336c2df675df37ef824bc15224c6f256d82d641a3216b90f2c8570c13861e8b0fa982cf42ce608d30b9e959badfbf1e090f2e8264c3ffe16393c7b85d643d9e0811065282a9416921f530648832746a6616b317988d7f2ebbf08010f0487ffc2ac64adf3e9698ab483e20a09060482d242b5e096f0f18824c42b624a0b0ba09237c3b02092f0b8c85694f5494adf8f2e8264c3ffe166d246f824bc2eb278f70f6782044194a0aa50fa9887842bc67361226b5237e18021e5d04c982a4498de4adb05ac877f42d720b3d0ae187d4c14260a3306198766416823d7f04ea83032c6bf1fff253782fdafabf1fff2ef58557cc9de092f3657825343a8a759f0fff963dc76ba59db05fb831a4c9c61e1b068d85c6c12360b1b0f8d831ec11f6097b222f9717c198a1f450ad7825bc6d5e0b190f2c5717e3ffe15952a2f9e3dc3d9d545f8408832945941445f8fff87c54152a2313304b9d45c3e26171305519fadc2ac615af39cf825643cb20ce9068c82c643ff2096f067885e12e73f1e8b0ac5859cc3ae61fab04758fc8c69fe1ddcbacfc7ffc134a0c15050a87854122a58f711018ed748c3e7e9f2ced82fdafd3f1e090fff9938c3c360d1b0b8d8226c1536091b058d87c6c1936169b042d85f6c18f60b070be38789c2d4e097b0bbd8229c5942087b06638314413121e11338f88c4cc12e75170f899fadc2b5e0c31357c87722ce3f1e5d04c99247c167a4d1f0fa982d943fda1dc904f8830c419e2167938465347e3ffe1e6504b782c643cb21e8b0b398312c1671491f84c987ffccc3e1f530f32825bc16321e590f459e3dc2ce62622b30fc7fb485b5461f8400830043c121fff0b60820443fc21ecf25f79938c2e361f1b0aed82d24179216652284825bc11a60b190fc9879643d16158b0b39875cc19e6096b1e6e823ac1a2208230500824842c866f531b0152fbe3ffe0bf72a6d82884c3de1f193bb18796410461e8b0ac58250c2ce61d731c2b8302c2f1615cb17048dfa2c3df7d2704ac8cd0c3d16158b05c5880242ce61d730fb9823c43ee20a730fd5823ac12563cc90eee50bbe2cca1e6505a487d4c3fc20c31229c553be193a16a8b277c75143ffe0a9104a6983bc18d20bf7204d95caac1df1e090f2e8264c3ffe4a6f05fb9938c3c360d1b0b8d82a6c12360b1b0f8d85a6c10b615bb0aed822ec114e0cc70628820443fc20b5905a497c8c12ca09c30ae1822e4167a1f53068c85cf411a61e590f45859ccacdf1fab04b582fac3bba1f93061a9414294df409b30955c9be10b6165b048d8326c2e4e16fb34598565298df1e0904c99a2cc2b2a0ca5055282d243ea60c9d0ae185aa42d661eb916cd87a1490216faf8fff82314158a096f0ad79628c941620092d599cc8c3b160b730ff99de4a875f1e090fd482ea416916daf8f0485c6c40c61f1b04c48eb6a8b5f166905a69f2bcb3ae6adb0b5b827bc17721db30ea2984acebad6eaf8f04855b4fa5a6291184e8960481ba1f1b0b9485c6cdafa0b48a957c782414b615db13df5f2be16ea1d4527975b2be109a6d913a7b87f54176964afbf889db846d0178af860087c84e15e54e31a8e5c2be18021f21045085e12815f0c01055089242be5f40d73059952da9e5f08010b049173c190209610ab08758416c216890fd38799c2dce15e7050b82c5c192e6593042682ee4f25e1db3350b5e4be12e26e2f2a9387674133a09150f8a85ecc10e65bf72ae75b8be18021e0930599702cff9e1eb3048a87c543d2a17b304398d804ab9e17270f938b73412360b1b377b85d9c10b6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b05a087b6c187609bb0b938769c95b61de10f5c931bc18a215c337d19b584e4ddeae18b04829cc2ae62f030b39875cc12621df30f458272c2c168b410f2c880243cde09050478874c4102a08c92c6e7d3863f560c6b0b39875cc3be61e8b0b059402b09c341b738a77e387b1c259db55e07638676ba0beb0ff5859cc3ae61e8b0ab9831ac71f9d0e1866692cf321c3ae6104d9856cc13cabf6143d085bbb7ec3ee610fc982fac103616730fb9877cc3c16876153d087ee4aba63ef937579802b0ec3163943d0878241326409b04fb8fbe4bba6433126e19babc3e360b15043c8336c3ff615272fbb82b3c14120c090bcf83345cf42093105a487b6c13b61ddb05ed8246c16360c9b0b4d85e1c3c8e088705e38341c154e165d052e875d4633a081d060e9806c2fa6799d34d993ed43c2216b504c67b9870f420c5ed730eee84162a1fb9043cb19842f260c5f14d6b81057781c661d7d085e35df42a7a12e1982b3cbba61f1b066d87fec2a4e92612ced827db24c31e0904c997ddc14120c0921989370c2f3ee7a10aa182d243db609db0eed82f6c12360b1b064d85a6c2f0e1e47044382f1c1a0e0aa70b2e829743aea319d040e85c74c03608d30be99548cd36621a1100185cf4131a1e11136e7be86b86616eed7d0c58252f4209c505e287f3cace61f4ecbd0f1e854f41e7a1ad45878234f4387a10b1771e87f74287a18666970cbf74377b305676ee86aba616ef062fb2e85ba8209f6e5d0c78247df248510f8e85c744f3a675b253182d24b3b660293961858bbbb4381a10b778317c3b660b4d5ad0bd68612e2563adad0c27ddc342179f3059906ccc9c61f1b26a182c543f7208791768858bc159e0be114c0879bd0402660b2db678686c9a664e329eb9564b03430ccd6f50afa86c9a64432ef50ee2843fde1db3535087f3c3f728341054896b6cd866417d409069a86141a64d32ee987c6c3bf60a075a50b328545420a730bb9859cc3ee61e8b0b358fab48e01a2a19f56820041802470f4a5085c6460461d810ba09ec6b99431fff05ba82934aae5b4a18b95b12843e5594a1cd4091c3bc943176b0475b12862ce61d7305399202b71431db35850762862a861e430521855643f261ddd0f8c8a7036143a0a114d6b8105664217f6d050c7ffc4626992105069934cbba6441b0f8d8556c19b60a075190acc85024215f7325b82c54c4e60a4d0b9587cac2ce61d7304f587c4c2e2615a30f51a548366434a930b0a87ee54a42b620d190c7ffdc08209590f2cab484149a1623065e9ec4b5a43172b0f95859cc3ae60c0b0bf99402b2a430beb254e9062b4a4360b320d987c6c2ab60cdb05039682b32430b757a10ab885a2424a930b0a87ee56c41d121c090820042b466e1b370b8760302431777174182a44fe4241333ad0829435c430a0d0f518568c9a0251e6db10c3004132664d32ee990cc49b861f1b066d85cec3bf60a070b13830241412570b355699a2c1702083104108770483e237133f1987b6c10b2091b11bb85e1c3fc60853040e7d0863e2616eb0af5877ac648a167305b987dcc18161fab05f58586c3b16080b2805b80843f7238fd0bbb9934cd995e02184c99b0ccc1ba65a12428904cc183a171d2d078234c14661f930aca82d8c134a0b32cbe0c2fb43bea0be11ce89d6cc14e9fbc194e48afd377830ccd31e992cf59781ebc190ab87e4b578354d304fb72f06b86609f6c5e0c248c2a460b930ecf8597c199aa9c10fc282ee5bb81fdc18f9487cb43ce1ddc18400876cc3c2616eb0af5877ac2ce60b730fb9829cc18161d8b04059402c101e0cc50fa285ebd84820b6ed4e0c2ee5258258930ed98784c3a8a16eb0af5877ac2ce60b730fb9829cc18161d8b04059402ccba6080ec760c7ffc3d6a9d410f118248c2a460b93044b82a5c14ee1e7705a78787c3b3e16df0fef8777c2cd2f4c104dca4b0610f239030ee7820043b661d450f0985bac2bd6167305b9829cc3b163fbcfa60c75141772e7410f5982a546c02172704538246c3e361f130fad85c6c2dd615eb0ef5859cc16e61f7305398302c3b161e2b0405b3d053e82500b040767d06c9c65bf30bc69d4b39e830b9d25fd8203cc9c65e0f65a085d7bce831db30f89857ac16e61e2b25fd8203d9682175f046697cbb96830c4d33fa62d0615220a6518019ca6c8e62091b0ef19c18c6f5183418466982cc93e5bd4198a185663ba830b4d3757675063ffefe810f418260c2b061793068b85c5c2f6e08770f278307c2d3e0cdf0bef855743eba09df0b3482ee50f0231030a9787515e8821db321138a6b42fee176b0475859cc3ae60a730ac5858ad6482f2411b0085c9c114e0aa7048d87c6c2d361f5b0b8d82f6cc9c66ea1177f82e74d6661daef920e09059301b2418400833143e8a1daf0ab7b0906f1fe0958c120d938c3cb2cc410bc6831343abe40d732697310610026d6318967d10610020c735fc085fdd10820c230bb5823ac2ce61d7305398302c2fe6162b10049a38b1083178d06269289c3abe6db7325b781062ed608eb0b39875cc14e6689adfc0c20042d8a156d53c08308c2ed608eb0b39875cc14e6158b0b159f58b4f03178d2a699babb0f0316390ed98a6b42ed61f6b0475859cc12e61d7304258562c2c5609eb68c08273c10f2e9810ea287c4c1546273104ac953c419d209e90bc6831343b5e1d5f066285c94be5e55cf04089938c514209f130597a6062fee0b4516e6726068ea2178d062697cbc3abdd181d0c089cc43eca3602d0c0c5ba4dd560ae504ac7fa063ffe45af0aef82f7c3c2e09170edb82edc189e0bef0bf78227c11be0bb9594087ee410f2092f794087b3b35031f190b8c87774fa4e2cf90fd57ca063a8a78f6d940c30043ffe7d5f2c7f876cce5fe9f010f54878542e2a0c6921d782fdc3db609db0aed8776c168a091b058d87c6c19362313042d856ec2e360cbb3915977ac5b9a15af0aaf824bc129a0a91042882f8410220b4105ac822e43b32ca00cf80c264c3ffe9101060aaf40417ee0b452ef58b7342abe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa510b28902bc16522f1cd2d8c30243eb60cdb048d87c6c3c3652aeccd8c300412ea1e750be0956cb13639b310549876cdc3620b037f58786c619b61f1b1b4087ee55161feb18f0482f0c18120a095258a72c5a562cab1048d8781c3e0e1dc70ebab6ac43b861fb9357095ff490a1dab1860087824a41269b334b872ac610b609fb0403b74c4d559d2b18f6d8246c13f608070bc38791cd55a165d04188207339630bc36a5887b6c123608070b638320ccbe5d4b1ec58826e43a8a84b0d258c786c7f8249b2c258daccc3f5eb8b18f569a42bb1631e0939db9ab84adc1a8b18f0482f0c3eb60cdb056d8246c3e360c9b0f6d8781c3b8e0a5b0aa38581c138e1dc3052e85974190609750f3ab1cc417da1df51ec882d238e631d75290487cd45e3a168d0fc866cc63c12152705939bc443e36169b0aa385b6cb7c193318fff8785c3b6e1d450ed9b34c3fa6317575e98c5ab51d81dd3186008782410621dc11a28734c63ffeb9315298824bb6a630c010f048786c3db67642d298c7ab4a3ce2313278b7e4c71d821756dc98c7ffc2f721ecf040087ab4a3ce23130af582dcc3b1609590b7487ba49c2e1d80c098c2a447df20a50df18c29d46e261f350546980435c630c010f2e99b8c3d1a1efd0f9aa004418b20b3d05a08d24c95b60a193b29768c63f5a1596cd18c7a2c2b1616730eb987eac11d629ad0eee748c6a8e21f1b0b8da10c344631f1b3659708c6ed8654711b0087c6cda660a074e087b0c63d16158b0b39875cc2f160c4b0fd582fac11d6d8a10411710c63d2a7292c218c281ccb429c10dc18ea9443d6609150f8a82a543d2a3601063985c9c3e4e08a705538246c16361f1b0b4d8216c3eb617db040385b1c1476097b0b8d8231c17b68f510bc6bef4412ae8ec178287ef47d7a215d70f4bb1544ed85ebd185dcb2f4357a3f6510f2e72f463c128dd1054782d3c172e8ec10ec79a46c121ee6510b28829443a8ac651184e830259ba30ac923706374795a2a5d17ce88335d1d8244330b2f697463eae8ec122198317bf3a3a1d14760910ccc9c616ef04fb87514f23623131b04bd385c022b8d10f376874618020a5755688565c85fa155732ce831343a8a23137c008215df5a20b4104e085b04146226011d548c5b3f5a30c010f0485c843e42ff910ff86ab46168ad4d0e568f3d44ed860a570faba33442b2e41f135998315c10ae08454100883cdd7c216eb0b3987eacd3e58cd185a29db0c14aed4d191898d8245b9af4e10fcbb804418aeb8d1f86888024181633430b3987a2c2dd69850f868c797517221f7136e985c4c3e2609310f458558c2ce6178505f582e64a03a739ee7a8ddb0c19ad8f51e1a88248c2a460b93053b82d3c3b3e1e130b75859cc18160cd74760875142cbe4433432883334dd42080f0597880242b728b90e1a8c20042c12b95104a8855443aa20b5105448575c2e6e17b70f0085c041a121f092161b15463d2e8ec12219832db72a38e5104c185e4c3c9e169f0fe185dac11d616730eb9829cc181617f30ac587d5d1d820c5f2219a19442fee0b4505dc9402b1ca30bb95b287d9463b7a1662db28fe94445e61d4532d9799462cc21d456328cb7343aed865186669e82bf4a30a8f04778295d1d82591b0b776a9471522f791066bb894417720a570fab929cbc4a3178d6d4887c6c2e360bb9052b87a5c12ae0b970fabad1442aae1d4526eb6d14685fa6a930ed987514b995a4518b9e82b543bba0a75064c85f542ef998518f2c87c4c2e2616bd0ebe87773e0a30c010f2e82f0c18aa0a550fee828f48a36151effc8c30c45239bf91ba5993df4f3b99f91840587dcc3bd617136ec887c4bef230a570f4bb9e43af230b451b0482dc3cf231d4565c869e4615f615471cd0829743c12099329e98e84415662246e5c8c335d07218b918b75857ac3bd6167305b987dcc14e61d8b27d960e463eae159705dca7643bb2308e31caf676475b221db3370d6b64610021db316e688c4c3b02360944c8880241816160b0f05859cc3ae61f730bb585bac18d6081b1697626462c1208f10fb8854c42e626dd3213587a2c2b161d8b0464859cc3ae60b730f658572c2bd62c96fb48c582411e21f710f68854c43d120c0b0b398ade46fe21ddced48c78242bb615473cb16aa4612ea80110f3a62a4618021e5d4760aec443a821f6904748575c151e1e4f05a787e04107a163d0ec7833343a8a0bb97f88875dc2cc216130ed9be245012208eafc48c2f0c141a5dd30f8d877ec140e1ec70641825d43ffe0a2305ea82dd541230a4d0f95a02467a6251e6ff88d026d5e221fb904879f46c8f35af1191898b735e9c2090f700887c3c14cac71105489a66b8e233c3f0ba2a2044161dbb118b04a4c44151217370bdb829dc196e0ccd0ea282ee49b6d93118600879751782ba11062a829542caa08ef0b4f821043fba0a3d2d318547d62221ef70aa282f0c1772409b44889774c3e360a070f63831d41906419b7888624463f72f111aced828bb62231e090b30829d47f3a080706038281c2c0e0895043c8246c16361f1b064d87b6c2e4e179b052d8551c73420adb052e828243d9238dcdd08f6f843f0a089567f0833351421ca118ee89f0631423bea12a38996843e36171b0503ba0453821c211de08823dc2e8a1f76de08c7d14198a1f2ece08c30043c1209932099921443e3a171d0fa985fb416921edb048d82e6c10b6165105289dd84c9e5e8118600909dd2f8268eac408c2005700209e90af493f743cb1e011c1009cc8b402320f306719437300230c010f2e85cd4b379dfe18f2c8256411320c993fea73f862dde0c5f0ed982ee4100223137ad0827dc3e8a0cc50f37993fc2d5ddbe18ea282ee597c1ebe18ab989084a29dcbe1eed0a4385a1c216ef062fbe3842c5e1fb97ef09026d5781fde1d5e0820047df264d32ee982a443e36173b0abdbab85e9c2e1e10f458762c2ce60b73060587fcc40121f710478824c516821e6f0e9885cc4b1ba0ad10ec07878618021e593991834643cde0a6545a09ca6c3e42) (ReplayFast.packedGroup 6 0x23130fb8823c43b021ed12135780a6123a5d1ad014c5bac2bd6167305b982a2c3b1652c2cfe4c22c4c585efc9851285c94877a1d66c7e4c22c46a7df7c98f5187c4c3dd609730f7982aac6c7e15cd0f7687f437793178d23b976f26155e1dd121567af26d2660a6ed5e4c7515e791cbc9848a85ecd5591f3c9958b87d14198a51d30b878dabc1a1dc3c98abb82d144d1e36012689a85233b9308010fff87ad5769215935164879a412d215690eb482da43d1e178f04278593c3b2e9ac90bc683134171e20810f458762c2ce60b732361857ac3c1e0a91576497cbcab9e719b0ff08bf9b5d93157705a289a3c631e26f70b8982a54ab9e719b0b878558c3fc20be13c579536b35931d4510239474b559309930f0d85c6c12361f1b047d8229c6c02395ad164c20043ffeb7490eca82e542f2a09e7059b8263c163e1f1f054f830043cae669d0bc6831343a3eb3490b7b82d153a921db516e6878ac6eda0c2f05b9a13842bd60915054a8d804e3361713045387f8417c215630bb187c6c14de171b3c5782d036e931fff7c98bed25ce93f0492ceb85e34f95e0ba6fda4e05253c91bb498400a3524172a179541a48250c3f26213d0eda6cd27c6925f2f24159938bc6930c4d0e8f9573cbe5d8349ba1983134109a222d041167526b21e73b7621894fec762d8d498400be5243f260beb0b3987a2c2dd6de4904b488203f29309430e9282005fc9209690eb4827643f16084b0b39825cc17d61f6b18ae685262aee0b4516cb605271d821e96ff24ca8c5bc91be49d8008565bbc931d4528f3679263a8a74d6f724c7ffc3f2609432c7982933ec935dfd4b2487e4bac935f2f2b9b6592616c61fa55a246992618021e090ba8828243dadba498fd5859ac2ce61f730f4585dccfec58a498400882043cb2d2498f7485ba49fb9e2498b348be3c8865c2498aca88f2c1171fc49853985dcc2ce61f730b75859acfdb9cc498681b41231893a8010f2e7d126c7e641b2da24c28741665d449860082a8413421e8cd224c7ab57061c449a2d78235b089345af0b2b7e1262b5ab830dc24c300416824cf70f9a8be7414b5c8498ad6916bc15adf049868b8225ccb25d0498fd6a750320931e5d04c98788c2e461f2304518328c3aa60c970b3b8753c2c3e159f0bef85f74187a0c530f29bee243cbe87898681af4c3f7131e090f5abd5c4181e9209049882c0d8b12080705038246c3e361d5b0f6d87a1c14b6154756c4b77c416921e9518496b62618021e0904c4b4c24154240af0fc887a541392165ce2c4c782571129e8904c4bc625031236810f8d85d6c2b0ed308f8c4c3004170281891b4087c6c2e361dfb47b86062613721fb90b9782d15b8119e898f0482f0d5c12ea89059487ca414ba15470ea387c6c19361ec70a938596c14a2089505498320bd5130c010f0482d243db609db0aed8246c16361f1b05cd8216c2f0e1e4705ad85c6c14ba165d524482e0413420aa12057829d43f2208795e046922618020c7105a087cb59ae1b8898f0487acc122a0a950f4a831cc168aeb09048d8216c13f61e47052885944815e0b29478482d2413b60b1b05ad8261da6118f09860087824139215e10ff087e7416820d1b05ea82c6c14ea0b5b0f96831c3d6131e1b0ead879ec3d0e83094984b4c26c3660c70c984c30043d42158530d9829c3061308010b048782417920989059487ca414a20c5b052d8596c16361f1b064d87e1c3d8e1d470fcebf82414421fb10bb7876b441e69f910b75859cc14e60c0b0ec0880243d120ad105b87f82618020bc305a08320d1ae20974d704c30043c1209750f3a826853412091b0f23829743e521f2d05a4831c4407209dacd04c30043c121e1b0f6d82d041692cb710be0891432413ec0904dc87ee42e5e15450581b702378131df50b08770263b661dad16e67b0263c12f7f10f0d8346c2e36091b058d87c6c10b60c7b04fd8201c12f636810b2887acc122a1f15054a876142ede5c911836857842fc21fe1056482f3c3ebe17f90edc82f543f5e17ad04ba87ff48f95f7f18600b93c43d6609150f8a82a5418e60b4574f8b77c557e20b413ef088c7357e33a693ef08300414a216510be0829d46f5237ff0b468246c3f3a1787040e777c63c12080706038281c12360b1b0f8d87b6c3f0e0a5b0aa382d2414a216513f1d832a417c2081d0fce7a7c713e20a070f8d94abb13e30c0140f882d044d560a5b0f8d87b1c1786509ac0f8c5d042bc21651042d8316c2cb6091b058d8326c3cf616bb053d8571c3a8e1d850bb7a6bc42f5a0b034fc8bcbc335e30bed0b6a8d1743f3a0b0d053a7cbc610020bc30faf8330d59e217f90fd7baf843ba247cb0ec085f943e620b70d678c30043f821631051c87ebc179e1db923e5793c63c1236810f8d859ec3bf60a070f63b4dc4c95e1db305a282c0c3b5aeb713570a3dc42bc216510b2d8326c3a8e165d0ae485fe43f5e0ba3281587c4b1ee30c0105a0b1dc414a216510b5087f84de11c7718b2d8326c3a8e165d05f682f546bf1eb7185e1a2dc596e361e10f0462dc614a216510641a66c3a6e31f850581826b41772409b20be85d143f5eb80175f08d8247d2e500ae6b8c29d51ae316d5040e7d5c618020bc3673882254152a1f450b628da043e36171b0bad8336c140e1ec70641825d43ceae1710bf882084a661e17186008782413420b410be0859442cb60c9b0ea3bf70414b9ce718fffa26c43d661e9552d8a76c414120cd167d88b46d0f62085b062d8296c2cb6091b058d87c6c19361edb0afd87e1c140e41f10ea39accc2ede1faf0b2282e8c3d5a0ce3068985bac3dd609eb0b39825cc3ae60c0b05a585f2c15561f2b6438820c4d55a0b7522c0721c62c121e0905a4ad4c417921f290ba087a243f3a1e250676820743df21fcd05ba87af419a9cfb18f048786c2e36091b0f8d8216c2bb60a5166e8859430f632d1b042d8296c12361f1b0f6d907c4d666176f0fd78591417461ead06718344c2dd616730fd59068417726a72ced8c78243eb60cdb048d87c6c14b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a0b50ac625663cba0a914624ab8c4167a0bbd5f186856610020c010fff858e41632175976188296419d20ae904f487b3c3b0217d905109db8bccb31fff4098824bc1632ec310f2c6e9663ffecd990bab87ffd27320bf74998a916410b60a5b048d87c6c3db60cdb0f569479c83e2fb19118985bac3dd6096f0ad7859cc12e682010fd5879ace895a4598600829442ca2c8590f8887b6c1682091b0ee099f2b90b30c010f04829442ca20c910f888ac73c0b31e1b068d85c6c12360b1b0f8d8216c3eb60b5b7bcc82654c7e6cd98fbcce9125e73208950f0487ffd27320bf70fa285d5c14a216511836832443e220ac945ccc79c42fe1f3998fffa4e65c7321756c9ccf2c652b31e3998fff82fdc18120a094998b3ec37b330b75418c82c0d9a62c99966ccc7aa43ffe959905fb831a42ead95998ed6a2e446c1223130f8985c4cdba60b630fb187a2c2ce6389ee4ccc7ffdf132819905fb876b46c122dcd0fb887cc49df58199c24c8302414120cd10fff85d5df632cfb10ad7a54645a361f1b042d9a9cc140e091b0f6d87ab4174641f111899479d7002096f0b7587bac13d60ce30b39825cc3ae61fab04b582d2c15561dab0ae587cad48a20a4d445498d2c3caa0a590f7c87f3455be1e250af6612663ffea898fc4cc7ffd96320bf76b8ca426551331f5b066d8246c3e361e1b4a8c85d5b21331fff0604828242eaecfb14a8c8b46c3e36085b048d87b6c3d5a41f15c00b7f8412ddd7198fff856bc2eaefb190fad8a204f765fb1986048282414620c3167d891d856a61cb199004876b4181616730b7587c4c2e260b630fb189e3b06330bb90fffb546417ee1f450662825bc2b5e8d198581b7f843d5a8200ea8cc2c0d1a519519852d8576c18021e0905289b6ccc399b919f48caf86419de9118f48cc323c2f1e86190639be865e8920c955118644663c12be190ea4b04662c261db30581b87a37c33e219630c83254c7e61f1b0b8d8281c118e15273eee92ccc3ffa1db3410c71867f43286198ed9b0863f4331e0904c9afe442eda165d0f238551c12361f1b0f0d85d1c140e551af10cc7acc18e6c2198581a08663c1209935bf485db43eda08ed050b826dc2b6e178f0fc7877bc163e171f066f85b7c14a609534ff48791c128eafe9048d82c6c3c361f070ee385c1c2b8e0bb90ea2a34a43bee0a6905ab94e3ca01d9fe98fce826542f39afe98f238246c3c36443305ab6dfa7abd21d950aee8279c166e1f3704c787dbc19de0c9f04cfb2fa558521e56e5f4ed7a4c16641b30f8d8556c19b60a0705dc87515bbd21e573e65b98a3bbd316f70bd68795dcc523e031f4b880244119b5e98b348795babd3080170f4825a42ad2088f05278553d73d30bb90ea2829643d161d8b0b3982dcc17d615eb0f568ca5b23d317ad3713787a62c12a6e90f62827142b8a0ae70f1b854dd5dd1eee98bd6ae0c35dd38ee97974833db1dd30b45522487aa4177208150bd692dcb4dd3b2e90af385cdc116e0aef0b4f8767de5d21ef705a282ee51a51f2e98534a912365d31d456974f13a4112e0a770f3b8787c919a16eb0af5877ac2ce60b730fb9829cc18161d8b0405a912414d2080f05dc9e9cb89d31e0904c9a82a42f8a1fc50412830942dce09370e9b85a3c183e0b8904248594c2aa6ff690b348595bfed30bb967b48595bbed3091d059a87e7499660a74e7b4e5da42cc2400b0ed68283578519769860087975c4d21e95044a821e43f72082f469482bdd1cd2996952b48246c3c361e7b0ba382d049666cd69059e82b5414ea09a10ad0826143d5a9568e6b4c797415fa08fd0f56856152ad3690b2db6831bb4ad31e5b0fad878ec18f617c76ad48282332d31e5d0b6a82f8412ea0a754454856f502d2091b063d85f1d8b52ea68c0b4c5d1dbcd2c0690fc8779a6726217070b4682c6c128e0a5cc734c201c180e1607048d82c6c19361e1b04ad82b6c14120c095534828c5d4d3b8b106576a9a618021e3105a0825e43b620c6f0f5696db3c4d393a9054aa34a415ee1f450662831bc195eb8a90600879759f520975053aa22a42b7ad069048d8216c3cb61f5b0f239873414a20a5d05f085a843c6217f10f969fcd3a0d31e1b5c2482f84c39ac069862d8596c16360c9b0b838751c3fea0b0d052e73ea618021e5d0b6a82b549ee6091b0f0d826ec2e8e0b41059e92ccc1442097d057e87df4ffaa1ead065ca08048c16082ec9d4e8ea51a520af6d1d4f66a41236085b0f2d87d6c3c760c7b040385f1cc8e261cd050482f85ab531e3162d482b542cc650b6e2d4c797412ea88a955e899e83b3530c010f0d8756c167609bb0f3d85d1c184efaa905a085b5417c261cd062d8296c16361f1b0b838336c140e0c091b89829d469261ff5059a85c34abe6c6a98ff19f96c3ce1faa98f2e82885a9524b336654829d415aa0b3d04be82bf411fa1f7d065c856143d5a082f0637a08046eca0b192db6827a45d5dcca9860085a84134239910528752a6140e16070f8d8326c14b60adb2057830237153080705038246c3e361e1b052d933db11531e5d05e18dc4c12ea0b3d19bf8320b41530bb94f948799c17aebf29d224859a4172d9f298600878241326ea296294879442ea21f510fd3821dc132e1669469487b5c2fe21f5b066d8246c3e361727052d8e68419da1ded0fa987ab43c6651e70b75859cc17d61f93669485f5c10f26470e694c749470b98d298bd68d824462608017a709b86d98521d80e294ed8a548921ea904ca87854192a1669053498fcc3e36157b0463a04a42f6e29ad0bfb85eb5c08181298f4b8565db81217ad0fcb8d82446266dd34100bc34418adb629868bbc1243d5ada28f314d643c6c02e810e314d77f4d60216730b759479bb4531fff0506a8243d4538a290fd3ab0a4174d8a29e914821dd58521f56e914c283538521e5104cb859843dae17ad5e14c8c4c8836a320ce14eb0a43d2ec428d614c59a4cfe5cc29fb48856a41352200921358302c745216731db8710a61002a4490f54859a414d215970bd69b86c6c12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x159537bcab41417f20a8523916b4168ce61e5ce682c797412ea1e750f9682f543c62a5392196879c43cfa1595054282fe3b20b1fff77fcbc4143b6e0bb70427afbe3e20b0c010f04bc0143ca217510fa8823442c921dd70f9b856255c0af8b90f5b6b81616ea7bf3630282a546c021727048d87d6d8972f138e302c265c3a8a0b03353987e35a80ad51904c987b5d4c922363046d8336c19da0b1b0f8d87ab414f61f87052d9cf4ca3ce432d611c85f4c106e17f92d65828dba80b8d290f6b85fc4198a0cdb051b87c6c14b673d30f56b08e411a651e72165820dbe00bf2395ffcbffe5400ac2310ecb68017647287f969188795bfff31669447c6ffe6126e0c8f0677b3de3dff308010fff82a042d021fa70b738785de472c7f90b34a83e38ff3fbf943fcf10c511f1fbf9e918a23e377f308010b0487ffc137216950f4ab37e41502168104b08758416c21fa70f0b8f88d11f21fb90bb38751416061ead6314737e63c121fff58fc8794414921dd70f9b82edc2c261d4505818265c3f720879041b85f5de3f21543579c7c7e7a5d21eb6d8fcc2005c9f2c1f904b4855a51471c1f98fffa7be4122ebef98bf787c7d7ef19ef9860087825b9f21f610470825243bce1d895e7c8305c2f4e08790fc882d9c18b6165b0aa182c6c19361f870ea3875141606165d040e87ab411a6fbc1046a87ba4a4a5bcf9b26785e9bb9f3cf79567cae4643a3dacf9c47c821e4199e1543058187514c75a0822f27cc20043ffe1e8104c08219c126eb2390edb663e63ffe0bef06668295b91f3154d7fbc623e63b2e1e5705d387a5c19ae1f5767bc683e63d2e0cd705d3b3de3fef31fff34666fde63a8a1db30fff85d5c16068e38e7bcc30043c1209937f3c85db43eda08ed0bc4831243f3ea1790aa6adce43c8e09470aa38751c12360b1b0f8d8326c3c361d5b0f8385e6c19b6165b0ed9b85e416ea0b570b34875141606ea390efbaa5e4112a1f450b2882944eec216110be087c443b82df6945cc6a5e618020a090604b512416820a315c58826bbc2f3911904af685e702f20ccd05ab605e75fd2b738ff3cc78241326e4b90be287f14104a0c2505c4821242ca615530f77b32e42f1afa79608c857bbf4f30b750b2b859a514f20af70aa2876cdaa318a798b30a09e43f0a1f450662831bc195e1db3468c609e7af721e95043c8233c3b660b030ea2a91e4141208db066d82c6c3e361f876a5c691e619a2c8790518832bc1746540b05a5825cc3ed64a36e43cc3005df72080706038281c12360b1b0f8d8786c2f360a5b05a0858443e221f90f7dced2e43e36171b066d877ecd55a0c08ebdcc3004e56e0c73435cbe6e43e360a5b04238551c2ca20a510f88a36e416821e1b048d8796c3eb60c7b04fd8201c2f8e0a090f2e820743c629fe962d485a34e6358db98600877042f820a09056d8326c2c0e0a750b46ab2e3f3730c010b8d85d6c19b6173b0abd8281c118e162755488282418122d1b042d8316c12360b1b0f0387c1c3b8e1f870ebaa9ae4d3660b410410820746e26df69635469ae63cba0bc32c7561ae63cba81312af98216c18b60a5b0b2d8270c12360b1b0f8d8326c3c3617470fc38281c3a8eaa91059e82ef414ea0a8d565cc20753fd1ccb98ed982c0c3a8a6a72da5cc211da9731547040e85973c9731db3425cb12e62a8aea38c25cf77656471f8b98b09a186371730c010f2e87ffc18aa0a55057785c7c113e08410a8f876cdde721ef705349698c12ae92390b3087a547f39ef398aa2b54635e73e4a1041173ce63a4aef58c79ccd8042a9a6d32db9cc78241326176d0fb6a7fa34e7338fd3991984b412b21e590e97875bc175e0ce9068ca8ce414ca15cf0bdc85c9455421fd8d19cf49241001c3398fff8559c17ae168f0fc78313c129e174f691c82c0c3a8a1db3511c8763c12daca38d29cc782413260c5b0b2d82c6c19361f870ea3859742fa61ec9040e7c4e618021e090ba887d4410121ed6d09cc7824132615950f9285c94114a0b4905ac87d4c13227860c71ccfbe51eb1f6398fff9a3343ffe17570b30a3d634c732009551c718e610021681511c85f9b7473080104c0a88e4196dea398581a4e6354731dad3fa9728e727321d76c51cc2c0d73d1f23985baae46364730b035224748e61606bf28c91cc547cb4c6b110d11cc7ad5f871c239854882d3414a1fc39840087ffc2c261db30681a1f643cd209690ab4875a416d2166704b38275c3bae088f064787a3c2f1e084f05278593c2a9e1d4f0f80a40e42cd21d96c81ce9f642aee0b450fd682ee43b2e3917506c93b4c6c021727048d8216cc3a6178d062682e3c8d26a148d3ecc2ee45956abc8c3ecf6f6419ae769d476076f6757b21f572b4ea3b0357b3d3d979ecaf4c416adf3d98fffbf765fa61d3d984b8b31243d2e0ba7052b82ee59eb1fdd9f0ecbb765bbb3166905348565bdbb3cdd905d6a11239bb30bb94aeca97642b5ad5d9a2d78265b2bb317a772ecc56b48b5da5d9e424aa765b3b20a573066916bbb3b3c9d940a482ab5a3b1a9d98f56b9d2393b3d1d90556a7923e3b3161d0b58854b3a3b3f84905d6b1123c3b317e704fb8297c156e1d8f0a8f8797c3dde1fe70b77829a42aae0bb97e6c87a543f7208790b1782b3c3a8a1ead0fffae0c5779251e730399acdc2dd609eb05ba859cc3ae60beb0b0d87cadec920a4cfe6ce636519b23601045387c6c2e3664e362186336789b21d45726c82ab4169aa8d8f26cee0c57792d648e26cc7e14198a16af0f568c914e05598d98bc687ab511b1a8d9aac99924d4f2188d9dc1887515ac92360104539924ced85a0d9cee48283b81b39dc90667603662bb608bb0edd82bec51da57caf7acc20543f4a315ce7acf68c57c918f598f5aaed658eb2b9195224829a5273215f6e3acc7ffc2abe16135ecc6ed6616ea082d702cb10a43ffeba59044a83254142a0d150baba4e643ffe0bf70fa28331412de15af732c8216c18b60a5b048d82c6c3e360b3b0f9d826ec3c0e1f070ba385aec140e1d755548a2564125e) (ReplayFast.packedGroup 6 0x97850b6b7cb962c2692e4d972c584d747292e5840087ffdb0ca1d9505ca85e5410aa1f37067782c7c3e3e0a9f0acf8340411020b5d046e8795c2cd2f9650f5a82d349d3a669d06268747ddaca16f759a48f80c10f20ccf407296db4163236af2e91603976eca0ba30f8985bac3dd6167304b98792c1696353f24796dd962c12f7c971b282fac2fd6167304b985bcc195615ab0b75857cc2e260b6369b2824242d6223a8e9b2c7ffc2bda4ad2f1b2cca5c3f2616eb05b1859cc13e61eab78ec858b3dacb097172b2b03653a92081152b28b7346eda719af2b2cb7347c05a56596e6830bc7c0684e0fcb2c247d9f4a0ccd0b7b876b56cca443316e68786c1a36171b06178f80c12360b1b0f8d9344c11f615bb0aed822ec6c02dbc975e485d15b189b665f5e48fa5cc75adbc904028802412f217454532b299410f20ccf251bbcd1394cba26579a2629962e561f2b0b39875cc17d609eb194b68996141ac431163f8208c2a861e4306679e0cc2ce61f0b0f4582b2c195616eb040c950cc652e0a59059285fac482abd40ec32e88e5a0ca1fff045b8227c3d3e151f4c52a7313a0cbc0650adb82b7d314ab8a4e032c7ffdef4a0bb7063b82adc132ecfa549cc87b5b9f4b096d0b30a8e13ef4b1fff53d28297c10be98a570ec69e963cba099349cca8e943b060b830fc187ab4462651e70b75857ac2ce60b730fd58762d4e71a3a5fad282c0c3d5adda54dc2a6313bb4b096d060782bdd779215976eecaa313eb4b1fff05ef85fbc17ee0b037b1c82ab4462651e75de485bac3dd615eb0bab859cc12e60b730634859843f56088b0ec5a7a943e8a0cc504b796dcc2b5d9ea5e69887ffd198a8a4904ac87964c25a7323049787b3c19d20d190ad7825bc2e4aaaa5040c85d056549aaa584ae85cf540520a2176526ca9618021fff0f679b6bd270a0b410f8d85c443b621f350acd87683d94b0c0104c982994db5e6c6149c282d043e360a310b3d8209c3ff21dd30b316e2963dbefcc50fcf6629612e20b4558528285c2f1e0cdf6a8c6c2976e4a16dd068b855743eba0b0314d6942f53462176b0475859cc3ae60a730bf9876b4dba5b725840087ffdc64a09690ab4875a42cce0c8f0f478213c3a9e158f0581a47a43d521d97128b833343b5ac3c8f192c7ffd064a1e17751c60c96160693990400858242ac21d6105b085b9c2bce0c970bf3bc1242f1a0ba70b34876b46c12da251e1f9479c2dd61eeb0b39825cc3c961f4b0fd582fac16960aab0ed5875adcc4a08e56b1287744174615e92545877746a7e08b1064c9f6f3ac4b0c797b628867bcc4bc62516e18867b8c4b1dd105d192a2d1f92d790ed12e4094c75a51e70b7587bac13d6167304b9875cc3c961f4b0fd582fac109615cb5812b9094b52609797c12831e419ce08b10671a80453f9263dcf212cf88c3f721767679c9ac03f04bd825122685d9bb04b09933750829946c026c610452bbf25d781b025847287b95db899025a2198b7343c36171b0bb38246c3e361fb9047d8229c6c0251e70b7587bac2bd6167304b982dcc3c961f4b0fd582d2c15561dab0eb58762c3cb20d195b628239c18f2c3c50673829945ab680d8e1e2c22c419c62dc3047285c13bb8b086d7124a8e13db8b51e70b7587bac2bd6167304b982dcc3c961f4b0fd582fac10960b4b0555876ac3ad61d8b14bc85d9c3f724d131b00b1b1488661e590f0d8246c11f61e475b628239c18f2d2c50aca8299419cef6c584588b6036d8b1dd105d192a2cc68616051a9f71b1690c25a9304bc831e5a58a6c6122708299411a60ce70fc98338d3f91d2c58b92bbf25ad0a1d67297387ba43db1fcc5850b826dc3bdec4c4ce62c765417ce08b705cfa5313198b1ead52627d31612daa3856a62e9e1485f994c5dc5c825b43deda4c5fe24ae313898b1fff0adbaee1411bdb8c5a78b9479bb18b0a65509c663177172cf78f462c7c5d6889a8c58fff876cc3a8a0bb97e2498eb4a3ce16eb0f75827ac2bd6167304b9875cc16e6178b062587eac17d6161b050d87cac3b16eb4517418a88c45e6f6497724829342b26d644f5a2ff9146c02934505babcd163ffe0a0d05268288b268b15f760a282a44c25a1f7766a2910cd1492732305bbb084492a5cd4584c98dffd0262085b062d8246c16361edb0f0387c1c3fb61d75382087d4c11a608a578a29cc8d8421f1458f048e65c88820b49325d857847405c1458bbbb6284baf9fe458b938229c154e091b0f8d85a6c10b6171b05ed910cd90b1d64584118290c9a01e645d11c8297c3dde1f9f0bf38555c2cd2b83105a682ab5e48a8a45d11c85bbbe48b0bb9511c87bbc18be17e74622825c42aae166904168584c16da0b450ec3942cca7f58c459aee876cdfbb1b445860087ffc3c82094104b08219c3dce09170b8b82a5d7f0a0aad511c87f9c12da0a670ed982d14a3ce3e977e24877ac3ee6080b531c6fe161772d7850ff3a8e143b661d450bd38598527320a66ebc2ef4c42f4d97858f4b859a5ddd1a7858b8d87c6c114e8f38fdc2c79b59ef1bb858efb825b59ef19b85d1c28303c2cc20ad6e5c2c7ffc2bbe0bdf046fa361410bd9385852d8576c7335a38584c987ffd1b0a0b530b4b825dc17be0ad70666859a520918d858fffb23e5330a1ec5057387b9c2a6e088f0fb782fbd64721669052b666163ffec1850f6e82774112e0a970f3b8787c3bbeb2390b348335b830b1fff5b4282b742dba0d170b8b821dc183e09df591c859a43eadb6858ed9bea13ad0b08010b048558416c208171e618759bf50bbbf905dc830043c121fff6c828590412c21f6104708338415c2094904338259c3bce09170bc0831043b121f89684287e14192aea390533833143e8a17a704288216c18b60a5b048d82c6c3e361d5b0f838256c19b6e0290f18a2e63a10bc4b90533829a57e0a17a704289c66c899dbf058bd382144e336085b062d8296c2cb6091b058d87c6c19361d5b04ad824ec2d760a7b0afd87e1c2b8e0cdb050385bec3a8e0a0906048597414bacd050f18a94e4865a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x616b048d859946aedcc5584f7875d548aab455981187ee43f9e3ead4a50691563c125c7732a982d243e4a15957fca82a4492a60a65062887d3c10de16e10aa1822c574922ff5519c8a08bff2b1fcf1f569102d5f2a94a10fa76be562fc224f7061c63e5619ee096d79746de57942208aeebcaefa54155ac7950f33a5a538f2b1e096dca855243bce9714edcac30043c121fff7aca855043c921fa70f9b82edc10ee1e7766ca87ad43cda096d0f6b876cc168a0bb90581b01939b2b0ab70b81b5763eb2b1fff574aa96543c46ff150eef696563ffeb99504ef87c7d4e29b995d24aa8655e32ac9950bfba1c53932b871505dcba853e32b0bb9418a8797c181e1e6d780a6865612daa2390f2f82c0dcc89be958f2eac255ed2a093d574ac7a0c153e1fdf538a7da57ad2a1f8f7d8a75a574d2a969584c782d3db629a695dd4a87cdc10ee1e77538a6ea563ffec29504ef8777c3e3e089f4d8a82fdc2eae87150fffb2e142cc2085ee14af7255792a0ad77f8a6f2563bcee714ee4ac3005c92a09410ef382a5d688a94950b81b3e943fcd9495df8a8299bc92bc495524ac567dfe29c4958f2ebfc542a7a1e230bef82ee5442a17030f2fb3e957e2a0c0ed84ac7ffc12c21fa70f338785c162e0c977f8ac2ee50629bf158fffa6c543bce1f3704c782c7c3e3e0a9f0acf82ee5ac2997158f8bb9c561606b444d38ac2c0c1772a214c38ac2ee51429fb15856f82ee5a629db1585dcacc53362b0bb9598aa48543d061717043bba853662b1e4f619c74c563ffe16170adb8237c3dbe8315da8a8285c136e178f058f85c7c19be16df510a85c0d5029b5158400b14542b020a4f0aa7a48538a2bce150f6e8248c2a460897053b8767d122aa2390b2f624563d6a1db30ea282c0c122616eb0ef5859cc3ee60a7306058202d4c72080f67d28335b9c2b08016b0a85a041a2e9214eb0afc85415ba17b7060f85a7dd42a17f70534a88e5e98a0c5ef50af28542c26f014e50ae1e243ead8a158b81a8853e42b0801710a82605242b0b03510a788561606b014d10ae4055802a09970fffb205413ae0c8f0f4785e3c109e164f0ea7a88e42b1e84150f36825b5e02a1576c20ae8e142c261db34c52855dc14d2d4c4d40ac76cd6bc9c8158f4b82e9d6029f0158ed9a6293602b1d450ed9bcb93202b1e090aa48259dd189c0158ed9820043ffec7e50f40879442e6e09b70edb87eddcfca0cb767d2988c54bc9e7e58f5a9bd350291c7e58600878243ffec3e50aa0879243f4e1dd705db831dda7ca1eb572ec74f96156ecfa50f6b85515e5c9c3e584c9af7942ea6e5e4def2c7ffdcbca0a170bc785c7c11be1edf511cad7963f3eb8a57dc2a6293cbcb1d4552f2c7ffd63caeee504eb87a3c109e164f511c8563d9f4a16134c52855db63cb08010fff832042bce1e17058b8584d447298a5631cb3e9418cdeee5e77285cdde5c9cee58fffa9b94155ab2e57972876dc12da700ed372c7ffde5ca09370edb87edc2ceea2395972a8e142cc2) (ReplayFast.packedGroup 3 0xfb553128a435361ab7323045890af321ab08010f0487d3cfec616e90f74821bc3b020a65406c828849c2e1f1b0b89855ec2ac617851f6e82ca414a225e9256d7ed5688661fb5043a8786c1a36171b048d82c6c3e36085b055d823ec2b7608870aed822ec120ecc5530b5825941122c248d6aac7a2c3b16167305b987eac2bd67edccaaac7f3c68863ead0437a52843e9e17255d2aa9955dcaa70d3221987ed43c360d1b0b8d8246c16361f1b055d823ec110e15db045d8241d98a9ee558f048216c2cb6ca55048d8326c2fc21edb0b7d92b0b4cab09150bd98d8055592591add2ac204594aa64712219b2f25f8a9ca558f2e8216c6d12091b0674830642e8e2081059e825f53461fc55a219821d43c36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84f0b278753dfe29c1d58b0487ffdedaa1e5105448219c2bae1db70fdb859ddfe29f6d58b0487ffdaf2a1ec504e2857143b8a0ae70f73854dc151e1f6f0477877bc17de1fef040f8287c2c3e8a450f5a82ee43b660b030ea2a3e5412e20a574c7c859a5bb8a1dad5c18ade55f892b45556aa8796412b20d19586a821bc2e8a95552689829946c02) (ReplayFast.packedGroup 0 0x7ffd83aa1e6904b38775c111e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 8 : Nat) ||| 2 ^ 16 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 212).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h16, h41, h65, h85, h87, h90, h99, h110, h113, h121, h123, h168, h193, h207, h212]
      rfl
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
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b42 b43 b45 b49 b55 b56 b60 b61 b84 b96 b103 b106
