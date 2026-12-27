import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 91818818592899)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 24740957888517) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316511015053) (leaf 97316511015049)) (.fork (leaf 88520417976457) (.fork (leaf 97316510998665) (leaf 114909770817673)))) (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782210711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 13745439023113) (leaf 48929945346057))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 92919941079177) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 24741897609229) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)) (.fork (leaf 103915460010125) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 34637770743823) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751766697)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 33538661834773)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702322573477)))) (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 135802505322675) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 57730333745221)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 128106595147913) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59929625469003)) (.fork (leaf 59929625468997) (leaf 59928551661581))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 113813078204559)) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 51132995510293)) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 135804116164807))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 136903762043081) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 1826911)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 53332555800657) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 15504007363) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 56631493189671)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 140203773452495)))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867093) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329169461) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 136905775456441)) (.fork (leaf 141303956283609) (.fork (leaf 136904835801273) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 16846315739)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4292895)) (.fork (leaf 4227365) (leaf 4243749))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4325687) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4309319) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))) (.fork (.fork (leaf 4211027) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424073) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 4407731) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4456935)))))) (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1925131) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 14698332214) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 16309125196) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (leaf 1925211)) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 1925235) (.fork (leaf 37716295688) (leaf 37850546188)))) (.fork (.fork (leaf 37984780302) (leaf 38387613732)) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 39193231434))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39595999320) (leaf 39998783592)) (.fork (leaf 40133034092) (.fork (leaf 40267268206) (leaf 4964915)))) (.fork (.fork (leaf 5046837) (leaf 5046879)) (.fork (leaf 41478251061) (.fork (leaf 5128809) (leaf 42149421623))))) (.fork (.fork (.fork (leaf 5145195) (leaf 5210739)) (.fork (leaf 5227125) (.fork (leaf 5292669) (leaf 5309055)))) (.fork (.fork (leaf 5374599) (leaf 5390985)) (.fork (leaf 44297167421) (.fork (leaf 44834103871) (leaf 5472915)))))) (.fork (.fork (.fork (.fork (leaf 44968337983) (leaf 5489301)) (.fork (leaf 45639508545) (.fork (leaf 5571231) (leaf 5653161)))) (.fork (.fork (leaf 5735091) (leaf 5817021)) (.fork (leaf 48458424905) (.fork (leaf 5997267) (leaf 6079197))))) (.fork (.fork (.fork (leaf 6161127) (leaf 50606170703)) (.fork (leaf 6243057) (.fork (leaf 6259443) (leaf 6324987)))) (.fork (.fork (leaf 6341373) (leaf 6406917)) (.fork (leaf 6349397) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac905148209452d2177d1a448dd443dea0b6b05d6858cc16e61e71043087c2252d3088913e487ba410c20dd9068585c2c3e161633059985ccc12e60af306e5823cc14920865043882254121208e505f84dea618020ddb05ed85f6c2f36085b052d8281c160e0c5b13388a6a6168216d1055a825327d53080105d485ea43c2a17151ee88b80415e616f305cc858cc12660d0b05c58276414420af89f94c20041912082517a489f244ae22c29062887b44159216c904d085e045c020a330f1985b942c6609330f65837ac171608950fa182ae419f12c298600834c417223c5105a087e6c10b60b07058e835326f9317ed0b8949f2610020889064487f8c184216d1055a85e04129a0a3306998341c2c660b330bcd87b2c1bd61ef3044d85d6c1a621f910564828a4149208651464c22543dca20c98b898fd261b061f4297a4c200418023a490bc0830841732257104ec8342c2c660af306c58b92416820b911df8834c25c931f9b042d82c1c79113a499ec485e7254930c01055085b842ec20ce106fb82d04104a1f9b062d8216c14b60b070bed8353c1002179d1b4485e047b130a330f99858cc11660d0b04758376413b209e90bcc823726d130b9904ec8342c2c660af306c58f226116a3bf104a64d22610020c010bbe82d0c2c7e0a3f0fff85ffc1bfe1eff057f823fc3efe177f15388a7c42dc217610670837dc168237510fcd8316c2ed61f6b04758216c14b609330599822cc160e17db05c587bcc3e661781045a825341a9e0b991df8c222419120c510f6882be4159216e50b648292273e32cf106444a7c6191224f10b6882ad4129a0d07058385e6c10b6175b05ed8d20459e30c69053482b2249e30c010644895c469020c6905348f14415920ddb0bed85e6c14b60a07062d82a346ae30c3505a0495c61802175b0fad85e6c10b60b9b070382d044ce30c3505c882a3254e308010600830141a9e0df71ba882dac3ed608eb0b1982ccc11660d0b0f6587bcc2e561f331ee882fd42f021fdf061082e6416fe0d7f04bf879fc2cfe24b105a083384186a0b9105468381c10b60dfb0536827d249630b9b0fcd85e6c10b60a070f9d82c1c16b20bdf043f836fc3d7e0abf045f8c4c42c620c31054682dd41299313184d0820942dbe0ad90f1f834fc167e173f0f9f832fc2d7e09bf0bdf829fc2fbe1f39045c822543dbe0b7904188277a4fa316190b1c4ef4611ba2bd18b8987dac1666089a9ee8c2224175217a905244974674820af29ce8c2ccc2e1529d185d285ba4112a3ed18f658372c2c660b3305b585c2c6ea216d89168c5d8c79a325510bf54b34613f20d4e9a68c58cc3d9524d19d6087b2a71a3161d05244a3462c660933044587a2c5ea3093906dc4dd462f3a0cfd1c484ed4612660caa95a8c292414a2178091a8cc84416d53d51860e85ab25aa3226104b54d54612ca0c2892a8c2ccc123539518b99825aa52a30b330f354c54616ca097890a8c30142c713e518b198362c15f1365184fa899462f3609fa9d28cdc845d012a5184ad8c9461ab6178717404f14618023f0106444d1462fba08131f9085f8c17c60b231fc8c218c2f252f91840085e7410b21f99046e85e0411d63d91845987cca5b230a5b05638fc824b231f9d04ad8fa441ab617870bee4fa4610260b9b062d8c0442f360a5b04318251c158e1793059185f8a4923294105644e2463dfa08dc9448c322410261f1d041482b2419e2081d05f2835941aa61e549188c7f343c593d1185e68b44610a208b09a88c20043f5208950f658372c2c660b33051985c2c13b23a1184d0821842f0132118b19829aa44230a6d05f14f0467a821eca9608c24cc17153411868c82464702317dd06ac82d0260230b9b062d85e6c14b6094705638ef867e420be295f0cfc842fc533e185a08264415913de18fde87de25bc3179d0bd782b343f52086d18a082e3c41c208fd0b7e8237416d6176b0b19824cc3d96090b05c582254178a28e18fbc8f3042cb120e199308225456c20a0f1230826645a812b619f308ab0474823d61840085e7416d63821046e8a7042f8209c106dc4f9863d060ac31fa0837ac103216331c104c986179622618b9987fac19852c6186d08d18618c217809230c3224178a1fc505178233c14321e650bec822ec19760abb0bcd8216c14b60ddb04dd8231c3f760afb059c8fc842cf21e550bc882f9415913aa19f90879525543179d0f658272c2c66093305b5836cc3d1608dd054887a0c3f713f218409830cc4e413721958082e1a4e4308330bc94ec8612320d191d104cc861912175b0fad85e6c10b60ddb0fdd82b2416ca16789090c5bb417393e21860087e742c321e191d10c2d04544317dd1910c256c1ab617869e10c5e6c130d2c2185b2835e268430a0105484908611b608b09c10c20042f3a0a3305b585e04738208dd0f4182b0c7e8217eb0b9e82ccc12560a750f10825d273830a5916a04a7062f3a2d41063e8330c14ea17eb0599824aa7583163305b54ab063d16093305f58330a798308010fbc8348419f124c186dc82ee417060a909860c5b04152120c18bcd822ea7e830bb905618dd063d16093305f54ed0615922b41859c87f6c3cb60bba9ea0c58cc3c952d41866187de41bd6163306c54a5062f360dda98a0c27e4171d214186ac85f727c831f9d04818300c2fb9264184e68d202748316331520c37ac198532418bce87df415fa08dc9620c22243fc61e6d04b682672508308890ff18344c16260a4897c0c2224113e17af05244ee063f3a08bd054c4ce061162218104fa4f606191208b10f9887e4415a20ac894c0c7cc43dea2181846d8fa0614b60bfa9740c7e7414061ffd0bee4ea06199a0b8305614ca06179a083504fa4f2061c0608030bee4d20618020c890f98822c42da21ed11f80c2e443f22370185a082b2418b62b01852d85f6a66031f9d0bad8236c2f360a5b04c382aec2c7217d9053e8240c2fb92e018400822241ade0a1f06af85e0414920d331600c2ccc3de5340184008222414660af30bc085fbc1491) (ReplayFast.packedGroup 6 0x39f49606c20042f3a08fd0b7e8237416d608eb0b19822cc18e61f3306e882f443e821ea10bc04f7d6118609830b894d7d618ca0bb892fac279413a539f59d7a85e7253eb17bd046e4c7d615061e2304a94fbd6100208890b28825445a093af58bc68230c2f7a083d046e4f3d611120b9d1a7ac37243e1124f5844487f8c15e6171b1be4829227eeb2505164a878446aea1f950fd48a7c42cbe34251d3a4b5d674820a329abac7ea4506a0c551fea8a6d454ea2e749f3ac58cc48692e759cf88dea42cbe3a758fd68e65254eb08010535879ac68f216330599837dc14661f7306818e7c418d20ddb1e2885e6c184208bb0bc0828e43cb20caf0fd6879c4178a1f0894dac2004111226350535859ac3cd634790b19824cc16660df7051982bcc1b1617f30fb98340c73e20c6906ed8f1442f360c21045d85e04147208c104cc879641a9e0caf0fd68b65411ca0bc50584829242c520af8931ac7eb4732a29f10b2f4c8d618e616731e1ac58cc2e66096b121ac7eb4520a2fd4941acf35445aa37d51feac2144151d2fd59b6a82e726fab08890fc88ed5475aa0df71a3c820946ea2290505b587dac2c660b3305b987bcc5dab22a505244db563dda26d5998a8367275ab348506fb87e4476a922d58fd68fb9279ab08510fc882a3c76aa0df71e4a828cc3e6616330459837ac11d63fb89daac301453e231550b2f48d563d6a0b409eaac29ac12d616330b9982dac3fd620e498aac300411120c890fd68e65414d6166b04b5858cc12661733057985fcc3fd60cc30bbe8b65414920a2905648f1441bb6179b0bad822ec3e620ca1051c4b65613da086512cac29c43f913995844487f8c520a0b9d06ce87bb42c3a0a1d1d4ac29242e260df304598326a792b3a1104004b25610021fa912b28a3944a2a1fad1f728301466c92f15960087daa6e2b0df3050e822cc19361712998ac22243fc60af30b8d8e814149125158400822243e3a1fad1f728b79414d6163305798ef9411621f5b12b88216c18420e070f4385e042d1a08610576820741bee16c91de28292277cb29451cf885a341bb63de58bcd8281a5bcb2fb911b28281c528239f094f2c20042f4216a10bc04fb9611121fe30519834cc2c660b33053587bcc1136290505ce8367471cb260505244a3963f2a08551fb24839664820cc29fb2c200446ca0a6b0b19828cc1a4a33659d08837da46cb2fb907038216c3eb608b092b2c300411120c890f8e88114151a168d061a82bb45b4a2fb90535858cc15e60a490b64820742d0e1e870bcd8216c17360ddb0fad82d04159229450568834c2474b0a491ed2c29c43e112da5931282a3c464a2fb90535879ac2c660b33051987dcc100a347906fb8a294454b08010fd687c242e121e710b7885e02514b0d030fe287f3c14321e790b1c87eec10b60cba9592c7bd44e8a094c9192c27144a4a0df71a3c8bee24a4b0a2506578bee43f5a1ef10f3585c246c4b0b330fb949896528a38250fca8a7c42cbe161d04ce8d09668f20d2506fb4e096768a3bc506fb8d1e4173a0bad1c6285df44af13bc586028a7c41162165f046d8587414b6099d055d829ac12d616330b998362c3fd60cc30bbe8991414720caf04cc833941a9e0b51057c4e316133a0c1d0b0e8597c7e8b08b50b2687bd44e8b265106834ed16788a177d14a28b514104a0df696a2c30141162264505e2832ba528b1f1d05348e7c4103a0ddb0bcd85a1a4c8b08db12b88296c3cb22245855d828e2788b082506fb8301453e2165f0b0e8b5441339204585038381c2f36085b06ed87d6c73e208b1040283014151e0df71a3c89a145d0a163305b58dd4451092e8585b9820946109268584448d2146ea21f6b059987bcc520a0a489a42c330c1bd616331442c209472f13085844487eb47e0b17090494836726e0b0c010b1c828e412321e5905a048c16112a0c4507024b416149209110bc04941615422bf89c82c27b43f9129058fd68c41613da0b9c9082c7c742d1a3151040e4d8161a2217809302c7bb4740b1e1d0b894a8163ce62ff89902c200411120b6b0fb5823ac2c660b330459831cc3de61f3317fcc2f442fa20d1105888ad4257f30c01044487f8c2dc217610670837dc16821fa9041282e6c2f360d3b0bdd8281c77720a8f1a3c8bee478a20a2912bc8dd4416d61f6b0b1982ccc3d960deb0f798226c14920865044a8353c3dca08c306c185c4a4af33a411cbcc20042f3a0a3305b58330c2fd60b330b858376413b21ee904f485e0418b208dc9a3cc29ac12d616330b9982dac3fd63fb99ba88330a5f73168d057689ee63f5a0b9c9ddcc2144100a1e7904bc879942d312db98600832243e9a08cd066682b342cbe179f054f8dea473e22739054782144100a29f10bb0833844ae20b410b9882e6c3da2179b056485eec62a127398b9c8f0e4154216e106fb87ea4104a3e391a448dd4416d6163305b98c8e27c732a490f74837643e16173304798c8e63f5a1e710f844f0e61002179d14f8836543f2a0c0506a7837dc75b20d150b8a8f74415e61ef30b1982ccc1a16168b0fb58dd447d521ee90b6c837642f321f41046e87a0c10f13ad986008eba44ae2082510cc8fca42e821ee905a082e6c3f36179b042d834ec3cf60a07058382a6472b20d3106a682c7478a135598524821c43e1139598644820c43da20a8d0b4682b243daa16c904148896410c20dd8912cc22242f3a0d0b058585c2c2c660933059982bcc1b160b6b06758372c14923bf10b7285e64112a08dd05d287a0c3e7a1fcf051187e1243330c01044483224168634891ba8858fc147e17410f7482dac2ed61f6b0fff82d042c660933059985ffc1736168b0f6582e2c3de6172b06ff85e6c17ea1eff069d87f7c15fe0a99047f8377c3efe177f05bf835fc12fe1e7f0b3f831fc177e1ebf055f822fc63d20d31062887b4477e20ac9046c85b242dbe0a490f1f85b94167e0895067c832e43dbd31e984448784478a2087905148219414913ae98644830842da20ab504a68341c2f36175b04fd834c43f22)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf71ba8833f43dfa0b6b0b19829ac3dd60deb04618d5742f061f93052982e74175a23630bad8236c2f360a5b046382d1c4dc73f210bc987e8c17c532e391b188b8e11b62d6316f68296c1ab222449c71c7e741bb617db1c6185e6c14b608bb05c3858e414721e1910a048d8e10a2258c9eb1c318c17c52d638fce85d6c11b6179b052d8261c15762ba30bee4b98e4bea17129b31c5e6c3cb608c70ba38ef8264c71fcd05964898e10022fa30bce4b18e1b3a0a1d0b0e8c68a70c7179d06618230c107a17829fd1c20b42d592fa3847c85e3418fa08a10b9a4ae8e3c32163899d1c27e4189d23a38f9087ca27b470b7b0bbd85e6c10b608fb06638ea8263470deb1ca1858cc49e92ea3842d828ea6d470bad1d9187c547ba20af30b7987bcc13e61633049982ccc2e660deb0b5587dac3e560df51391ce7d419853b239e918d88a564732410bb182c5419853d239a9187bb4173935238535825ac2c6617330ff58313c13f22a0d06614d88e3fc638230535858cc16560aab0b8d837d468471f8d1211c28742e2538238ff182e741b3a0a1d0b0e85c4c193608b306f9827b45f0133c38f72833e2478708890ff187bb413da17131d068292253870c89042885e44173e0c6f05644db0e14be166f04cf87c7c658739f11e8848b0e179a08b09e61c5c7c193e1faf1261ce7c44c8138c386008376c2fb6179b052d822ec18b6278c93a1c36bc3fde0def132087bba4687171b0b894f50e7ba20d9c96a1c5a0c7f0535438fa0832424a870e050b824e50e1bd61feb0b1985ccc15e6096b1ee882e724c870bed198a4e90e13f20a6b14c6858cc3dca088b06c5878e419f138438b2a8e7c43dc6358d06ed4fe0e2dfa0ac297c1c5e74143a09d3043e8213257070c010fce8dc74745a226d05a082eb417361f9b062d8596c2f36085b052d8796c117617bb047d85c1c108e164704a387dec160e0a870bed8301c158e08870b1c828e47c420a190f0c826643cfa095906de825f41afa3d7d15018840e3e9a0ccd059887cc410a20c6f1cf84a80e19123dfd12018b1f41b5e300306f74900e191208ef0f2f8c00e7e4239f10498821442f220a790bfa82b243caa1ea90ba64f7f62f3a1fe304c68fdf43d8609c306e182f0c11de0b4f0557820bc73e208e506e2824c4128a08510f2587e7c2c660dab0b76825c412593f7d86a187c7458fa0daf1cf8824c43e6208511e3e4f5f619120d430f8e828dc7e4239f1049887cc410a21791053c85fd415921e550f5485d3478fb0a6d0be64b1f610263fbd0428824c42caa39f116d687b8a7f7b0c89040985fd4473a3cbd0f8982a4c2eca0c331cf887954102a082d14dec7aa419520dac90dec58cc16e53ebd8400822243fc20c670b7687ea44a5a0b9c915ec2dcc16113cbd86a18290c427a293d059282a9c3e2e178f0b17831bc13f208e50fd48b4f4143a3cad1908836725a7b298d1a9ec3674173a161d1d464a4f67e420ca30f71484f619120813132e8a8f4154e225d0b334a8f6191208131b4e8d77415a617930552826942f1e166f0637825e413f21ee51f76825341b9a1e11060e87ebc3f5235ac9aeec5e743fc6285d1aae89d7411ba20dd1f76825341b9a0c1d06ce829ac2c66171b0b8982a0c1186174304fc85bf4189d20dd8b278267c13f21683046149d763fc60b6b0fb5858cc16660a6b044d8ce726abb179d0f8a8f74411860cc30f79820f416661f6b046e49976191208130f8b8215c44bb17931cf88fbb41262171d1c2ec5e441591285d8ff1837ac3fd616330b9982bcc2e36096b1ee88ce76513a171291cec22243fc61e6d04b682db412de0d9f0b4e8e7c44a5a1e1104984da7611121fe3059285c943e4a0ca50b8b829bc73e2094d06e68b782513b0d9d05ce830741bda3aed04cf4dc7618020c89040987db411da0b9304a48d07411760cbb0bcd8216c173609bb0fdd82d041b221619049882e54643b0b390b3c4887616121f090b1085e02683b0c010fce858e414723e210b0c825641afa097d05a087e6c10b609db0543830241b592ded860085d6c11b6179b052d82e6c1576278c9f76c7e747eda3aed0f3e828e275db0c010fce8adb47eda1639051c858641afa0b410ba687e6c10b60b069fb6c350c1976356d042d8311c14852b6d8fce8f8842fba163910608261a6adb0c01045d832ec1576179b042d8296c17361fbb046d82d041b22161919c6489b618021f9d04098e8b416820b9b0bcd822ec2c8e09470b1c828e47c420a190f0c825f460220de316d6c2a4c194535ad8bce8ccb45e5a3cad0b19892b42d0608dd0bb587dac12660b3305c58322c69593cad84458362c695b1e390fbc492b611560a6b06f582c341b3a0c7505614bcb617ea0c0d05958ecb62c660deb04614ccb6133a252d053582fd42c660b2a9296c5e7414d6166b0b19824cc16d60cab046e85a0c2e193a2d86448204c1b2216190b1c832ec405a085b0552826943f7616789016c300411760abb0bcd8296c17360ddb046d8fe32479b0c5b04ad8296c1ab62f4c92e6c7c1c190e082d05564c7362e1a3b510b354fb362dc216ee9766c300416c216e1047087ebc193e1e9f043382d04699b0b9b062d8256c2f360a5b06ad8251c5e9b0ac70bc388d324e9b3241063682dac64220b9c91a6c7e74102630111f908318c3f4617e318a6c5f74164617929f26c7e7410260c8704c38231c3d5a17dd1f9087e8c3c3217930b1c82c8c2d7617e31026c796c2e8d3f8d85a08e7c41b22093093c6c9f4416813b8d85a082c642fb9338d86bc82e5412613d8d8b7082e5a5b1b09870bee4d6362f36094692c6ce7c41261398d8b2a85f8a531b1fe30535825ac2c6617330b8d87fac7be93a8d844487f8c1bda0bed1d4a4f2362f3a0aab05b58a7d41b19388d842d87eea511b08010b288fbd42f021fa10be84dc3614a617129386c2a7c179a3f749586c29ac12d616330b9987fac5419350d85de8274a4a1b0c150fe44e4362f3a1fe3041e8260c11ba17130bde8287410993a0d84f2833e2541b0b2b055582dac1bea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5b0bcd8296c2f760dbb056382ce42f260c4304bc496ee3fca17929cddc7f8c2e2617830b8d858cc3dd52ebb8f66833d26d771f9d040982c0c2e061f030441833741126270c9a5dccc6c2e2524bb8499827ac2f0528bb844487f8c14a61e53056187fac6346173305e5825ac6a3608949e9dcfc6c11112d3b9e75820026a77171b044487f8c173a0d9d191d85c4c49ea172906298bc6c4aa21762991dc7f8c2da60cc31e6882d8a687731050524490ee5d021ef49c1dc273410a21730981dc342c13b1203b840085e743fc60a5316ed879a43f6e0dd90b898cc6c1a152ddb8ff18f36c13b20d0b0b85858cc16660af30b8d879ac2e2609ed04448a1042e523a6a9e6dc8c6c2f3a0d3d0400822245b362c5b052482fb41b92365b0bc187ba46ab6172116a582424437a0cca9aadc20042f020a330f19858cc12660b7306b988a6a6cb71eeb04f5858cc12660973066585dcc43352c5b840082bcc2de61ef30b19824cc16660b7306b982b2c1a662d4b0bc0837044535239b8bce8ef443fc52d9b844485ca43c521fad14cdc5c2473560d9c90cdc222414922d4b06e488a6a4d37179b042d8231c19f63aa0914dc2424148a0bf0964dc7cc43dea3a511cf84e26e10020889055885ac412113f1b8b94824725e371fe306e585fac112a165305614cc6e2c66171a918dcae2c1bb13d1b8b7482e943e09351b8b94836724a370d0b0f6587bac1bd60dd9044a82b0c2d721782930dc33941a893a1b8b16835c43fa9321b857985bcc2c6609330535821ac123a0d9c940dc200411120a330f25820ac1a8a092906f8836742f021f350f35837541666092b0b3a4e7ae3e4617dc94f5c20042fa20bd10b288d8125dd72acb0bee4dbae173217809375c34842f013aeb8b7282d3a55d716ed04ea8a0ac17393ceb85d08a62a59d730cb1c714d3ae3f52326b1b358ddac5482163305798a4145081376b8535859ac12d60d6b0b19824cc2e6608b30579827ac3fd617cb142082b0c112a08650bc14d9ae2c3a2d511d35c7eb41b392a6b8bcd826ea64d72c2b1a35892ac15e627aa9a35c58744956080b041582aac7d960b4e9fd5c5c842f012fab849985dca6f570b3904bc49eae405628409dd5c7ea451552bab8b1982bca675720cb174048eae5566179c9ed5c5bb45b5709d50f164d6ae161225ab85ce8e6ae52a21f7294d5c35843e1131ab868487c24178a0bf09755c238416c20b409355c2714124a0bd71955c31c42e0922ab8600833842ec20b409a55c2f145e5524ab8b19829ac4b9528ab90a58972a61571fe3055585c6c68452f2b8400822242f3a096905b4830dc2d6e0a49067287bc43c89252b8b198d00272570af30b7987bcc2c66093305998312c12960d3316e585e042ce20de906424b0ae10da342b8b768972c13aa282b8b358af2c2c59202b85f68ff2e3f5a0a711482824b42cd62bcb849982eaa67972dcb0bc048f2e4ce609fa9ee5c376c15912dcb8fcc827c4168925cb8b7689ee273971ef106a24a72e18020ae10fb082d027d9716e505a88f62c2e6a084c9d65c908c3fc52acb840987d1c2d8e28729e65c7ba41bd216649a65c371449970ba5044a4e32e409609d29465c5994112930cb9e4087e724197081304c382e1c2f360a5b04a382b1c7e42254b0bc94f52e17360b4096a5c7e6417320de492a5c7e8c13c5394b8ffd8356c3d75314b85ce8852e12d617330ff58230a6c973ac119204992e1002179d06aa85d541219224b844487f8c2e4a1f25044a4912e12461fa504424a12e3f4a17049825c298c4b21204b8f228368a7f1716631e054be2e4f160cba9bc5c351c4f17085b04bd4ee2e1b4609d295c5c5c2c67170b330bf58330a7b17080106a888e8c1099258b86ce828746a79298b853085e0263173c9506ec4862e3f3a08bb1e0585e6c18c62d8c9d45c25f42fb92a8b8fce8376c2fb6083b0bcd8296c1ab6094705c385b1c51e5208b8bce823742ffa0b6b0b1982baa76170d2517664ac2e1a4a23cc9985c5dec3d89230b847282be27a1716e10b9b4b42e2f361f0706438fe8a72170c011e058c0442c720a390b0c832841681260b84c38fc4c2f360c3304a382f8a781708bb1b3185aea68170801044485e7414d6166b04b58a6342c6609330b998287414660af3055582dac2e36099b0bf9859cc3fd608c3041e8e43411ba3c8d0b28825447dea0bbd060685e04149217d104e9823044a1928f38bee8fc847ac520f38fce85d6c11b6179b052d8261c118e0b471a2848dce101a3bb29eb9c29ac74e60b9c9ab9c30043f3a328104fa87bd42fba0c3504da82d026ce70a1906bc499ce2f360c869d39c5e743fc61eeb06f58230c107a3ad29a39c318c2fb924738b5a85f7270e7204d0bfd4a1ce2f263f210bd182f8a7f671f8d06c682c842e6927b394468b03277670c890bce8204c72662ad30552826942f1e369311598dd442eee22e3042882cc4179a1faf1559c5bf411fa08dc9159c5e743fc60b6b0b19829ac3dd60deb04618320c107a1783052982e7410a209790fdd8216c3eb60b3105e6821b43f5d393386448204c2eda0ced04a78da4c6fa609f705fe8dd44193e0b6b0b19837ac11860c83042889f4c179a1f5b0b468216c1c0d37d3917189f4e2f3a1fe3042882cc4179a0c9f0b7e823f410da08dd05b5858cc14d61eeb06f582e7411863ad3852985e0a55a7231316098cb8c6ea61e771ba882dac3ed616330599829ac3de63dd11d3a4dd4e111236931c29858cc15e6088b06c5820ac16560aab0f1c837d444c60b510524827b43f5a39951ca1859ac118609330641827ac77261f931c314e14e2f3a1eeb06f58230c1906083d0bc187e4c7727085111b182f342eb61f5b0bcd8216c137608070fdd8381c3d0e0b390ffa884126d27179d0f0a8f74415e616f304f9858cc1266173306f582e2c1516355d0f1c8f7827e27081304c382e1c2f360a5b04a382b1c4dc523138bce85bf411fa08dd05b587dac2c660b33053587bac1bd61ef31ee887f8c118617830529821b417392c138ff18204c65c6) (ReplayFast.packedGroup 6 0x30af844487f8c685e2e2f05ce8367417921ed3050e822543d960bcb0b1985ccc2f660d8b0b3987de419a20dd09717c59ac12d609330b9985fcc3d1609eb0ff58ad1c739d342f8444830542f9209c905ce8e50c6b560a6b0f35858cc166609730f2585bac17e209450f518973e2ffa0cc29ce7c230c2f06171105f6896527d9f2a6b059c4bb3e4d9e29049b67cfecc100126cf85358933c2c660a3314f248b3e10da1e6114a74b33e18da324118434933e100208890535879ac12d61633059985ccc14661f730b3985f44491e09110f6485e04124209089ca7c9c3c529f088905ce8f3d417921f730be882ccc14e53a4f844487f8c3e123cf506e482724119a22369227c20947135384f8bf38d3345395304f85e287f143e9d3f8f840085c243e120921137d4ee3e3fc60a1d0b898594c11853d8f924785c246c4a0a7292c7cd3344555398f8fd48cadc17fa169f0fd382bbc166e0d971ba882dac11d61633045982dcc3e66388e9247c5b3417a1388f84128dc3c611f0a710fd687c227e1f0889054e8d3d26e1f22a51e4b49c3e14d6096b0b1985ccc146616731687c222417a217d116c382f244b55310f9f2388eaa421f08890535879ac12d61633059985ccc12e61f730b3985f443d9231aa9207c20041112179d103b879a412d20d69061b83404110229770535859ac3cd6096b0b19824cc1666173304b982bcc3c96082b0b0d85c6c13360db30f4587dcc1256167305e885f4441ee0a8905388c6aa41ef08890ff18292469560b290694825441b461f350b3a827543d22324704e985c4a52ef08890ff183674520a24351d3a858cc18e60bd10594829242de6321b049987b4c3f660b8b0fbc8334240ef08890ff18a95c1712091311d582dac2ed608eb0b19824cc11660c730535821ac3e660d9d12e58247453d63d72935bc27b47f953ab78bee8aade12b21fd8995bc92dc18ee08ef056f8a55c17ed24b79f9b87f1c154e176714ab8289a7e6f2b370b34828dc176e2957066b4acde786e0a9f0b9b8ec2c19ed2d3785b587dac11d616330599822cc16e61ef30f998ebea6c6f08890ff18be041b9209c9111bc995c3d393c37856685bf411fa086d10ab88f5c13ce1f1704ab85f9c468e09c50fe28825c45ce1e1691ebc835c65ae0b250b1b87abc1ade23ab104b8349416d622e70b198233c3d961fc511254cb5e1002179d186b8355416aa16751c6bc58ac660e092a986bcbd5c475520d785bb8ca5c5eaf0b6b0fb58b69c2c660b33053587bcc11360b9d044487f8c520a38e494abc825c1a4a34cc90abc5fbc113e2c4111a888eaa4caf08950f698247254af0889160688eac16d6176b0fb5823ac640a1633049982ccc11660c73053587bac1bd6086b0f7987ccc2fa227b314cb82ca42f5a0d9c94cbc22243fc60a4905e485c44133a091d04618304c2f053297867b87ddc47553c978f7e833f417fa169f0fd382cdc1b2e387a904bcbaac18013f1785668d45c3d3d37178bc282e143f620ae90f848376411e617330f854d45e1bc609470bcd82e6c455531178b848f3d412520a48970bc7b346c2f08b50f7a4985e186a23549d0bc7e74130e08c71f908e39c2e8e1e5b0bfd827d43dea083512394805e19121f9d0631835641afa09590556826b415520c089ef3c30043f3a36e71a738fc84186608c71f8985e6c117632669b73c30043f3a09471f3385d1a65cf1ebd0bee48b9e18b62d9115b34b39e7e4228e69a73c5f8c51f638e794b387e7251cf081305f185f8c3f4617230bc94dd9e17c61fa31db3c318c62992b678fce82e6c12b6179b06ad8251c2f0e32870bf14a59e17c617e306318e7aa7ccf179b0f2d8261c2d7632669d33cca044cf61ef49933c58e468220a389e33c2d444e452c678600832243f3a08d5066a85e9c132e16ef04f7823dc2dea0c0505e68ce0413f61f9112484b69e16d61f6b0b1982ccc14d61ef31ea14869e1112179d0ff18367414d6166b04b5858cc126617330579826ac13360db30bf987a2c3f960bab050d87fac3f9a3fc717138d31c11ba08c306c185c4c1a462cc704f28292413da3a1b1dc34b89e1002179d0ff18305418ca08650b898b31c4116083d061e858f4147a17b91860834b27f8f0a6b0b198222c2e36099b1123824e2678f08890bce87f8c174a34c7046e8230c1b06171316638285413ca0ae505248381413da0b710b8287ae43f912cc79a8685e72698f179d041e858f4177128c79b5d85e7a618f08010bce879a41ad20d01126049d1e4c820cb69da3c360c12a52b47843282c441b7123478400822242f3a098106c082ac42d6208dd05848f91e437a0b6a9723cba8c185136478bcd8796c173616bb1b824c91e1b0635f49123c5e74688e1fe29623ce7c46901344784618360c107a1713046e87b946a193f8785b58be1e2c663d729bc3c37ac786a1fea9dc3c20042e5a1fc904e087f527b0f394306614b61e10020889048887b242f02092106844861e10260b7b04638fe441589268784ba824f415852a879ebd858e2650f17230f918bbaa790f1fc504128245c3fce1e6506818c41a610f3a411a9d4821e5aa23a41121a4bc1e3ee63afa9b83c2ccc3ee61f089d83c2dcc3ee633078b1988c1e16661e6b121a4b41e3fc6171b1e5687b942e252907850c83612620f1f9d05e287f14104a0b17048b87f9c14320d850f3d825ec1af6179b042d8296c137609870463832ec19f60d47043d8fc8442a21fd904ac85f7416721f230b3c87b8c14623efa98fdc5f743e461ee29f7dc7d143ca92efb8ff18304c517526fb8b6085e0275f70889115288e9265f70a71052448bee173a0d9d0f76827b449f73a41198a4e3ee2fba28fb8b918fc4a61f7321b0524483ee3d7a3a8a9fbdc37ac3fd639430b1985ccc3dda09ed04b589b527af70d1904ac85f726af708010444837ac103616330459828cc15e62a049b3dc29ac1b39267b86be85f7274f70ab50b688a60264f71ed10f98489ee16d6163306394b1ee14921e530b948225270f7179d05778be045e2a08dc9fddc204c1736)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34d1044a5d586130e0b8732b0c5e6c14b6175b0bed8930ad2c34aa10bbe98982e2c30bcd30b054586104a16d8b0b0c3004180a16e11f208261c170e17870bcd8296c1ab6175b0bed8256c73e2726184588f604ef41626196a88a41284c30d030ff35f1861a061626ae30c3004100a08b10f988364415a20b40a230c2f3419ea09fb05fd85e6c14b60ddb046d8cb0a80c3175b04a38f4442caa09e2a7d0c22c4ef430b9105a055e8610a23d1105ca859e2f7430c8917408261c170e179b052d85d6c2fb62c9b0f6882b22db43434106445368618021f9d0f7a827ec17f617fb0ffd85e6c14b61e5b06ad8376c2e7608c7046d85d1c3d7639f11f9087cc414720be30650825f42eb14aa1be10827141002179d3590831b4c9421e6904b487edc427e58a0b250c5e743fc6241f2da0562861002179d0f3482da41a020881066b8789417ae0c710bd285c1414960933055985dcc2cd62b3eb590d888486420d25066b9eb02c6430d2504fb50c8644be08010bce879a412d20b6906ae824942c4a0bd70feb85e944d560c4b0525858cc12661e4b0b0d82c2c1396166b056c8225415ca24f504d182e741c120b44b910c5894115d52218b12858bac443179d120f87f8af843179d0ff19ce04178a241f24105508618021f9d10a8828e4b0431e190b0c8e0429043514139a09eb02a0431f9d06a183734737e08b504fd87fec2f360d5b06838291c3d76164d051c879f4128573c18bce82b94143a214b1663820f441156dc1930b827d29b831f9d04fd85fec3ff6179b0f2d8356c3db61f0706438261c118e17470f5d820b47e422151051c8805c65ce17e2a360c22d4c9817ac1948288b5414d6166b0f35858cc12660b330579826ac175616b30fb987f34f80164c1864487e7410260d4306e68e6fc13f6179b06ed87c1c190e0a473fc082b24105a0b1d0556859f41ba60942ada0cf55418da37bf191f5cd0610020d01044091502868309fb05fd85e6c14b60ddb046d82b2473e2327aa2a0ca4143cd60b330b5987dcc1ac2308ea8a0c20042f3a225f0f34825a41a02165d1482829ac2cd61e6b0b19824cc166609ab0bf987f2c1756170b0fe685b641bfa1fe30fd6827b414e2092d0f1687f5451560e0d042987f242f4a5d00a020ce7c470757f8186448376c1a0e0ac9058e87b44169967818fce8204c2f861fc306f15ae06163a1e4ca5c0c5fa42f017381acc091604ab024d81112f9b602bb031faf2c005b606d9021fe2a6c0c897c6cfe3abeaac0c28dc3d6e4700a2c0c23bc11be4700acc0c5e743fc60bad394083094483e08010bce91a041bfa225f0f34825a443de16d8a340c2004757e37bf0680822045f7d72818ff195c043eb20a6d0b4f82cdcd9032905116a8de1c14d6166b0f35858cc12660b330579826ac175616b30fb987f344d6e7c010fe28937cba015701853685a7c7bbd47018ff18e0fc3c260c131b3f8cbfcbc021fc52e8050c062fee0df710ff574062f3a1fad04f6829c4520a0a6b0b35858cc126609ab05d58286c3f9a26b70f1682cf41a455e019482829ac2cd61e6b0b19824cc16660a330579826ac175616b30fb987f3468f27c01840087eb413da0a711d7d8d6ac3c5a0ac13c00c58841ac158018697833dc2e6e16ef043382e5c153e1e9f1766897fa6fff1f9d040985c0c3e060df70b2f85b841b9a3f449affcf6345d9925ff8b318d3344c163c0b17ef487fe15ae08f70ff38589c4b1d26ff9d0b899443de92aff86b982fc265ff08010b348209c1bce093705db821dc11021fd7059b8d3342cc63c0b130588aac5fbe0cd704128a41414d61e6b0b1982ccc12e61f7305f8829c43f5a0b089b3fc20042f3a0c6d06128defc3cd209690680822045f7e0dfd0b6c8c8ec2e16295106ce4befe667e29049bdfc22243fc63d5506ce82e74610e1ed30be48c90449a208949cdfc37346c2d29bf84fd87fec2f360d5b05cd8261c3d762fde9d5fc31b4184a31a31c5f8c8fc14d6163305b588392717f0801068082204667e0b9d127a858cc19660b73159fc358479e9333f8535879ac2c660b3304b985acc3ee60bf106b085c22427f0dfd0b6c8342c2e1616330599879ac6a75323f8ff1831b4184a0b9d166785fb457a1383f8bce87f8c483e25de901fc300461be1f9c97efc30043f3a0c0510a88af7e147209590f2c8ee327bbf0b37192f4b77e104a1fc504bb4977e3fc61fad04f6829c4520a37870535859ac2c66093304d585c6c17561fcd0b89824b449bf085304614e37e128e36470ba34c37e11aa0cd50b77824bc7d9a16f50b31827ec6cc617fa91afc5c6c1136163305998312c1096254294afc36543f09315f8ff185c4c2e36089b0b1982ccc3ed6375115204c97e19ee225f9a3c8a41278bf090906228225268bf281f050a83094104a2a9f17cf4817e193e0d0304fb4be7e1002179d1f0f825a41ad2165d06ae8cabc13ad2d9f8fce8377417ba1f67130f4a67e3f3a1f231c7d4867e18021f9d0bb487da4106e3f8b061c4aa7e10da1e611a8f48a7e125609749e4fc32241bb61e3b04d482b22713f0c8906ed82dec15920be50f624bc7e117616bb0bcd8796c118e1747118fcfc843dc53d1f85cd85e6c16b5351f948282004743e088110874c47e170a378b06f14f87e520a1fad1d0f4d87e172a1f84930fc355c518d3a1f8535825ac2c6617330519859cc53ca2d0e920fc7b0c1b8626b6940fc20042f3a2ecf0b34879a412d20d6905b48379c146e1fb7043b822042cba0d5d1b778598415b221ef8b8582ccc3cd629049b77c335c4d5e1fad18d18e2bc11120cc3046185df456de0b9d05e485f242fda0bed127a8e6ec2c66168b06dc4adbe3fc60a6b0b35879ac1ad6210f0b19824cc166608b305508586c2e361e8b052587dcc2dd6091b0be585c4c568e17fd05328214c2dae08950f828358c3ff20bd705d1859143c4a0a190f3282114161216390fd8822ec1976179b042d859ec12f60905148349abe3fc60c130fd6892ba655f1f7906c5858cc15d60deb12e7492be615e38af8f308843c459d) (ReplayFast.packedGroup 6 0xd30b524dc5843c4a7249851c92d442c71624985cd9958418b57c4985359d4442c660a331e4a5d12611121ecb06e5858cc16660a33057987dcc792a2ed4a824d2d4414716049857987bcc2c660b3305b9834cc792a1f08abc4c32d415e967898b4587a2c2c660933051982bcc2ee64588a9c4c29242dca0894a1c4c2ccc2c957d8986f585fac2c660b33051982bcc3ee645899e4a8ebeaf3131f4306f5972242fd549898bad88b8c2f3609871865506263e821e90bf44c20041112179d0f408378417c208dd113d83742f5131fe3060987b4c9ac23314b944c24cc55fd52899ca794a42c513169f0b7082fdaf913086d186b572262c660b3305199d226792a7bd0aa44cf904644229caa244c7d34199a0acd0437985842f5d708986818c32c170e0a5b0bed93c22be1366093b8493c2673e22de0bb84c7ed43f5231412d8451c2616661e6b12e556c26a2a208cf0fe28892ca6131ecb04e58372c2c6609330599828cc149616b30fb9820043f5a097134f885c14161229e506609e00282130813178f85c8c2f2617e50f2a85a1419896609860087e741bb617db0bcd8296c11760c5b05c38af7c2c717c098fce858e414723705068c8256454416409859c8316c14b60dbaac04c22ec5e3e179b38385c026d3e208cf18658261c2f3617bb2bf8821443cca3672abf8c283c3d063d6105c75efc62e7208510bc187f74c7e20bc5051758fc63f3a69f104678799414320d790bdd87eec2f36085b04c3832ec756d69f18fe2825c444961f091b128372a83e356b114e58dc1471be08bb1e0585e6c10c60a633838962c2b5e3311704445abc63f5a69b0a578c5dc4168172f185bd85dec2f36085b04a392ec2b9e3179d0fce8320c15060d79046e87c649ae178f1842d87d6ab1e3175b046d85e6c14b6098705fd890ea81e36da13dd087bd2bee317c30fe18278a9ee30c011b8083222aee30ddb35b885e6c1b22175b04585adc618020ddb0bed85e6c14b6175b062d87cc42da20b40a6b8c36f42fb9757186c98b67aaae30bcd32b8df9c47a2239f106ed85f6c2f360a5b04fd8316c170e4670bf38c5d6c11b6179b052d82e6c130e0bfb2338cba046ae57a7186ec969c613b20be906f48be42e4e30c890bad87d6c2f36085b06ed87eec58420ac8ba38ced9c17c554718685858cc5a0d44718fa7827a43dd22f90b438c20142f221678b838c7e7410260987046385f7411461792b7d8c376c2fb6083b0bcd8296c1ab6094705c385b1ca7614bb186c38331ca7632e81167358ec610b6330aa1d8c5c6416817db18bdd87eec2f36085b06ed87d6c808165b18b4887f228b630c0105a08f47c3dc169b1840085e74bd621e6904b48ae2c3db17eb185f2826a2bd6364b123585bac6192a17450bc25dac65aa22c40ab58c256c64a222e6a358d52c4f9620825112587b2c1b9616330599828ccf7a17cb184128d1e4173a0d9d177d893eaa96334791620592c6111216890f44902c2b163098704638ba0457c170b184f18378c186633aaa058c27b47b0d7f319a5d829aabe63179d0f35825ac16661733049587fac4d0d7b318bce87f8c16ba175d0b6187b0c13860dc305e18344c16260ae705ab87d5c18ee08ef068f8237c15be0c5d0f2e8284c3c264ad12fe8900c4104a463126e88d17c10da6960a318c200411120a49057987bcccda2163305998946c16e60d0b0ba587b2c1bd60d331d408376413b208951e65859942f020b050b908242280631fad04129df42bfa32d751e4a5bf463da2179b1e4f5df46fba2163305198ce2cf7a308010fb985c2c3e12170906ec827641b823faabee8c222416e60a6b1f8253746100251d10599834cc3ee6170b0f8485c2413b208711fd55474611120dcb0f3585fac173a0ac30be4880ec112956d19a2f92a82cda30af30b198342c1bb22c5b04ec52b46caa20bf6b968c222414660d330b1982ccc14d61ef31a1d533462c720a39107d82f8ac9a326413ab090e442eb622e30b1c828e42f36168f05a78266417362fdf05578239496a2082f05d283714112a3c1104a252d46180234110fce54d4611121e4b04a5858cc12660a6b0b798d0eaeaa308010f1087cd2caa34a9104e282f143f8a0aaf041787eb482a15151853688b9c7bcd415186448204cb7220a290b3192144180a209705cd8316c12b6179b052d8356c11f609470bed82b1c2f0e39f105648fc84619609650f71879542e4617e50bc952146180a47910f2f93e44cfc2169f23709be4697221f9ca7c8c340c6196169f3ab091b828f23161d16a883672b7230889135b98f829723756121c8885447af60a38a1c8c22ec1576179b052d8376c11b624c2aac8c322410260b9b062d8256c2f360a5b06ad823ec128e17db056385e1c159239f11f908c32c17ca1ee33d48c795410c60d650bc952a464d6e0d253b8854a4611125891052482bcc3de616330599831cc16e60d330be88fe3c491d5891844497c441b3a299b04b5858a42e661673124757c461112092905948f63aee230c05247090f84c2220aa10b7085a7c10da691104c682224ea220d9d187d8222412525c10ba88c29ac3cd616330599828cc15e62f06b488c22243cbe34eb3d7098f82c2231fad044494f8497c2098d260899f842d3e5c11049485bc41b3a0a6b0f35858cc1666082b049587cd43ce95c118b849b04667161f72a608c2224cfc2169f25708368414661e330b19824cc16e6162b0535830ac173a0d9d0f9a824a414ea0c2d058459f8614da0dcd045a8e6fc537e4da0a5f0c797c75d634eaa9f0c2224c7c325d1052450f861a0630cb0b4f8261c170e1787043685e6c14b60d5b0bad85f6c12b620971d208322414660af3059582aac50820a2905649cb848dc3342b0fcf5eb86111217290f148a66a95c32c6104005cb861002088904069d5843f220df50f2f824c42c3a34eb0628878a4171a299b0f108d18291c308551cf88376c2fb6179b052d822ec18b60b87104b8c32c5fbe0a39055782664169e08e504a28e9043c9563618bed8296c18b60b87104b8b3aa9ac3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f090b84825c414e20acf1a0097de43c4a1ef10f779db243c5d40f985fc837f419855f798b7683434121a0b83064855de611121fe305ce83674e2f21f090b8496bc41252321b0b69828b41ac55d79840085e7494f20d9d3b1c9a96412d20b690440945e42e1271799f3a82dcaa2f30889049482224520a0a490b799ca243fc616f3190d824cc2da61ed304a58251294f308010bce829ac3cd61633059982bcc1b160b6b0fb987c242e12507904b4835a4c39168798444824a42c52084ca83cc5e74648240a90ba185d8cad521e3d0b5182372af730c89040991ae42d4a1ea50f538325c146e0daf05d782dbc19de7da9352c85ddcec7216e10692879ac16661f730b8482bc4c272162f0b3182b1416f6177b0bcd8216c11761f9b06c38bf7a8d7308010bce9f8e43eb20c050b7092ce412aa0b550baa82e9c3d2e1fef050f8247c14ba095d2d9c829ac3cd61633059985ecc15561f730b7585c242ffa0cc304fc9c0e42f1a0def3d9cc373486b15b39a32c8e9d41bdd4b398bce938e4104e0de7049b87adc176e08770b2e83574f2727639232c832daf2731e6b059985bac2ffa71398661944e613f209d6b09cc7bc413e24f68bf1cda564c0721f77271cdd2a4d4b1763985ce836742c3a0a1d127a858cc16e617092d7885bcc13e60df33e94824cc2e6608b30fd985aac3e560c9b27945e0e62f3a168331548be0c11b97039840082484cd9160398400822242f3a0bf93ed48230c12aa0b550baa82e9c3d2e1fef050f8247c190272d906f78e9d414d61e6b24ec858cc16660973055587dcc2f1a17090b1482fc293b30a6b0f35835ac2c660b33045985ecc1556171b0fb985f2c2f1a0d8d1dc785c24112a08e533645cb661b9a78d92e6c88aaa85b309ed0538878b2b9b30a6d1a6682494159e4ce904b88dc1c3cd578d9a1ac829543f2a08050fc78243c17061eef05368e6fc13f617fb0bcd8796c742e1747056782f8c2dd21663056c836643c5d63598f728225286b30c01045a829b4737e58f12078827ec14d2179b1d3d9bca411616959840085e743cd20969066b82fe415b17e59868585c2c3e161633059985ccc15e67f48a32cc3494180a16e133f05a96618021f9d3ed495a64d0b217690fb482b5c7a160ab706928340c14da0c051cdf8e52c2fb168598bce87e748d321ea7064b82ebc16de0cef0bbb859bc1a4a0d030536830142dc20dcd1cdf827ec2ff61ffb14df85e6c3cb60d5b05cd85cec130e17470f5d950842c720a390707837e4198608c3041e8822c1b7a17590bee8e9ec3d7a398cab4cc5e74d2d21fe2a34cdbc643df21f9506618230c2efa42990602827da853308050602859dc2fee0df7047b85bdc17060dcd045a829b4b0320af70f7a827ec2f3675111d0b933a412ed6f198600832243f3a4519046a833542f4e0997060f823dc7d9a0bef0681829b41b9a16f536d09d4442c920a6912e58b19a8a330c010644913a4b4320db10bd887f9c84c20c571ec6829b4116a39bf04fd85e6cea220c871ea883672b43340190bfb837dc2c4e16f706e6822d414da70192c0c963c481e20a6913209d4444b960af6ac0cd0c04d03309252e74825dae033177d0661827e43ced4019868183004191216e12f7494fa410220c110fb38799c1b9a0a6d045a963c4166153e98fce8204ca5d20b030b8187c0c2cbe0dcd0536822d453e22b251bff85e7c18a20c1d06a78367413f26ce91d2157ba63f3a08130be187f0c12be0d2505368378c70e639beb574d8924872273a9352454ba61a4a515133f08373cb9d3751126745b3a6170608c2a674c90d412e2163305b987c2289d30c89040987db419da0b5f0b498297c13ee6321102f829b42dc25020a7b4c200411120a6b0f35858cc16660a33057987dcc6ab21780a9b4c5bbc3d3e0a9f0b9b82cdc3f5e0b97064f8219c3e3e7da9067b830148cd16969b6d4829ac2c660b6b0b8d8c904815217430bb1878f410a608dd0b5185c4a8cd30801040983494ea2224351f728972c1b3a16330b8f82dccfba21f090b8496bc412e21e71190d87b3c2f020ad304f8834bc2cc673a918659db24412e0b9b062d85e6c14b6094705638fc84d75317930b9187b8ae75317873ab08356c12b62096bed4dfca4a9522da6b6d4c2e741b3a43290ff1946a4b5e20b730b1982dac49ea16d32054546a63fc61ef3190d82ccc2da61f6b205453aa63c362bab37a455aa63fc60a6b0f35858cc1666171b048d85c4c10a62b22b154c7f8c4b1609833f98572a6101a236306288ec8ae95375111d3a552a617f27f291a3c82dac3ed61633059982dcc3de65af0b054c5fe4a51140a9992082d8afe530bf91ba89abc2de5309911ea553ca610021fe3050e8962c2e260df5052985e341186092104fc85fe42ea14329bee482222fa5308010bce87f8c15e616f306f9858cc126608b305b9829ac18560c9b0b8482e743e421735059a85ef4143a370d0ba1558a610024fc9057985bcc3de61633049982ccc16e6162b0535830ac1a661f090b8496b24173a7029186b9e0a612ea1e7505e087c842f017029840085e7411020d5d1d3a87cd4185a1674a7e4c20042f3a70c92d649eb2412d20d692ae494f24c79173c985fc92522a7933b071ed258f2611120a493ee4df744125216330b8488c1c3ee555c986ce8a66c14d61e6b0b1982ccc1b161f730f849872614e2088905249eb842c5216f904eb5db26180a6f90ab64c5fe4481d66c98444858a42ea17ac9a96492322b59308010bce8355416aa1674a964c5e743fc630d704ba8330c2e860df9049e9d444173a5af105068294c49761772a464dd4441b3970c98495834ac166617333fa4c79ac11e65648b7a4c246c16360b330459879ac19e65648bda4c25c416115b498bed8e38c14b60b871f2054d2645562a5112c750d265a766948bea4c28143c895d499c1d821443da20b3927b88c54416ca6871042185a62d2930acd24a4c2ff4d5e1714986f585fac3fd61633059985ccc15e61f7304b595926b5e20d9cb324c336410c20a910bdc569263c22) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0105cd8341c53515ad58b6887932d5ab09fb05fd85e6c14b60b9b06ed8236c81a95cd585e6830d41722465504585535613222420b26ac28843e5144d5860087e74176a0db51d10523563f5a5554b86ad37044bfe6dc126d050356191208b12e308e172deab09870f5d9dd5618021f9d051c960842c717b55be308219ab6ab0af505fd9b68414b60a690fc88908286ab465904cf5f55614da6a54aeaad2624a22a636113208db0aaaab3f7b06615955610020a2104685e556179a6a54acaac20041ba2418905e85c55661962b0aa8aac5bb4c2ab2d5105ce505562c660a332570579562f5a2d51117d539563f3a0c8d0b46832f414694655846d8fa0419e95a558bbe8e63ad4ab080532b8529562f361e5b0ba3962c2c4ab0d330fb591152f8ab0c651da3571561b06214ab62ac7fac72a22c62ba2ac590c11195455851982dac88ab37512dca5e1564b962f87121a5a15618da32410fbe82bf41b3a1f6b11cd82ccc3de67994a7cac2a84731e0bad2ff259e56102609933ab85ee56e75230caadcacf254d5e16b958f1b8867a972b09f7064f8301489d16395bab88204a872b0a210fa85f65617160af8aecac22248b2a5388a6cac3744eb2b09b90461556563dea2d0b04fd51656765a0af2bccac22243c3a5f04b4cac22243fc660a914f2828cc1a661633059987b2c14d61ef3044d82e741b3a72950b898787468be0a48b94ac22243fc617ed163d50a561002179d05c0879a412d20d6905b48209c10ee0d01044098454e2726095060295c52c12b09c50512878943fae0bd71a5585e94655557158ff19e454182641150b6b944e413a2451531b08e7c4bfca298d0550821d43e6e0df51171836344e8d451586b097f92f22b1fe30b89944e413ae71158f7287de2a22b63611cf8584562efa7138a08ac37e4648d7e15844485e743fc60a330f19834cc2c6609330599858ac14d61eeb06f5830ac3de6089b05ce836742e860a530b8987874143a0a4905f685e0c10ba093d3aa8829d2a02b08010bce8355416aa0a74aff2d5c14138a0b15050a82454104a0c250fe282f14804a0b9d06ce82bb4183a6de50bbe8821abbcb0ded13215b7963f3a081320f28377417ba099306c987d9c1aae0bb7050f959944b9628c6a0f2dd3942eee0ad70bfb823dc3fce16270fbb827dc12ee5665067b829b474ea25cb0b7b82bdc4b1e08b50f6689bfa99cb26511d0b5d396a1ca1e37069b836dc14ee56650b9b829b47a16219ea872c3004191245650f208250410221611046482e9c2dce08a70b319599410ce0a6d1bc38e9d44b9608c30f338299c190608b50f66897347bca168ca2b2c3224102673a5066482a942d4a1ea5064b836bc175e0cef0b178333cccca5665b8129a292cccb179d0fce87ebc2cc60a6d3bd287c8c6f0e3a75121a8972c198608c30b37858cc18de083d045a82bac3d9a17fd12e6836f42f3617dd04fd85e1c3dea0d5b04ad8a72aef4b311f06f18251c2f360b9b05bd8261c96a20cc4b9d2c2744180a5b2533929d694d14a1e9f064f9e692eb4b0de70f4b8821c61ae0b96bcd2c5e743f3a68a50f67834bc2cc620871bc38e9d4486a25cb39128230c3e3e16330b8f9f024107a0aeb39d48825c2ffa0b9b062d836f42f360a5b0bee8251c158e1f23118f51296699a25ff1ef38c13ad14b3787121a8972c520a0cc30b19826cc2d16162b1eb996b24618e30d6b392c2554126e48250b7756c963f6a16e13c9290c94183e0b1f2dc250c96ea4a16af06178e37c9a4b0a6d33c05d496ca4a3a75227459496d44a0a6d12ff5e49618020c8906a0836c417621749046b90496162e09172f12c7e7414da166339788f02c4c162a870b625e89614da258ead12d289411116a25a8a88c13a944b0a892b685c8962f3a1f9d045d8bc7c2f361f2304c38de1c486a17dd0461858cc1b7a083d057585ff2904b30d710435c09645f608fd0b7e95b22804b179d0535879ac12d61633059985ccc15e60d8b059582aac16d6099b049585bac3fd60cc3046185df4107a65c504ae96b242ff965c5840085e74b18a096906b487de413ad71c5b9628825c17360c5b0bcd8296c117608fb0bed82b1c3fb239f11f908795412ca09852ac85cb1610267c093304822ec157639f10bcd8296c16f608c7057d8fc84f5224108ac62c30042f3a1f9d186b823741b7a17bd0fde98214c30a59453f2285da4184e0be70f1b836dc15ae3d0b055b88544180a0dcd045d82aec2f360a5b06ed8236c73e21f311df88375ab28b081304c98364c5b3e0b8304c18b41c1a9d7e45860083224a70a424506d885ec43fce0c571ec682c5c14da1663045a8e6fc479609aca122d81142eee17f7047b827dc12ee0d770b7b829b42cc6258f1cdf8a67c2ff6204d385858116180a16e12f7491e14175e162f0b378a6fc14da39bea3c2dae14183e5b858536880fad70b44e9232c945441b9d538586008322412820811060887d24119216e70b138799c114e0c050b708373414da20f305985461614e23b86b0c2c5bbc3d3e0a9f0b9b87ebc172e0c9f04338ca5c3d9e0d2f0f8f830142cc61f9d2c428825c17360c5b04ad85e6c14b60d5b04a382b1c2f0e3f2118fd56216df227c090b8f9602415a6298cb042c2224de0a161d2f82d5b4414916f0586c68b31c5a7a0df4ab82dc524ac524ea93f2c94c1415de0b373a5494da2a60b5e050b34878dc1a6e0db70bdb829dcfb526a59056b8f42cec721e6b059987dcc2e1261390536834941a06219eaf02ddfe42efa0cc30ba1827e42ff2161535028340cd2b16a05a90287e3cec726a58a902c29ac3cd61633059985ecc16560aab05b58266c3ee61709381c87e3c10026a593c1c837d42f1a1f8d0f90858749ed16ff985358843c4a5577f9840085e7413a257b92ebc825541aaa0b550baa87d74174e1e9706d787fbc143e091f05808320481f21f770b7096be474ea0a6b0f35858cc166617b3055587dcc1b1a178d0b8485874cd92333f04fc92762b5f30def2bbc92be614d6166b0f35858cc12660b3306d9832ac3ee6) (ReplayFast.packedGroup 6 0x169505ca821548f597bed84129cfb2b7db09cd16885afb6e6da68cca5f6d4b34112973ed8fd492354949a1f4d0466833342e6e0ab7045b917b4100a70eca2f6d55b43f5a66cd347687e44e1da081333e6975b416ca0aa10f4a859e413b217bb0fdd821ec18f60dd706cc85e6c10b60a5b0f2d820dc118e0d470b6d858ec849a17e30bc987fb42e4608f106145a3b6e1da08512fb65c3b63dae0dd73076c7eb4fb1266cd2be657db6e6da16790bca85d943cca4b6d0bcd8591c128e0ca30bf152db6dc5a0c88b9b6c32242f767db121b6c5e6c3da23dcaaeb6c2d94d0e217bb134d87eeaaadb09950492858942fae083735a687b5c10a216790fdd8216c3eb60dd71e8883664154209d90fd699b328cdb4fad04e287e5410aa09950492858942fae08370fd492354949a1fad066685cdccd9a08b735a687b5c10a216790fdd8216c3eb60dd71e8897eb61b320aa104ec53eb6a35a0da90b4a82e548f5b0c5504128e7c414d20ddb05ed923542f36085b066682b6c2f761e7b0bbd822dc3ee2678d06c2820dc1bae17d72aa696332a35b0c89041287ea491aa4a4d0fd69f6243e9a08cd066685cdc156e08b733669b4b43eca0c95054a9e2b4ef9a1ed70428859e42f767db10bcd85aa47b9578ad8b6487e44e8920895205687b5ce39a0dd6a056c204ccf9a6871055087dd42f760a7b04ec85e6c1ab60dd704638241c1b3208370bf285e4c3fda0c430f465b4b6df9a0aa104ec910b41bae43cd06cc87b5c106e08050428904b416ca48cca096c32248c5a179b3716c376c16f608c7056487b448199462d86448204c2eb617bb0b238251c2e6216790f6885e542eca1e6505648328c10765d4d04f1510b61b4a0dd738e6836643dae0837040282144e19a16791c46833eadf9b67cd0f6b9df361bae57cdb8e690f32cf9b08050428822c42eb633210bcd87b4416f608c7206650f36100255cd1e4a8c62c13b21ee91b75557363fc60a330699858cc16661ecb044d8a322e39b179d296685b64631617990f99822cc11d608dd0f419e622cd9b0d0b0f85858cc2e660a330579823cc8b1152cd8b5c87d0ac59b09d93eea85de2f99b1f8b0f259f522d99b0c8904098376c118e25bb056451336159a2d7521a4563363dae68cd8428859e2919b3da333c65c3363caa3da3047183312819b08133ed88375c2cf20da5064a85d94b89a1793041b8218c19896b4d85d2971341bad734d8b7482e941bb20d0b146882c2aba9b086306ad85b1c2f25754d8f688e0eaaa9b08e506cc8a7428a9b375104129f6a411d6494d9ec88f252e29b0b15041287ddc16ee0bf70f7b833dc159a48d52b26c2b3417fa0b7705fb8335c3dee7c88a526c2b3412c273c8a926c5a7c159a7b30a126c20cc10c60be2ae26c366411ca3510a626c3224130e0d8705c397754eac2179b042d8296c2da20c5504fd82c1c2fb60d31067a87e443e1a6b81056459e362cc60cc4a3c6c7e7410260ddd05ee82c0c2e061f03044185d9c3ece0d5705db835bc19ba1edd16dc98e528b1b1fe306e5879ac112a1e530f4e5c6363f520a6d378698fd411121fe335fa9d7d4a6a273f506ce8e6544b962905060e9e1541bde1eef0524822d43d9a1ef3190d87bd4ab2a0b333d4485b4c3da609fb05788212c174a179b0502897341a8a16630f175bc3611120a29054498fd47ef6323535fa9cfd4f7ea47f52706890d4173a0d9d1d3a8972c2c660aed0b94824a41bde1eef05b987b2c112a0b091cdf91b041b4a1fb106fd829a43f222e46a706c29ac2cd61e6b06b5858cc12660b33045987e2c1b660a4b065587dcc2f965f790f7782f34fce26a5504879a034159e092530065a03612e20ba533ea88c141611600d86449bec4742e0ac91cf885e6c93aa0947052a8d39a8feb16612c485efd63eee69f50bfe5afd615d633070b755cfd6104a0c250bfe58fd617f217f92ff283584196633070b595d7d614d6166b0b19824cc68020bab216c5a7d611121fe305449abd4173a0a6b0b35858cc1266171b04cd82eac2c5a162304b18cc545cc56af58ff185bb43dda5d7533ba829ac2cd61e6b06b5858cc12660b33045985c6c1b661f4b0fb985f2c2e2609e5044a9ddd4111259550b32858a4f69177758fc7879449b2967758444890d41b3a1633059485ca413661ecb06e896554eb2a0894aebad95d4486a1633065983584fba165758535879ac2c660b33055585c6c2d667c3506b092be41bdd7e758fda82ff413fa1f77069287ea42f5a53b535da9eed4121e1ff91c7188b8c13a2511525da829ac2cd61633049982aac2e360db3065582eacc0ea16ed2fbc829c45b5560758f7789d0c46c67c35062887bb4171a1e2d0b0e829c468017bb5b31a9d6d41bdd6bb584fc87e3a976b25cb1cca89d0aa76b0aa12d64858ac2c660af3371a82c54e19175b5b71a906d4699a17ad2e5a890d42c661ecb0602897fc7bce62b4a0dac2eb4b96a2121121a87bbc2c661ecb06029cea48722624910a8828e45fbe4b51315ac7e3c3c5e53d50567572d614d6166b0f35835ac2c6609330599822cc12e6171b06558286c2d361f730be583014ce6a75610f7782e0c2dda090cb39ad74d41b060c650f768992c12a61eef049190e44c49269350567574d63fc61713249a82b3c1a462aeb0f7790e44c4926935a82488542926b0ba50fe2825c4112a0b0905728279417e16e35855096954175a38d72d64598d63f52086d362a8e65414d61633055585c6cf86a0d8304615f0d63fc61713050e83632986b0ae50b895d0d63fc65fd52c1a836746e2a7fd4ac1ac7f8c14d634790b1985c6c133673c10b895ff569faa0888afeac360c3dda314aa7eac2e741b3a09ed1c6859f562dd21704a3eac2e741b3a1eed1d655af56e4c20c00a5eac360c18ca1fb8a9eac2394699563d586e690f565d024358beead0e5410015dd586008261c2f0e179b06ad827ec12b63571067a5675610ca3904b4eac201481a949d58fc888b0ae3ab179b0f7d54756130e179b05038211ce8a95ed58bcd8796c173609870bfd919c2cdab))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac90bcd8216c3cb60b6504dd8231c3f765a22ac91de9c4a9ba170b062882ccc70767db106e585d6c19b608950bcd8796c1b4a09bb04639688e2df63f2136115288e3fc616e92aa68d32c12720ae5208a85c4ad8471fe3040987954643a1f65057482ce4189e097906cc8310c2db23ed10bc98342c112a0ad30b1987e94468557c38fca82654124a16252ee156f0e3e821690b5e1c30043f3a09790b3c8210cf63943c3869d85eecba915dc3a46a929343e9a08cd066691e34dc06474305f78267c12be0dcf0b9787c7ca1fa6f433961834e413760dbb0bcd8296c14da09fb062d82e1c45564670b961c22242e7208511e8899e0c2e620aa1115582a2419ca0c5105cd8316c12b654dd0bcd8296c1ab60dd90bdd82b1c2f0e7882b7a1c5d6c2f360b9b115599d0e14da7e70a3a1d5a0c9686092f27c182cba968755430b6793e0c139d634384dd836ec2f360a5b0bad8316c45563480aaa1d43f4dc860d3904dd836ec2f360a5b0bad8316cbeba22ab1a409790ec4ba170eb721c22242e726783051482a24f88609ef04289ec0c2e6208b1062882a848906084ebe21d3e0c10be6c43ac219810c2eb6179b05cd8261c455663d4ac21c5e4453860d9135b89410e2ec24f70b021c5cc411620c5105509120c149d4f83bd818d204c81222aab3c1c222414920c710bd29660cb6060de905f48be4413b23511068582c2c15ca16330499893d41b6617f332d85660e3fc63c950430828cc1a6616330599826cc17e61ecb044d85a44c50556838b8f87b3c1a5e16ef228182144b9060aa13d818d202c5071fc9044a85fb498695c83a38185b24f606173106288313c890754dd208e5e20e3f3a08130574837a417d20d7917c88210c188635110bee85e4c3f4a0dbd056988e6a8e0775033d81cfb3c2eb55b0386ec82c2c2e161f0b049982ccc2e660a4b06e5823cc78be1704ba81c32242e621ed11da05140e1a720b0f04dd85ba4aa9a643d0bcd831c42eb64a0305508d202dc07593d3bfe85c7c3e3e1ecf069785bbcf8066a03ae8e82c3a9407080106ec9cd341a16787d0f855f00e18021f9d0b9c82144d7da736d04bc82af480061fc122d885a642da20b3b3c788e0ea80070c892bb882b241452577d06275dff6f4fa173926fe82fbc133e095f06e785cbcc7fa0a6d32b858ff62ec20ce127b8828a4aefa164ea6fede7f48dfa0c2f0b67927f4139d79fd849785abc165e49fd84289afb4e6da0979064195bf42ec20ce1394e9d5349ee156fdb2b882eb4f31146fd860087e74dafa6da13e7e8235419aa0cf50b7182bd2f9fb0c892bb882b2414521ed12bbe87cc42eb6179b05cd8261c14da6d3cb87ec7c2c1bb150fd857987bcc2c660b330685834cc63163c952d3855df611120d992e2685e943f4a0a49168387bcc2c660b330685834cc792a09d8b6bec3004154217610670905f49ee20b410f6882e6c2f36175b1c1d92af4149d417d864487e7415ba09ef35f685a64e53a0d3b21b68e0eaf4fb0801215e82a842ec20ce1203e8343c2d9e092f368e95534c87a0d0b0f859cd3418e2787d8b1985ccc11220a33047985e0413e20908a03ec300411124f7105a0828a41736179b0bad9eaf4da3a0d0b058585c2c3e161633049982ccc2e660af30bf98292c1b9608f305248fc3c10ca08952f5e8373c2e5e16e9063885c14188a0908af5ec7b442e621e110fe4831c43e9e5c4d04c75eaf6181e080f0ffb92af61b325c4d04ec87e94a8e142bd860087e748a7a78bd046a8335417de6da10536833d2f17b40bd05369d4f4c87a170f0f47998f43e1d40bda39e85c3c3d1e1f0f36d09d584c4920a6d233851cf610ca5c4d05368593cdb427d3d0bcd85d6c69020a4ebe9ec2e6c130e6d3d8ba7919c4149d753d86178273ccc7a0dcea29ec303cc1da0d8eac9ec32242c9216c93c4e9d974f2ba775d26ee918f4125e16af0b9782cbccc7b7e711a40518f6bbba08b10bad8236c2f360a5b05cd8261c17f6543d321e8343c2e1e1e8f2338550f62d9e43dcb21ec2004174a16e92aa695f74da3a734d068582c2ca9ba1633049985ecc1b663421046855f76792a08610519834cc2c660b3304d985a2c19160a9117a850f76185e467104e7577763f22525d0b8753776154249dd0f0887e442e1e0b2f04e795534e69949dd84449ab743e9e0c0f05d29b4741a16170b0b1982ccc15e60dcb0524822542dca0d8eb56ed0b742eb6179b05cd97d74455542dd8b9883144a9ba6d1d04ec836643fed54dd84448342c3e1616330b9982bcc101608f305249aa743de20c9d0b8457d761a1e16cf2aa68213aeebb0c010fce9a1c4963a17bb0fdd85d842f36085b05cd87b6c190e0dfb11558302411aa0cd50b6a823d419c609acbcaec7b3c1a5e0c4f06cc97134aa9a1fa505878b41c963a163305508c0eaecbb0ae931ce9e974863a0b0ebd2ed617484ba49d50b8782cbca4bb09cf312ed5534149d425d8fce87d6c11b6085b052d82cec17f60c990501826f413e9585d86008222415421fc106ec822641a16170b069d858cc1666179b05798372c17360a4911558343c2d9e092f29cec33946995639d8bc8952743f5a759d055099b341bb1759d860087e741162175b0fad8236c2f36085b052d8261c16761fbb05fd8c544157a169906208208413ea2e810617982742d5d6a9d867287bc43e51729d8fce85d6c3eb6179b042d82e6c167622ab056e85a62a93b1ecf0697912763f5a609cbc4ec2eb4a63a0ae9053687b3c1a5e609d844499b3412e2318b3024828cc149216330f7888af28e3b21bd05195ec762d3217dd041095e22963b17911990822c2a63b551d053690c763d9e0d2f2e8ed5534189d6d1d84ec837642dd24470aa8ed147414da171ea28ec7e44cd9a0a6d0587834bc664208b12fd68313a823b0d9904ec5f87618021f9d0bb487da411d20ce904f3858dc1a6e09b70bdb831dc14ee08410b6e9bfb43f524a4d053685cda983b08010ff1827641bb2170905b9858cc1466080b0b8d85c4c13ca08950f948f32c4dd56feda3369efb41b52) (ReplayFast.packedGroup 6 0x17d511885722e100208890bce87f8c2f024f0b0b899e654b44a0a4904f285bc4cfe61f29046e83544107a0a3d368953c2e130608c2bb85c200411120ab10b5887ac412021f01053685e742dda25cb1ad5859ac3cd6091505e287f1412660b33068b8785c1c161e8b05d585acc3ee641f10496834243ff20c3d06b08205c18320b830f88821e2f417580b0bcb9302c94170a6d29055c82e184a79e2a905cd334f7e5620b8ff1829ac80161633050e88d0a98170a6d1c275d02e184a0c6d0f849e78c6c960b72ac05dc7cc91a9680b95b68f884106a16391ca5827d28017179d05358852c2c66083d0595837d4791967f384f28b31a8fe71eed2df95efcefbe66bf2adf9c248cf8a96bf3860282f34fce23281154590fce73e26bd4bef9c7e74102609fb0bfd9c5cc2f361e5b052a8261c118e17471bb385f8ae3e737870fd688b54cae67af32b7957bce3fc60a6520898937ca30956f3ad12829b46bfe4af2bd79c9d343dda3d55342a52bce180a5cf32979c300486aa0bcd1a669c352b9e7088906449ef8c732a0a6b0b35858cc12660af3044587e2c16560aab05b58266c2fe61e8b0525829241bea0a290b0e8f19c12727d7323f18e7c415920a4f05e69f9c493a97d7399e38869abae71ecb0be5858cc11660d6b121a595ce53ca5fe4a2b9c27ec3ff6179b06ad82e6cdea971738fce827ec2ff61ffb0bcd8796c1ab61edb0f838321c130e08c70ba387aec105a3f210bf1858e41472201719735f1ce11121fe3059285c943e4a08a5065285a9c2e2e0c370b1b87abc1ade176f0fb7906cc1a4a67b30bbe8340c2f5e17ad341959ece9b6617af0bd69a0cc11fa23ab05b585dac2c6609330f658242c171676b2a6d9c7ed4180a0a6d1a668a72ca2a26ee30467828bc178a1fa9298482252836708cd05669122414de46590bd75dace3f52089505e28a384171d7ab38fd49aacab56778b304445aace11121fe305ce8367413da16ed0f768fe1c47361ed3050e87874c66668b33c59c369c2d2e0a48b459c22249e660a4904f08371c3f8e0aa706b39fa24ba654f3384008222419620ab10b5882f1c13ce1f170b2b974cc3cc20d08b199c2224144e17e70524574ce100208892b199e4cc17c217e1067c8349af26708010444829243e021797042b87d441a4a0c0521c88285c14720999057c558ce1002088905509c8cc14920ab10b5883422e4670801044482a041bc217e1070085c04926a1f35060c859d41b720c2d048a87c22d067080104449ea4c138a0b150b8a82854122a63d305f085f843fc208490624836245aa20b9d06ce87bb498267212b1e9c2004111274d3065882ac42d6217890fc482f1c13ce1f170b4b8595c12ae1757041282f143f8a17e7068b8785cebc617970661837ac2fd61feb0b1982ccc2e66171b0fb9825ac1a120aa106029d04c8faa0856ba69d854ced6208890ff19ad4c154248d50592832942d4e08970b1b826bc3cde0d6f0fb782094178a714d051783014e1126ee2b5a9d79541112179d0ff182e2412260cc306f585fac3fd61633059985ccc3f560b6b0495825ac11ba1e752ff183672c2a708890bce87f8ccd265f3135788b104173a0d9d3c2987a0cd1260ac30652837ac17d617eb1abd858cc12660b332ef2836cc3d16092b3749825d2f0a708890bce87f8cbcaa0ca50b1b826bc1ade1f6f05c48584c12260a0f05bb87fe4ab260ac316a18320c127a086f04ba858ac3c561633049987a2c13d670093df85564e10020deb0bf5858cc16660a330fd5824ac3cea0975048e834d417aa1780b749c5cf417aa087905e482a42cd270cc320aa837aaf52708890ff19324c3cda096d0b4e825ac2e661feb0661827e43c9d4c93844487f8cc62617250f928329c2e2e5f12b449c5e743d060ac31fa085fac2e7a0b33114f57c4e62821fa9044a87b2c1b9616330599828cc3ee6092b257087c24dfc61708b189dc44c13f20df90f8a9344ada270bf504865344e1a4e0a172ff29f85495c145138b19829ac74e9591386f68260c639a0b9cb889d204cfc25511386f59104c7ef541138f768c7d2fc277813040082224c8260be10bf087f841b124c1316a887ea41b3a721386938330c1bd6163306c587eac6786091ca609ce90461557413bab08c32cdf21641392e89604a88272bab1ee85e04e3dda6812ac09cf74491a968138fd49855290270cc30bf582ccc3ee61fa927f15ff8e6716092aaff1c24d412396fe3bc14820029fc70801044482ac42d620b08a3f1d6d243fed7be38b8d8326c2c6608b30535837ccffa963e38b0e87ca287c70a190f328c872bbc7179336f1c34743f460aacbaf1c5eb4a2a955e3855085b84489e17e6bcf1cb544173a0d9d191d8e9043fc6171b0b898314c45a20cc2b771c22243fc608a5065285c5cbe120b76bd71c37e417f21676b571c7bb413da171304f282922c5c7175b0f3d8a57c4c815ce3860083224c2c23e4104cf8261c170e17870bcd8296c1ab6175b0bed8256c3e6208b10b6887b4467c14f6386008ec843f395763846e87a0c3e854763868587b2c1bd64bed0b6c52d8e19061f42b9b1db334188637aab1b1c204c16ca1e550bf282ce42f260c4318a85558e899a6263353185ce4f4c648d50fa682334133e095f0536955c4455663fd05cd943f416ca179b0bad9cb0af4c71f1f046692352d4c748d5046687c3caa9a164eb131da18c10be171f06e69790c11121739246a943f4cf060a2905449b10ad0c709cd26d187a7cbb461739044492354a1fa6783051482a24e9460c89132095dc43eb60ac9042d82d943f767c43343882ba489395da38f47955342e9d4da3a46a943f495466a032cd199d0c4c8159a385509e9c41a160b0b0b8587c2c2c660933059985ccc1466088b0b8d87a2c1b9608f3251188a94cf054aa3844485ce410a26783051482a2419ca5b2338519d28e154222ab3d389537417360c510bcd85d6c707570a386449d5844c826ad52bb88ba043eb60ac9042d82d9416761fbb3e219af0ab6470c892c9182a844c8257710bad87d6c19b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9f0fd4995442ffa47090b75566ee13f20df90bfc87c542c2a0b1506e682d3c3c9e0b8f06938593c13ae0a4f053687e3c9576081725ad52aee931245731a6690e2c2dea16b50f5a8ae0c7c42390b0b1c822b43e5a0cad045d85e6c7c9948bbb05d8329c6282721ab05dd8f6c98761fa9231d958ec13a20a6d359d87cdca2726d3b3e1d9376ad6770a6d269d9f0ec9bb66d3b0f778319c2f2e580ab69dc2e0c77554d3b84fc837e42c2a0b15052787eb44b961e6b1a669c5cc166609f50fb990e2c9fc6090f0f1392d6c3e1d563b846683334133d463b8f2f87e7c119a723b0536948eae47709f905a7548ee77560b830b479f0eeb69249891a669976a987708890ff1879b412da0b6d062f8367c119a0a6d0fd48267414d6096b0b1985ccc15561feb2ded8223c8ae61ef50f1a83632b7b70df936745af6e178a1fc50f97907c4179d63db85369776a87b71f410bea83432bbb708b538b987bd29bb7090f0f1385b5cd79565db9cf89a7528bb7166d06b38595c3d6e1e6f0ff78237cbdb561db8fce8350ca3aa17dcaf6dc7ea4edb608cd25ca5db6e972a6b5b266d9b36c95b61615058a92d6a95b728ab1d3a8260c2d060a6b1045858ccdc356cdb8bfc98d6a99b7535b04448e9d43f5a37870535859acc4161633049987bb415e60b2b055582dac2fe61fcb05d585a6c1bea5ef305248f19c129d6b5ba9ad9235296b73a750fd691e6aa6b709f904a758d6e68163a74a1adc2b947a757d5b8fd49316c52a21e9ca6adcd50c1001755b84449ab8c3fc5655b840985d6c3eb6179b042d8231c147617930ff68d54282b74b81046e5f96e10021fc92de187c229cb71ef519409c32aacb7454d2aaa5996e172a39f115a0859e2b4b73481162385a54c7620bdaa92dc5e6411f1625b84f487a0c2f717c5b8fd482c22b8b7088905448e93a98b70d333a445d16e2f323e5123b15916e3f3a08c50562825f416b1685b840296fb290b70a190f32836145f161638a02dc200411120b090460831c42f020a49051098f8a8f370a6b0b35879ac2c660933059982bcc101609ab05d585acc3ee608890b769d2a43f9a7ac1052485874c236619b0f1685f54de95619b8400822242c420a21058487ca465f5769b85798792c6955669b8fd4831b4184a720b3a8d9886c3efa0afd19209fa243ed60d61059983014e816089b23ea825c47d7a1667357485c9a91370a6b0b35879ac2c660933059982bcc1b161e4b059582aac2e3633150f458292c2d664294a58dc5df4e319731b86c585c6cf229631b86258292c2c6609330b35890d29a370c052e655d46e14d61e6b04b5858cc1666173305b585c6c12361feb26e55846e10021e710504993541ac16e1b84449289411121fe3057985c6c13363315052499fcc2e25721b84d79f1caa43762a914555886e196616b30f59858cc1666173305b585c6c2fd60d1b26e55e06ebcd60aa13e158322410260d970fd4905ac119a0ccd0f8f85c7c180a7bcb05b082384412e73a939a582e6c3f360c5b0b2d85e6c10b60a5b0f2d85d6c1a7608bb0bdd823ec128e09db0f9d87dec150e1f8704e385f6c1b760ac704438e7c47e4235ff0416993ac10a2383b059c87b4415920b653438879547f760bd91f1085f4c3f460db505be593ae161e0c4f31b587b3cfed61ee306318598c9ec617590fec5fdae19121f9d0fb187c8caad617dd226a834743c860b7d06d687f4c12b20ca9060458dae3f8a0ba504b887c24a6960d830f769512aaad70c89040985e4c16461f530b919552c89aa1e5514de8205282d748d50bbe93e52bcd77a6b043485b34b8560d970fd68fb94cae57a6b8fd49f2ac175a73ab2e158365c180a48d50bbe921ac161e498931b09462c2e3e3cc32eaa88dcc18a236a2a435d75cca316171f37d587c7cff5739952fea9882adf57624921c89d584189e2fdf3924834bc609e1ecf04728932ae75708cd066682b343e3e171f06cb83014c49243913ab097554f7960c4f051c8bf7ce4920b0f04cc834bc609e1ecf04728d32c3d960dcb2b55c58cc16660a330bd982bcc1b161f730400825c475f6552b05845f2ae1002792b046683334159a1f1f0b8f83014c49243913ab097554f7960c4f051c858e45fbe7249058787eb413320ae906978c13c3d9e08e504b882e946996578b0f6594d2c2c661f09058485ecc1b16552b8b1087bc43ea2230abc95d70ac1b2e0c05246a85df43f5a5d7328c585c7ce4565d812d128d3347bce1ecf29ce8d32ce86a2f8105728c86ae4570b0f24c498d84b9525d54be15c2b34b85717ad3615da0cc2efa08fd0b7e88eac16d6176b0fb5858cc12660b3305b98282c2d161ecb0b15829ac3f660d7305c5830ac3de67ab2bde5c5c7cf72a1f1eb5e5c7ed497161f4d046683334839543cb84008cf0ce22a0d210fa85372e2f3a1fe320548c9042ec651cb0b8985a8c11ba1e3d0fa15472e3fc608530fa15072e8d963e412a4482e1c14b617db06028e7c4b9c546cb860285b8414da52f2b565c22ec1576179b052d82e6c1bb608db21f95732e1802794b0fce5332e1002171b044d88d7c2c660b330ff482dcc1a66221cb865c7e74196a0ab50bee9ed2c6ca20986b7a5c20042f020a330b19832cc16e629aabda5c30043f3a0c35041a8e882e6970bad176654d2e3fc60b730fb9858cc1666171b06e598d642e25554b8fce85f743d322ab6bca5dcea4c492439120a5828e4186a08351c085052e18021f9d39d498924872216392d2582bd4196a0ab51dc65692e17f66da1052d829a411b649d4b125c27ec3ff6179b06ad82e6c130e1ebb39245512e3f4a09710fe28248c3e126b8b04a95212e7f221ee2b825d9824f81239f1045d82aec2f360a5b05cd9de2e11b66bd4abc5c25c4124647f3054290e243d356b8b97d585a6a97170d030fd49e82c3f5a498aa1c5d962c2c7277550b0c87864130e71d50b1a5962e3f3a08bb0b5d8862c2d7a4a54a4c5d4554ee16518b9fbd85bb44b9622d50535859ac2c66093305798202c165609ab05b585c6c13360cab05d59722c3ce2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cb06e58226c970e080f226bc29b499ca39beac6bc2014d1af756121ea5235edd2e1fa904128285c13ae0a4f04449955c1bde1fad33c49f124b5ce3751262d82ccc3de60c8b0b658372c1136428706e79f65c112a0865211382922caaf1f8f222b9295c6ea24157044a8372c16661fad262d5055e11120ba5043287eb498b60b330f79829241452098f05369265cc0194a57844482dac3ed608eb0b1982ccc11660b730f6587bcc3e6642e7044a5115e11120c153ecb82d0c6ea20b6b0fb5823ac2c660b330459826cc16e6168b064587ccc12723c9505dc87ee43dd20a910b6487b2493ce1f08becbc7eb4f8924c5b059987bcc2d960c6b044d9d56ce90e435b3ead5265e11b658f1052d832d4156a0bfb3da5827d2dd2f73c738f395a5aed2f0825307655a5e1002179d0ff187ea4104a6de706aa87d54152e0b010640825743dde0def0fd69d85c3eca08e50b7287b943c5e75f5388b85c4c3f260d830f7687a74183a67170579858cc1bd61f42b38bc222419120a490b64829c485b20bab0bd5824cc166617730ff987a6cf8b67c5505788288c83ce39f12d3382b24dfa2175ab88bc22242e360c9b0b19822cc1b560df3216c82922ec2f08890ff19405c112a1ecb04e599a9c2c66093306c18586c2e36099b05d585c4c85b27a891a008274cd84e0da30b148366487f616e93e665405e11121fe305d28319410ca0acf211382924680216f306f9858cc126608b306f587ecc17160c9b0b8990f2c15721f42b6f3c2224c1da0989040082224c1da0ab10b5887c04b48d49e785d691b02e3cf0b43067e87bf4adcd41e784098376c1076179b06ad8251c8ccd56e78fd482094f9ce4ae6bd73c7eb4b5cf08eb24a68b4da95cf08890bce87bbc2f2e7826a173cf254af8d7ce7840085e743fc608133de39909c1aaa1f550580832041bde1fad325399a9c112a1f65047285b943dca1e2f3afa9499c2d9209ed053890b643d3a0dab05d585eac183a1633049982ccc15e60d8b0b8d85dcc3fe61e9b0b8987c24f8b67c550fc98236415e20a23353385e6c2eb609472d33820ec1ab646678b638fc8490955a679cf89641ad4cf0ddb1cf88efc4793d5267844487f8c102634010524858cc3de60df304d982dcc2d160c4b054d82ccc11660a9104258326c10f2680d0b8982ba419b20acf0fc987bb412a61f09051187ec4cb4e179b06ed8231cf34e3f210bc98236c10c60a5b05a387b8acb4f1e7b1b0f98b8af34f08131cf88b11cc5c60a5506ca85e6c3f0a08c704bd85e4c10b6086306a387b8acd4f1ecb04e5858cc12660db30f4582eac85b234010548828a410f20a6d0b749f9c4c01a0aceb253c22243fc60813060a82e9418ca086505679089c149234010b79837cc2c660933045982dcc1b560c1b0fd982e2c1b360c9b069187d442e26162d069682be415a6089d0fd88266411b20d9904e985c243c5e0aa305789689cb4b60a55054a87b1416f6177b0bcd8216c128e0cc735d45689e2eb6179b06ed8e27c73e21f9132ad5089e14526743053698032d84f080b0b0d8266cd53a3b8ab213c22242f3a7827846e82dac3ed608eb0b1982ccc11660b730f6587bcc3e663c9533e395f1e10ca2ed4b3e3c22542dca5bc6bde3c7eb4468d5bc784448f254611e0a48b9e3c20042f3a1e6904b4835a4110268c7041294584d2b20b4330e3858cc2f660d8b0fbc823e42dca1f50b0e3c26cc2d160bb9043299922dd8f08010bce85df45d02098705c385e1c2f360a5b06ad85d6c187617db05638256cee8e1e6904b4835a4186e65db0b6b8275ca2c268c78ff18342c1616163304998362c2e361e8b19239c4542e257747844487f8cd7f651470b9287c94194a17170b449976c3f52082505078892c6a220b8f0f658372c2f32163305998aa841466170b0f748c62aa28f080104449e11c156216b10f8082624cbb61fa904128205c142e5a478fd69f16c16e61f730b1982ccc2f660b6b0bf587d44c88e0c151fa494d2ac88f179d3a2d95d8af08f1fa904129bc1c3f5a4c5b059982ecc3de61ff306458262c2f1608cb0b658372c3cd6089b3943983b4970f0801044487f8c3c726187044a85b943dca0a490b89831c42fda7e5b0fe4823cc2d221733043087b04e1f96187844487f8c3f4a17a50b898292467861e1d0b1499b3412e24c1d3e2d91c7479297287a1439976c3fed6287867299e0a850f0ba525119d21c11296c87adfd87ca2990f1ec10b485d21e11121fe33aad87a743da6172906f25a21e11125c4d0472836648c0e458d0bbc82ca4c5996f079cf89976c3f5a4c5b0599821cc3de61ff3064585e2c11960dcb0f3585fac113675070407983b4131d7507b90387c3c3c721ff727039641e11120c89060a9d56c2dca0a490b64829c4159263fb0fe45381e3fc6089523038594c3e854607844487f8c2e261665054490f2ae40f0c010444832243fc6081330768293cd7aa0d950b2795fec112a0c65043285c4c14920ad3051485e4c15921f910ff6834c4185216d1257855fee3fc6755b0f4e87b4c41915bfbb2aa93072d7f71eef06f7829b4a7f708b5262658fee3da25a48a1fdc23941b32089528b0937ee73a20dcabafdc22243fc61e6d04b68259c14ae16b70bf785d7c3dee0bf9041287ea4bdf71fad377ddf56c3d3a23511ba855bee3eb20d2506819176c941662fab57dccf0c97aa1712b97dc27e41bf21ff6b17dc301411121fe3245d87d34b3760a6d3bdd87ea4caf61e6d06b68259c14ae16b70bf79af6c58820a6b0b35879ac2c6609330599828cc175616b30fb987eb4100234cd1ef382f3c12e27c5b0f1687c242c420ac114f283582caf708010444959ec1bc20be10ff08212418ce1fad2c898972c14d616331855837342ccd567bbe3987eb41002179d1a668f79cb0f64b8b0f3482da43dce1f3705eb8de1cc6365a2512e5825c43f8a284b244d561ee1002179d06aa87d543dde0acf0b768972c12e2166b15e5878b2ef77179d0ff182d742eba1ec304e18370c17860d1305898239c16ae0c5d0f2e8284c3c26) (ReplayFast.packedGroup 6 0x16330499826ac1b6617f30f4582eac3f9a1fc919238f6ac2d21421f9fbd98c6ce6de0a6b0b35879ac2c660933059982bcc1b161e4b059582aac2e361e8b0b59933bc85295fefa88a8e7c42dae0ddb0bed85e6c14b608bb062d82e1c6196724917ef8275c17ae1fd70472975cc69954defb18d8ec1caaaa177d2c77829ac2cd61e6b0b19824cc16660af306c582cac155609ab0b8d836cc2fe61e8b05d585acc3f9a57152277933bcba020a7104f682994822a3dab3f2d533be11120a490b9482ca490dd44ef84b88912ce63558ef921a8e9d4520a25cb0b19832dc3e6e09b30b4589904139a6acb31249d584931272490b6b82f5c174a30c6b9b7ce9d44b960cb73a0987cdafadf56fb059b575be3e9a08cd066682b34196e1f37059b9e5be2dc2716106929346a92df08890fac82fe480de1f4d046683334159a0cb70f9b82cdce0de0aa104129a5641a16170b0f85858cc1666173305798362c3f560dcb0f35823cc2e125c5b0524878a42c52486f8bbc8275ae0df1e633b4787e54d1ad406fa52682094166e7c770bbe837f4f75e0aa13f2c9a562f75f768f0fca858943fae5a253d9c9da6c8a260cb6bed7c22243fc671af2757879b412da0967052b85fbc2ebe1ef705fc9bbeae35f0ca70b8b87abc2ede0b7705fc99f5c44954eaf844485e743fc6452f05ae8270c178608e705ab82fdc155e082f05fc829b4da5e7b310bbe96894ce5e0a490f788339473961e4b04a58352cf6721633049982ccc3cbe0b733ee8878cc1816405ab397c20042de61ef33024824cc1666167104a5834cc6795432f84b89f124c0927fd4b697c7d34119a0ccd0f2f9063c3f3d452f840082224c45e1e8106f085f84144e172705fc829b48c5e1f4d0466833342cce418f0633518be945e1e273caa9283c18cd4a2f85d285ba4816e0db8b117d70bc13f20bf90f3b570be1002179d23e785b34ef9e0d5505aa85d543eaa0a9705808320414ba095d0fbb92c6c8fea166137fc88beaef9f69950bf399f3e9d6e4fe2a3e7c2004fd9e0d810bf38785c9fc60d17053682dcc2ee61f730b19824cc1666088b05b585c6c3d160dcb25118dd44102e79550bcb83334d8217ecfbe6787ddc1aee0a6d256795554cb1e177d0b3b9ece4e86a16f6a567c7d34119a0ccd0b7b9063c15ed7ccfa66796b9c6ea25dc2a667c20042f3a0d550faa82c0419020acf0f17829b4ae9e09711d83961ecf8b60bcd3f3887bc4ebea4bb4aba7c7d34119a0ccd06f79063c3ddd6b4fbafd9da3c3eee0cd7051385f9c16ee0bf7053687ea4ea9f698f3bc79913c1bf217f90b0a9eb8cf2aa0af7040087eb4760e3ee50b768972c96b675110535859ac2c66093305798202c16560db3065582fd4a89e178130cd9eb04662a4d5b2c895513e87b60800b227dfe3c101a48d50fd682f34fce279550b3b9523cff5616f6bfc7c2bdc91aa177d0fd69462aef1f0b1516ef82f1491aa56b137d8835dc2efa16630fd69563c179a7e711cf89af54dd1e0a5505f15563ea3160af6b2c7d55542efa518b3caa82bdad31f1f4d0466833342dee748f057b5063eb49662493ab0919c2dd1f09472f6a85d1aed1f179d0ff182fe4c21e0b5d0bae82c4c11ce0b57224787d34119a0ccd0f2f87e7c14da748fbf389523e9bee53fb17405123e14da790f0fcf87ea4f662177d0412820049bee1e5f0fd69f1241b3a7fd50b0e82bcc2de609f330249cb442c6609330b99879c4792a0b730b5587cac2f02170906fa87c841242178cbc87c7ea4104a710eb487c2674181a36ceb887c7eb4f89225cab087d5cdca6ee56f70fd482004104a59b7390783604102e0a6d25079e5542f2d4a0f9a3c8972ae41f080104449a03c3d020de10ff08789c14da7955063385bb44b962d51067e894b2d01f08010bce972dc1aaa17550faa82c041902090f053699fdcf2aa1eeeb3fbdafdc4b961fad23fa9d7d2d7ef08890fd68972c2cd675f5049982a241b660cab2fbc537de3f3a08130f66822d4c7ae09fb0bfd85e6c3cb61f0706438261c118e174704168fc84b1626de33a3855bde1002179d05c0879a412d20b690be387b9c186e088106ae85b5c3f5208253e3b85df4100a1fad05369ece4aae20cb70f9b8e654a4360a6b0b198287415e61e4b041582aac2c36099b0444968942e6a0a49343c8279471955377840085e74cb6e0b810f34825a41ad20b690be387b9c186e0d010b2e83574ecee17a90434834547ba20af30b19826cc2d1630c6bb3bc20943f5a631b28899f1dc2efa09d1367487cdcd0ee0bcd0b19971daf8ef2b8b0b6c571de1366168b05358a41474ea30c7065b82e9489ae0bd6b43bc7f8c15e609ab0b0d85c6c133624350b35824cc1b661e8b0fe582eac143641150fea85c4cbb6e799518639da6c1b460c1504e9576de10ca09ed05388c98ccfaa0d22b2dbc20943f5261b72cdbc329c2e2e1eaf11258d344a8a961b7840096adc1b024eb70fd693f8a9d6f0b730fb9858cc16660b6b0bf58fee2b56f080104449f2dc3d020de105f085f84f26d7cb7a65b972de91aa6cb78fd691532996f08010bce8355416aa17550faa82c0419020a5d04ae87eb496362086a05bc5a2c3d161633049982dac17d63fb8ab9bc200411121f4d0466833342d9a58370b4087a041bc20be10bf08212418ce16672c6b8789c3f5208253c9bc349c3fc6763705b585dac3ed61633049982ccc2d160b8b044d9abeaec6f1fe31ba89b0dc182a1ee53e1b8360c3d06171311cd87c6c5822525abe1bc7ee46e821f42b61bc5e74e8b608dd312d87a2c12660beb3223560de11121fe337639cf5c2e4a1f250b8b830dc3d5e1fa9041287eb4112a67d78f658372c2c660b3305b58dd4498b573d7a46b9675cbbad63d784fa87bd4106a70caaeebd375c10ae45d6a6ebd575c2f2e45d6aaebd635c102e45d78fd482094e3ad59d78f9b832dcb1ae16d6b8ebdfb5cbdae76d72c6b87fdafdaf4ed72f6bd58ecfaaa1f0ea76bd9b5cedaf170f04029ece2cdaf58d7048787eb4b5ce3751262d82ccc17661ef30ff98322c2f16)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17bb0bed836ec2f0e39f11740aa9043f2a09250b93928bc3c4e63ff2fef87bb418ce315f2ea4828742ccdaa41b1ff9067b9483dc4105fc9e1fdc482565b041299f3bc48363ff05d382a5c3d2e1fef048f9497bb88363ff4a2082554174e0a970f4b87fbc123e659f0fbb65106c7fec8412eaf832c4178e16970bab85f9c1b2ee8418b708798cc93dc841bc3fb1a0540820bc70b13834942dc2793ed020d8ffd4d02ef8106588595c2eae0d2525c57be06aaaa1e6306928340cd4be0c01064498ffc2dc20c0523df836c4176208d755c082f143f8a4124d5c0f9604a3165d730fcb82f34b44ac381048ba76042c2dc381b1ff9789489ae0b173a1a8315b3b031fe305d2825c4bb2a089506c1823943dca4ccb0b8979606182ec1814b408595414da518b0fcb82144179a0b310628a860418ae63ff1cdf827ec78425b7ed0c0cac3474e9c1818fce98ffc2eb608db16b185e6c14b608c7055d82d1c7e420a3904be888432d033d1128c587e5b4d0317e72b2f71a0610ce0d9738af7ea063f6aba81eb8085eb5050292815b8087ddc19ae17e7051382ddca0bd92818b3487f1c2c6e0d37618060a0617f2cc810b3487f1c13ce1637069b9596b990308010bce98ffda102095506aa82d542eaa1f550fae8269c174e0a970f4b87abc3fde091f05808320414ba4a9ee840c20042f3a63ff252f879a412d20d6905b485f1c104e1ee706f3830dc126ef7018f5b91c7b6e031f59538075c062d6e17ef10ab91dfb4e0317ad75808329c112e09af0f378c504f8e5eb018400b4c042d021e813ccf827e41a4dd301b1ff9e27d86020955768070c06ecbe799f047e85bf4162a23472eaf7b406174e0a970f4b87fbc123e6a7eda80d4ffc3f6a0acd5480b84042cd21fc704f3858dc1a6e09b7063ba280352030b25055387c5c146e0daf04b7823bd1401e101c00082d8411c2fa014f008347c11bef200cf00e580412aa0da70b4b824dc135e081f04369f97b2c03f2010b368359c2cae1e6f58007e80613c20bc7041385a9c174e0b670573a280610da5d5ef900fa00504020cb106e38225c3cae1f5758006080618020b4105cd8256c2f360d5b04a385e1da0020bad480082d3c171e0d27040098ffcf13e659f06c093f8c621e765ef400c5b0c19ce17570fb787d7d6003086d2ff274006c7fe7154c800c5adc2fde175f10ab9d97b000363ff047b87ddc19ae17f70bf38289c3dee162705fb87f9c13ee0b770bd69c17aa7ff449f0f3b58ffe3f3a081306ee82f74160617030f818220c13260d930bb387d9c12ae0d5705db835bc143e0d5f056f833743dba7cff0fa682334199a0acd16dc8597c2f3e0a9f0f7c82fe453e216e106fb5f3fe59a21fa93a7f993fa99ff4a4d2e155d3fe8efe0bfd223f593fe153e1e63246a85df48f1a60ff0b709b2dc1bed60ffbfbf83494befd7f7f8fd69b0fabeff1f59245f8301495b60bad219f8597a8eff086d3b2f5edfe16666254adbfc7e742ff61ffb0f2d8356c2e8e1ebb05f1970fc68e56d7f8409822d45c2e1ecd04fd837ec2ff6179b042d8796c3e0e0c8704638381c2e8e082d36f185e4cb1620b530ba985a328cff6bcb3d3fc33dc1a4a547eb53fc7eb4a4fe1fa9292f549fe3e9a08cd066682b341bde1eef3cb782bbae8ff17ad252f551fe153e781b067b511fe2f5a799ebc3fc25542f4e169704cb82ebc3f52607f8fd68798cdf7e565b3f2f5befed87e1f5906929e67c91aa47bf860087e742efa48bf046a83354183e161f058f831042c820add04ee85bbc180a0a6d064485bd413f60dfb05fd85fec3ff6179b042d8296c3cb60d5b06ed85cec118e0b3b046d85d1c3d7639f11f9088544147217e328c58b19c13de0bcd223087cc43d3208a90b5487a142e4621870bac522fee2be1f9d04099462ccf2a56fb0be187f0c3d26085f1c2183014179a4d252d9fc251c168e179b052d82e6c1bb6778aa19fc3734737e09fb05fd9b6842f360a5b053495354cda9793f86008322412820811060887d9c2dce08673daa92354180a518b053382f341662175b046d85e6c14b60987055d82fec14720a6d1d3387e72b87f1ff915d15b0feacb6799f0b1385fdc11ee0df70ff3827dcaf3d683f8f538325c175e0b6f067793f7cacb61776afefc5bb468f20b9ca7efc7d641a4a799f0fd78340c2dc248d505369462c18de5d73060282f34d3be5edf0f7a859bc732a620b2e2a8383c3d6a16b534055a77e537e4573312585e3c2c5e0e0f29ea8333abdbf1ecd31eb5bb7e172e16ef372f5db7e18021f9d0bb487da4184e0be70f1b836dc2f6e0a7729af98d7c3eb2799f0b9b8301491aa177d041c822ec1576179b052d8376c11b639f10f318349414da0c8928c5822dc179a3d1124ea87cc43dae0ac90f689ae54e86a0ab6a9afd0d7cc6bf565b056b50d7e3eb2799f1e855757e13f20bf906eb98c7c109e0b270bc78798cacbe505f28af9c57e172e6e5ea8afc5d3c2c2e0d4f2b7d5f97e11ee505f1f665b97e153e1e9f2d2f5d97e3f6a6832ab2fc5fdc1bee1fe704fb9c17ab4bf0c9f292f5a97e40be45daa52fc7ed417fa6832a92fc20042f3a659f382f8355416aa17550faa82c0419020a5d0fbb82fe4953e6f9f05775c17e80be505f8fda9f224d065405fbbcf82fe419ee6f9f8f3198c7cf73d779f8f3195e7e873e7b9f2b2d833daf73f6b4f04e287e5410aa0995049285894fb5d439f85509596c19ee48d50bbe9e894138a6818b2cfc7d64c53e599ebccfc7ed4d855599f8f3183494fd3e0d03324f8a72c833f0a6d1a665fa7e1002179d3c0d8355416aa17550faa82c0419020a5d057792a7ea53e7fe3280a54a7e2efa7e74b14fc27e4162a1e63318f9927c3f1e0c4f3e449ea4ac93f1fb52b7d5127e2dc20c4ebc4fc20042f3a0b810b34879a412d20d6905b48209c3dce0de7051b824dc3d6e0bb7238fc21dc1a0208810fd6925bc19ae7d1f318fc2a84bfc9431f98258c042fa3f1e6306929f5bca27209d1060297fbc9bde09150fe282f1417ae1fd739b79087c14d6166b2e80829c413da) (ReplayFast.packedGroup 6 0xdfb053d8baec109e0aa16d90837641a1e0ae9040282d946439af11844487f8c15da1e9d060ea6c442d920a490f0e85ca42e260895063287e9572219b1186448204c3e3a0ac90f68879341a0e179b04fd8281c2d0e2ebb040e82a8411a60dd90546b244410a20d0ee688c79343fa24b6305466d446af8623ccea88c2c743da21ff13f58694461002179d05cc85e6482b5b9118ff1859942ca67988f488c2dcc12521708e488dda5cfb2e4becf888d321c1001b1118400943f4f4e20d0b058585c2c3e161633049982ccc2e660a3304458792c2e361e8b06e5823cc94466783314387bc4112a09090b38834142f021f990f226a846c7fef1e0e508c30043f3a16690bb487da43f8e0c2704f382f9c2c6e0d3706dbab04415aeb4e13f0e6b0463eb2a0110fda8349419123d0b060285f6411760abb0bcd8296c1bb608db1cf8a83043e9a08cd066687cc4156e08b70f68927541591a0118b9b82b3488fd801184fc82fe4162a0dd70600832250fc20d4106a48235c3fcec7e10b70b9f861a4aa7e18536b28838fc3cbe105cb61f8717c216a704d787dbc16eed5e10bd7b2f86159aba80c5f0d8ffd07c20827049b87adc10ee0cd72eb7a2d0307c363ff7af082554134e0ba70ff78247c3eee527f43a07d786164e0d274af075786c7fee840caf0e97841542b500d2f0d8ffc3cc6b1e1069298c842fce17f7047bb3d04159a0cf778f0c7eb4f73db1e18ba78213cc7feeee10b2b827dddd82649f426082eb4159a5d5ef770f3b84142eb6e0e770d8ffc3f6a649f35a76db878dc20cf70566b1304175a88c0e370fbb04189e0bad0566b1303b5c31faf0566933fbd5c30bf94cb082eb5a5c21faf05669297ba5c385610fa682334199a0acd0b6687c7c2e3e08670f4f8327c3f4e0d970b77a538569c3375104129eb9b29c3a0e10be299e24f8924c5b04b882cccc0920bb30ff98322c2f1608cb0b658372c1136f7a17070dda5c850da0e1b1ff87b3dbac2fd610b9c8201410a2685b0f329d5842eb61f5b066d82094fb127ae7262d85e6c10b61e5b0599826ec118e1fbb0b7d8232c1b963f210f2a87d94e6c608950b6485994b9e21f42feb0c2c3db6420c4eeeb0c315473e2624906ed820942f36175b0bddb9585af420b0ef2b0c3004c7fe0851563061587990208670fd38365cddbd9961d4b0a5e843f4da961f8b0b45852f420d96f8b0c5bbc159a787ee8b0c3004c7fe4a4d04128219c3d3e0c9f0fd7a830413a21f4d0466833343e3e171f5bd082c3c10a2080531249d585d6421fad262d82ccc17661ef30ff98322c2f1608cb06e58226def421ecf0f32bd18414d239f139b68376c2f36175b5630c2cc42da243b1332d7d18618021f9d040998ffc4c82175b0fad8336c2f36085b0f2d826ec3e0e0c87046387eec2df6082d1f9087954643a1f6539b187c642e3208950b6485f74168216650bda87e4cbbc5f7a1a5c38313b6f43eb216bd0d83b4189d97a185669d1fbcf430c01064498ffc3f6ace213afdab8843e9a08cd066685b3541420cb104d8836c41762174906e38379c112e1f81052087f9c18ae1f9705fcb4285cd4291a10fd68305c790e5ae71ba89316c16660bb30f7987fcc1916178b04658372c1136161725c3a5a83a34308b52c7864687b64263ff041287eb4cf127c492d738dd4498b60b330f798322c2d960dcb044d90a1d2d4344d7048b79a86c7fe177d17408261c1b0e179b042d85d6c1a761e7b0f9d85dec104a1fad336699e24f8924c5b059982ecc10e61ef30ff98322c2f1608cb0b658372c1136d8a10b9c9da5cfb2e3b81044a90a1c1b4a0d85048b762863c720c17342d85a54c8b61617058bac286970e6886e850c2014182edb210b0b682861912081331ff9ad3c2eda1f6d06768359c2cae1eb70f378324c13ee0a5f05cf82fe4fce2cb2104028323c129edb2184129da5dd6431fad2d738dd4396430c0131ffa14843ffa0a0317408261c1b0e17870bcd8216c1ab60a0705838256d2a42085105c89876c16820d752d6a65486c7fe0b31064685b44f6958521860098ffcbdbe09fb06fd85e6c10b60b9b070387eb4104a5ae71ba8b7884191e08510598832342da23570ef10d83b4129d9e2186008e9ec9f41ae21db10a58839c4363ff0f4b87fbcd69db6218be3830dcf13d9621c310832c41b8e0897506061886c7fe6b4f06b38595c3cdea0c0f510c225c3caea0c0e510c300419121f597760832c413620bb105a485d241b8e0de7044b8795c3f020a41506087e74c7fe1f4d046683334159a0c570fcb82e5c84c20c0569e0a008413f617fb0ffd85e6c3cb60d5b04c38231c2e8e1ebb1f9093344b16180218fce8204cc7fe1ef51940832d42fba098706c382e1c2f36085b052d834ec117609470f9d82b1c147216391f9087a642fc60be30b9185e4c10c61758e9e0c7e74102663ff04289216dd3821ef51940832d45ac617dd342d8261c170e165505ca85e6c14b617bb0b238251c1b7617e3059c8328c16a60978f4e0c7e74c7fe09fb0bfd87fec2f361e5b06ad8261c118e17470f5d8fc8414725c3f1d4582f8bdd83b4c1059282a9c3e2e0a3706d7825bd418263ff0fa682334199a0acd0b66859bc18de1faf0681830149cb61ffb14df915ccc4961fad06ad8c13c2c5e72fb0bc78333c3d7669df051c87b2c1b9609992b556d306c7fe1e63324fa130549830acd7d4071306babe6c2ac260d8ffc193e7d6f0fd38227c2f5e0aef19d19e06b1183162704fb85eb4c7fe754f067b7830613f2178ed060f3d0417f29f410f1b836bc3f5a683ecfa0d72dc12aa0d376da073d072e8287414da0878dc3f5acb40cba0fea0410da928106d7b2d030e830955069b836bdb6831fad712066d063f5af3412eaf9db7b96835d5f341f62d062f8e789ef9a0c2004111263ff652087a0413c20de10bf08371c1b4e0d670673838042e021fa76aa082fe5d0820a26eaa0d8ffd0a820a270b7099a6cc93d85418fac98ffc3cc67b9f1a3c83674173a63ff0bb08338445560b9b062d8256c2f360a5b06ad85d6c1a76)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6b3dbf87bdbf7e308894df8821257be19bf1c2f8a2fc4152e1eaf506062fc77be217170fb785ebdabc20b772a2a820942c661ecb11256f7c63f5af340eef8c20042f3a63ff05c0879a412d20d6905b485f1c3dce0de7061b85addee0185f186588371dd441b9f18466833342d9a0cb744f887cdb93e31f154008627c6131a09cd58f8c2035dae209c50b8abbbc42ebe1f5f52608227c104a9ef1eaf087bdbdde396f10bb787dbd498217af0412b578416ed96f18bce98ffd55e21f5d04d382a5c3c3e091f353f820943eedaaf1f1788239c19cea4c10fd382095abc20a26f178d8ffd39e2b371043bad884bade0825066b673c62d8663ff041282f143f8a0bf70557820bc180ad5e139d48c32cdf22524d05508825c16c208e12d2a82e6c3f360c5b0b2d85e6c10b60a5b0f2d82b6c1a7608bb0bdd879ec11f6168704a387b1c13b6093b0fbd82a1c3f0e09c70bed836ec158e08871cf88fc84c7fe082d56d8b5444fed63c5121f16cdc63cc608255260a8e44c7fee7b16770919fc45562ddf053695ac3dae31fa90f31a17443f6ac0316cb88595410aa39f16ae88376c2f3609470536a8ac3b2e3179d0ff198ffd8ce2175d0b6187b0c1786d5e105fbaf7443f2a09250b1298d0d2762c3b1041782abc1542168f0b748f46c14960933058582b641b320b4ee338c5e74c7fef0710fae82a5c3d5e17ef048f9a9fc3eee9271677087e5527619271b1ff82a8445560b9b062d8256c2f360a5b06ad8251c1b7617871740a51c414da63ff11e6651c63f2a09250b12b0ec4159e1e2f048785ba43f1e08e506cc8d32c9bf60ad8f838c20042f3a63ff47d8879a412d20d690f73830dc2d6e08775b10975bc19ae1fad24b763ec7b362e7b16af082ddc3dee87b0f3d8c5fdc1a0616e12f7461ec7abc2fdd10fca82494c686097749d882a85876216770fd698dac3ced93b1b1ff9063c175a7b9ee1d8d8ffc19c222ab0bb082e6c2f36175b21e16b6c63f3a081331ff87b8c10c60a630bc985f741aca1f830f2a8334c51226eb0ecd8c7d65d9620a550fca820156c62dcb10400822256d620ab10b5885d5c3e020989040b8285d9dc255e305b9858cc16d637512d236dac614dac6b1677087a3db642174ee358d8ffc154222ab05cd8256c2f360d5b04a385e1c3f5a82b1515895ac45d02431f6f1868ac63f3a5f71040960ac6c7fe177d33c08963bb96308897a5887f8bd96308890ff198d0d2962f4b18f36825b414ae5efaca58c7e741026c6315b18bf7442f861fc304118308c2eaea0c10536a42c42efa3f172d9f8378b21630c010444832243f5a66cd3e249316c16660bb3043987bcc3fe60c0b064585e2c11960dcb044da04c43d1e1e39045aa34c4c49240612bb897355d2620b410bcd85abc190e09ad055682bc42fe20c1d056487a742d921eed3aad8292561426c86c698d8ffc15420ce1115585d841736179b0bad834ec2f761e7b2ea4879946e2de931860098924b67e40612e6a8278c2f360b410f4a82dec10120ac4c098d83b42e9dfe31b366b24441bb1de31a62d82ccc3de68e3133669b4731c630c0f2cd18203b6c6363ff0fb79c6bd9dc20bad29a4718c6124a16255e1885c5c3ede224b05178233ce35e1ecb06e582eb42c660b3361c882dac2e160aa11ba89e9c378639c310babafd433863bf5131ff8345c3c2e0a6d61c883384455617612af182e6c16e617730fb985e6c2c660933059985d6c1a7617bb044585c6c3d160dcb2ea49288c102dc031840082224c7fe16810f408378417c217e104248312411ce0ce76af08289daba2f5d131a1bf744132a09250b12b2f44fb5e0bad61c872f46c7fe0ce1115585d841736179b0bad834ec2f765d495ae87f746c7febdd1e77088aac12b60d5b0bc38ba04c7fe7a24fae8c20156ba379370f137574610aa0a690634b3b8419c25042c2e8e634410aa0c551cf88376c2fb6179b052d822ec2f760c5b05c3b074411cea4c10fd3707462f3a1fe331ffacb44159aa4c13d9882d742d8609c305e182d5c2efa564d104b99824c6c27249051c82abc2d1e082f05a78266411ca09451e088d32b65a3089f0b4f85ebc166e0d97057787a7cf4feeae10550828c5f1a263ff0fd699b34fb124c5b06ec82ccc15d20dcb64889996c161df8d18bbe8e63c175aa650cc68f19454982089f0fd385ebc166e0d97506082b3415de1e9f3d3f87d65bea2bf51f59095f0bbea3eae10550bad44b4aa1fad262d82ccc17661ef30ff98322c2f160dcb0635879ac2fd6089b4ea882223d6a3088905d6a994498b60b3305d987bcc3fe60c8b0bc58372c18d61e6b0bf58226d3aa37ae733668376413b20ae9648882c3c3c72f1110402821453ca20a2958a88313c7076a5110628828cc4786163374889bbeb62a363ff0bad87d6ce4e233210bcd8216c18f209bb0fdd8c8733ca3088905248d8dc2d9209ed39b687f241b4a1f430641835e34ca32d371ba8719461112179d0ff198ffc16ba175d0b6187b0c13860dc305e18344c162608e705ab879743c26169f292682b3410da564d0bbe83494180a73a9326882a84412e0b61047082e6c3f360c5b0b2d85e6c10b60a5b0f2d85d6c1a7608bb0bdd823ec3df60a0704a387dec150e09c706dd82b1c110e3f21135b9d444105a0d9d05ce8307415dae391051485ca4fba24f711e28858cc2e624e55140d82934155e63630b3187b8caad617e50fe978e4661f60888d1c8c7a7ca8fdc391b1ff9843c3f2a418edec8c30043f3a0955046a8335415aa0da70b4b824dc135e081f068f87ea50022607f78b087d34119a0ccd05f7827bd6322082568c8823db6323a19168c8c5b841a060c052daa6864611eeeb21053687eb4cd9a7d893e249316c16661ef30ff98232c1b96089b51488376c17b6179b042d827ec140e0b07175db344415420c1d06ec87a7592220aed0687821441919a2918644abc45f1220ac9051487b44b56609ed053887a74183a1e4d068385e6c140e0c8d0f0882144b3aa0d0efc48d8ffc3f220c8d05038381c120e179b042d8356c1376) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd329059282a9c3e2e0a3706d7825bc11dedae165b4834942eedcb69e99482494a4420ccf473487d34119a0ccd0b66859bc18de1fad053698ffda6521ea7064b828dc3c6e0daf05d7823bc19ded9693f389a16c1c1e554d0bc7765a7a6520b25055387c5c146e0daf04b7823bc1542a6515888785a7a6520b25055387c5c146e0daf04b7823bc3f52dae16334a39a7a6520b25055387c5c146e096f0477a83038cd3d3290f538325c3c6e0baf0fa682334199a166f0637a6ca42eee8fa9055088aac173608250bcd85eec3f5ad329059282a9c3e2e0a3706d7825bc11deeb21699482a9c3e2e0a3706d79316c16660dcb0bf5832241026d329059282a94134a0aa70f8b828dc1b5e096f0477bf8c4cd9a0e0f06ec8201410a20ae90b3c63ea75d52177d053698ffda6521ea7064b878dc175e0cef174087ff4fce2098705c385e6c14b60a070b4385f6c191208130f8eb4ca419921ea7064b878dc175e0cef0f2482a4c103ad1a9062aae6a41c1e08511081a54842da20c4d2eea6e6a7a6520b25055387c5c146e0daf04b7823bced2e178ee8d4f4ca4164a0aa70f8b828dc1b5e096f04779a16c2f1edb2107076baa7a652daa904028383c2f1ed329059282a9c3e2e0a3706d7825bc11dedb20ed54c20943f5a63ff699482c94154e1ea70f8b8325c146e1e3706d782ebc12de08ef06779eb9cf89267891ba89316c16661ef3064585b2c1b96089b05369ba3cfce263d704fd837ec2f36085b05cd8376c130e1fbb0f23a78842caa17e35f948383dc1c238e706676fca618020c890fce8204da6520cc904d287a9c192e1e3705d7833bc152657a1108187af42da243b1065166ca7a6521ea70f1b82ebc11de0cef0b70a9f83a653832904db831dd93e21fa9650860ca618020c896d6487904128209e104088304414221611046482f1c104e16a705d382d9c15ce16e764f88204cc7fe09d14be482a85ef9216e10b1387ea4104aa0c10fa682334199a1e670533aa8a42eea1f7517408261c1b0e0b870bcd8216c14b60a07058382b1c191a0a8d0f268253411a60bd30bc96a8a63f5a0a6d040082224107ea651061f9316c17fe0b3304ff82ecc10e60c8b04658372c2e5617eb0b7f837d419fe1fdf0fbf85dfc16fe0d7f04bf879fdfc6266cd0f1c827641bb217df7888829fc3dbe1fbf049f836fc3d7e0abf0f9f8277c1a421f510544858a416520d2922c693073ef930867056687ea5750197c9d3e487ea54181a7c9b1ff87d34119a0ccd05668799c14ce08670fd4a8f245d0209870bcd85d6c1a620c55059868f27fb9216270412bc723fb931f9d31ff830141a4a0b310bad87d6c11b633010bcd8216c14b60d0704c38381c15760a3954e485f74196a1e7d04a66a7263f3a0835055e82a33e39363ff0b13beb243f2a085504ca824942c4a17310f938229c2eb61f5b046d85e6c10b60a5b04c382cec3f760bfb35e182c9caa9a0926fd64d8ffc14da6d7eed64eab24132e0c1f5ec86ab262f3a1fe36ac482d742eba16c30f618270c1b860bc3068982c4c11ce0b570fab8237c3cba723b04e887ea509921e5f44f887e7c199ac8c94da461326119a7b310bbebcd247756db497864b2327abc22c2b0b4f7c326c7fe0bf72b26820942d3e448f049285894c442082f0557aed245082161d0f788986c3c960d4b05a5858cc16661733053587aac1456690edda4ce4ac1001db49d5a4a6d2617ee082545a46ad263eb22c2b314462d26e21e0bf6f9a4d8ffc3f3ecd490b4fb578417ee0dfd550888aac104a419f0492820bc3f5a432ee6a4c2ff417ee0d250602821b5e892e64974a4ace2495c20a333968858cc2c3a367af4a4c7e74c7fe0bc50fe291294155e082f0b3199824f81239f1045d82aec5e3e179b052d82b8c3e460b7b04c38231c15f617dd04ac90423cc931f9d040998ffc154220970470878c417360c5b04ad85e6c14b60d5b056d879ec11f6168704a387b1c2fb60ac70bc3ace247e420bc50fe282abddf12082efa24c7e74102663ff4bc482f143f8a0aaf04179c12c412e08e105cd8316c12b6179b052d8356c15b61e7b047d85a1c128e1ec70bed82b1c2f0e39f11f90bbe275b621f230b9185f742f2609590bf29c7132f13086d63c482a856711c789b565828e4169e099959c492b843c6672d1049985b9416a27d94d9c4c2004ea220b9d06ce9ff542c3a0af33968858cc16e6162b0f8485c243ce20c2d0bc087c842ce9d589ecc482fe43e2ac9f152608795c3ebe9ef1044f76627bfe21f4d046683334159a16cd5f44b862580121fa97f44786261b8e0d670b33ac7c418cdfe898f31a7a237d130de70f5bae7c33d130c010644acc2419620db10bd885d24112e1e97046b82e5c3f2e0c576d448f635cfc1da898ff38209529120aa11e4a828cc1a661633059985a2c3d960c8b044d829b4c7fee7a10fca82154124a1625048b82c5c94460c1768d08f44329130a6d0fd698ffccd9a7ae73ec48dd4498b60dd9059987bcc11960dcb044db2444116aab094b848321c150e179b042d8251c1b0e0cc725d88ba047e42091705f1ac4442cc60b16cb84c26b42d5a1663060e82c5cddf67a7104f687bb4eab628cad584c24942c4a0917588882c5b6613d4095684b7425fa12b1f10ff78337dda11fd0984af837bdda11dd09842f87bbdda13d5e17a846b4263cde0a6f58f8821bbea1363ff520488aac2ec20b9b0fcd8316c12b6179b042d8296c1ab60a0704a382a1c158e17871740ba825aba23f217f0485e5d13e20856ff04e382415ee0825053698ffcf5ce37515a886382713e216f70412829b5d64263ff2be1b1ac456ce431f04028373caac6172ef504c32241026176d0fb6823b419da165704fb8297c173e0825053698ffcf5ce37516f108323c10a208b5064682ab418c67b4aea04c327c2e3eb1f10f8f69027abc2aa1104fb8297c173e0825053698ffdcf427e71042a82494e442685b0be78253caa9a0c8ee004c59b43cae0c5f58f88367bbfe31fa95260b77c5f7e20967052b8795c2fde1f5f044f8b105abc2) (ReplayFast.packedGroup 0 0x34ca5c182e16904e2821543f52))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 2 (by decide)), (sz.holeEC 5 (by decide))⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 14 (by decide)), (sz.holeEC 17 (by decide))⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 1 0 (by decide))⟩, ⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩, ⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩, ⟨(sz.scIncC 5 2 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 6 2 (by decide))⟩, ⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩, ⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 14 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩, ⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 3 (by decide))⟩, ⟨(sz.scCapC 17 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 65, 85, 86, 97, 106, 110, 113, 128, 145, 152, 174, 193, 212, 215, 249] := by
    by_contra hno
    have : (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 25 : Nat) ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h25, h65, h85, h86, h97, h106, h110, h113, h128, h145, h152, h174, h193, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b12 b32 b42 b43 b48 b53 b55 b56 b64 b72 b76 b87 b96 b106 b107 b124
