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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9866109059)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 91818818592899)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43432789794823) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (leaf 97316511015053)) (.fork (leaf 88520417976457) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 30238650327047) (.fork (leaf 84023517546408279781031942) (leaf 118208171532423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (leaf 13745439023113))) (.fork (.fork (leaf 48929945346057) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 121506572230805)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112224777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 59927477723179)))))) (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751766697)) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018)) (.fork (leaf 33538661834773) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 1499191) (leaf 34638307680279)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 46734412128261)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 43435608825863) (leaf 98531217821735768226848834))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259970569)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 59929625468997)) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61029271330891)) (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61029271330831)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 113813078204559)) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 51132995510293)) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 135804116164807))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 136903762043081) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 1826911)) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 1843297)) (.fork (leaf 53332690018385) (.fork (leaf 53332555800657) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425509)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 62129856913457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 139104664461493) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 2039929) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 141303956300009)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775456441)) (.fork (leaf 136905641238745) (leaf 136904835801273))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816731) (leaf 16846315739)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4260103) (leaf 4227337)) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4210967)) (.fork (leaf 4260119) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (leaf 4292895)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4243813))) (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4407735))) (.fork (.fork (leaf 4456887) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4424133)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (leaf 1990691))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 100067235512366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (leaf 1925235)) (.fork (leaf 37850546188) (.fork (leaf 37984780302) (leaf 38656098346)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39595999320)) (.fork (leaf 39998783592) (.fork (leaf 5046837) (leaf 42149421623)))) (.fork (.fork (leaf 5227125) (leaf 5309055)) (.fork (leaf 5390985) (.fork (leaf 5472915) (leaf 45639508545))))) (.fork (.fork (.fork (leaf 5653161) (leaf 5735091)) (.fork (leaf 5817021) (.fork (leaf 48458424905) (leaf 5997267)))) (.fork (.fork (leaf 6079197) (leaf 50606170703)) (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6349397))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x4fde63f7942c50a380551025a13f790a4c077407bf83e3c1f2e4a0e686b814943c553f790a4824be47abb42a1165e059802cc82cd80f8c87c445af816c88cc44fde473b83ad80ee8077607bf81f001f2e07cc285d8a1d87c720796598407a1a7ef214980e74075903ba03dfc1f1e0f97021712e76552d3f790a4c077407bf83e3c1f2e04b42507342849fbc8526039d01d640ee80f8f07cbc7eea7ef239dc1d6c077603e002cbc0b30059903e321f119fca078a6838a10b837a48db64290036dc1bee0b5f27ef214980e74075903ba03dfc1f1e0f972469824590c92cfde4293014a814ae073a03ac81dd01efe0f8f07cb932006668079644e3a140808aa097e09ed503345f7816c88cc44fde473b83ad80eec07c003e6040e90c002876038ca38d91b6e0dbe070f038bc1bae09164324a17249fbc849d073b83ad80eec07c003e6024bc194e05c0281f21548a08e0796422a86381917888be02c8b125a7ef214980e74075903ba03dfc1f1e0f97207207a1a7ef214980e74075903ba03dfc1f1e0f971f1c81e8591aa1e5a9fbcd026428101e590f42cfde429301ce80eb2077407bf83e3c1f2f23560a400b5f233113f790a4c073a073b81d641d6c077403bb03dfc0f800f8f07cb81f3081122a0114f584aa47c7c8671034401a540d4c06a8036a816c885b6287620bc21c291c2c8db7036e836d80dd40719037e0391891488aa70647b3fdc0f2cc9e70fa28f578200a24590ba0864967ef2127414ae0e77075b01dd80f8007cc06538949d31c085ec045f0a14063353f791cee077603e003e5c0f98043d94a54fd9477f01e109bfa04b495110401448b33c9d104c0414043f0110c088804450223012700e5c0730073b01cf81d1c0e9703a6137f40c92c662023013db9085c4f71421e839990968052023f722cbc0b30059903a221d099f4685760577040e90e32871a471b236dc0dba0dbe070f01c480e52058942c522c9d0b288cc60334865885af816c80800848a43f8b2e740fe4be3e47ff819c41ffc067a033e01a541a8e06a8035881ff80afa07fd03f821ff01fee0ff603fd01fe40ff04c80199a02758138c89c747efb2a981fde07ee47f703f990fec07f503fa03f9c1fbc8428045ba245c129e095602550cb0da35c1d010b3404b48e394f6c025a47eea33102cbc0b30059902cd01d110e848740425a13d712074871946db8371c119e855208d14f590733214827a0c17418cc405030292811a11b8e86e44372a40711b6e06dd06df01c440e320e1f06f7013a59e880bbf42b5017d02ca41741158c0bd60b154662073333ca50aa0055102a681490148c04694737a1ce11b8e86e44372a36dc0dba0dbe038c837980df80e171bb101cd966101cd28cc405b28c474f2443af01f525a4c2e7d0c90cf0845d702ebc0c440c46031203278193e074a03b401da81fae3e920230012d035a20fce66fe03f190b324f0b651a86ca43ef41e450a4042bd0f234f0044ff815209bfac7fd03b283f589be03ede9c608b2f02cc016640b340b36277893bd89c6804b49de5072d03a301d0d9bf41d060c753bbe1d3c077e9c050401448b33a6511ae08df0238824dc0eb4075d076b03afd0ec28ec6677025b22529c1d450a404ec74217056750cda86704337019c41a5c0d4e034a81b540b64466224aa215400aa20524052301d591d5eb7810753324a4930c16c816be4662199a1022425523e3e44e32271d0ce2068806a381aa00daa4aa902b493a749d4e87164717236dc0dba0e47038d01ca050a6103a088481d59191ccaa5031c8eaf82d622d590c7205c10757afd5550dc05bc05bb8f940d7341490148c075665528eafa72433a349d20ce9266fd23e980fd93a3a1f9e07d09d1d0fc707cf128d674543e380f8acdfa0f8746622722a6f4908720db6436e21b790dc28db7036e836f80dc40e1e0723838b80e520e37081d13978982a1109273921d819bf81d8a9cd6078d4290016c88cc440890954cab5a6fe01e390a4005b22469919886ece4cf04f9e110cc0a040f5f5c0b07b9848b2192516dc0b6f02dc016e40ec80f1f43f2a1f850a4005b2233110224255248a5079ba11540ad2058942d5231bde3941f700fb4cdfa1f6d4a352544a3c7d0fca87e14290016c88cc44954543b015440a4824bf5f1c81ec51e9cb3081e6f0b6603b281f919bf41f82096847fd2708138890e8a0ec703b281f481fac0fb7482d328d40d7ac62d1e3d048a670fa249e708d38109c368eb703df47eea708a1d601f2c07c1651a81e255c708520033703538d4b42d7e3ee41001173ec6620206812e0097204ba072f01d341d3c0ee703bec6e7846b81cb6449c16600b320b36077bb37f03bd41522530416300b380aff26c7a1470151e4def43f503f588ffa0fb74290128d478f537a10f940f9623fe81f050a404a350f130b9f6331137790bb0073c075b83eb81f5e460b02900f16a6eba1d281d2c47fd073fa1480946a1cca8cc44dd026cd21e0c913cc42902900ed78311119880a40051e051f81e450f788f664281928d454e41ae51369acbad085c1f85421c021d85c9a8db6436e21b791b7e8db7036e836f80dc00dce037901bd41bee07000383038bc1c8e0e56037481bc40e0a0e2e038f01cb01bae06fa039481c54261c11092331016809a1ccab41ebaa4a3dc47418e80a4047fd25a6b19889a4e4a1a630706f49445285b2505304b4031d130410ae04c4026c0a2a9c0aa2130e660aa1ba91b6e0e4702d94ce185cfa19218cc44d6545d781888188c0625251a81e45983c85500292029186e3c4d18668a83d990f78842e03cea25fc38a2869e466f81a4809c089a70f510b9f6331134ed0bb00eb703df01f481f5e460b078b33560943485509a314662021706f491b6c86de4370a36dc1b7c06e2072381be81c6e103a26a4016c88cc45c5e0aa005240523134540f5887b64797225fc0f448a6f04d386bad7ec8138208008b9f6331134b1097004b9025d01d341dce077d03c19227988520ed745afc41fa6809349c946a0789078f4d2483c921818087aaa3e946a4c1f42a8014906e3c0f0f668c210b89a2a078645af8f59c7875198885bc85ae89314662043b86f4908720db646db8371dbaec17410c92c6620322231b80c70065845dfa14d00c2005544663a49b941bc26f899b48aa602a80140898ea4cdc02002122999ea846c0236c02282d9133c09434879e646a87a9a331010b837a48db64370a36dc0dc40e47071b82d7c99be4ce11414840e8886731f20ba0a8940c93466205f788fd10114122999ac1922091486485b8f1334d16ce05b40763bf5682e82192598e04c75260fa1898189c0c4f031401da48fdc85b22661a2fbc3f0845ac0c8d040142452245916be333415008f8f90ce2067c034401a340d2a0d3606a381aa00daa4c8103cf227580ad24c991501894b5512030ff2646020b91b6e07bd438b016b10b5488f6047f81704093c85cc449f02ddc7ca004965feebfe5a331010b810ee1bd2421c836d91b6e0dc70379037dc0e002a2145331f828200aa80c8b58252d587f819151b6e082e42a601c0c0902146a68401ea68112333404e3b2aa44e34f8f90ce20688263baccd1a4641e516fa63c9e8cc40f9621ef328690b5ca8920a480a46262ea1d601f2c1a9643da23d5987bc8d4e4354216b80cdc067125a6235fc1a4c042e0954a86ea62da1da65e052f018cc40eae43aaa16c8969888770de9210e4710a8db64341a1a110d0a8db703370337c0ce20dc70379037dc0d280da7069781aa0544237810ea5040042453198808140816043f81104124e049403a503a58946a0732660a9305c6e3c4c1f42a681490148c4c2921f5216ba5a65198810ee1bd2421c836d91b6e0dc70379037dc5443305a8cc44a1a4de921b850dc40e37081d1198957f414088350399e0aa2096e025b1286910eedbbe979c855102a904c390dd48dd746db836f80dea0df7036f038d89802874a23fe8e7f85cfa19218cc44be642cd11ff550028bae03110311c0c4a076805f78cbcd3f0a2942130c8a81409d287bc43cea3d990f5089a605378144923866bae1f6e07de03e081de01d7c07cd07df11835941a842e023312f448cc4408905af8ccd0138e89c644bf12aa47c8c1e6217de202142d74b9da5ce11ff41f6e0e7f03e081de01d7c47ee42cd01f341f7c460d44df12efd91a6dd9e941a842e25da0b93416be3e3e433881a201aec06d525d6048a8245216b8973a3e3e433881a201aec06d520448ccd0138e89c665d0a3d1d9562866d4cac019b89556fd560914849642de08141faac7f54954c1229173e8648633102eb8175e062206230311c0c480625064f0327c0e94076802ea019340fbcb2eb42cd016c065e68bef02928140c54e42718421707e150870087606db21b710dbc8dbf46db81b741b7c06e006e381bc80dea0df7038301c241c3c0e470382838b80e5806fa039481c5422121feb134b816800b9c8b9e42e0816e8969c894e04ab89d415124928f0337011a55cfe9c3e02c901ef1703a063903222f5810a7c335a3b28122a1f7d18028cc442bb42a842de8200a17410aaa055902ad02ad80e7a075c077703df81f4e07d8025a129808beec9a64597816600b3207d147cfb2cc50a404b301e2f4b2d421e818180a06c2ea1e2ec8d302d902d7c8112333415008f8f90ce20688068b8351c0d5006ca036a92c2d0dd48dd646db81b740e140e1e0389074a5956c842e02e082719138e85cc6554816e81e5e84550b130916657192be0093c894e045f8ec8d0b78047402e621704164e871146db838780b12888e022a8c474797d198808a80589470f2387d0e208db7036e81b880df20e1606ff074a51e8c842e246a8271d1e5e897e0281014d4bc6412290c9085ba02e6217049594893e024b2171012ae04a90328215250a600a5e0797a14084a6a842e04e32271d0910caad4341a70a6558c24590c9285c9024f222fc164e871146db81c281c3c0e2f0e94a1701085c0cc604e32271d0b14caa9022a8f2f830a0b269bb3971785c7022fc0900a0e208008b9f426a01355f26c2e7d84b0f93a0d0604a909110b9f4260817c82eccff90200410016c40286e4348a1a491a4c8d2743370337c0ce20672033681a501a7e0da7069781aa00d0c37811b732ffa408f805494243211d40a0c040e426b0511a3314a288200a174112de0977025e0397c0e62074e074f81dd41dde0eff253c81db193f0d1fa94c4857002928245934960503027321bd51bdc8db706df01ba80dca130e23f722cbc0b300599023521df11dec88bf188d849e83bca166a2ff413f813fe0a8e076f81005122cca50420b012681dac07516528a10f40a4a05b291234a491d7f4a48473b03df81f2c0789651a81f050b351c728cc44a40439803bb80efc0783076bb10a63eed1988946e8555039e01cf81f4c0faf078b318223f2c1cd80e6b28d28cc51dc68d9c4662031d1289d0a4a24dd03a801e481e2e47ee42cd01e3116bf12620f520f462331128710ec80f1f6411b11748ff885ae02cd4520a50d03a9e50bd19880ae0445d86654a1203c621668794c85ae8fe9482347a3a16b80b34f29a79501f0a13fe49ab42d71281d0f84859a89ef49af4597816600b32059a059b03ed90fb4874007df01f701cfe0ebe03e7127d925528520811349e6451f0a7ac54023e3e4477019c453e6067a068b81a540d4c06a8036a9256181c8ffa28cc407ae64de126f909dc0502022a8f8e514cc0dc7437221b990a4033341f1f236dc0dba06e0033881be41c9e06fc038401a201a8e06a80365044240aa8978c5c0fa25f8127c381d12d5a41291ede89ae212c0269c30d41e6191aa3d1e0aa4130e550181ba90a400db706e3837dc936449560f3104016331011564bdd1c200e800e7f075f454fa4d4b255473fd26989348c9551d7d07ce42cd45fd8200b198865da052003a003ef80fb807c223f721180165e059802cc83ed90fb4c95703cc211540a042a03130a1234c16be3e3e4338819e80d100d1706a381aa00daa495803d72299892f0896e09872d04c0dd48db706e3811a1117c28507c8d040142e8219258cc4106e46e3a1b910dcc8db7036e81b800df20e27038b0393c0df8070802d0044240aa8978c45370e07d099c04cd02a4a24f8177e882e429922b7c0cb2e2267ffe3d1e91a634201e8f059a8c030401448b319880ae048a11fb192289165e059802cc82cd891d488d7046f0237c08e00937039683a780eb4081e020881d451d8c876144ff923b4922e492805af83a993c04408809548f8f90ce2067a03440345c0d5006d503aa2fffe48c415a544e523548cc4052005af8a7ac5402408809548f8f90ce20688034a81a980d5006d51ff4105483ab5198817de103a438ca1c691b6e06dd06e381bc80e0006f403820148016be333414f58a8047c7c8671033e01a200d2a0d36035301aa00daa48f442771039081f2104702a4affa00a580a170ead09d607532f8e5152e3e3d03aa2ff74757c14081d4cc8d50ea909164324b198886648b6e05b7816e40e8c076403bf03e38194c0f1f43f2a1f8513fe28762468a14081e6e8f4e42901039116be4088255304016331122e10c000603081d21c650e348e3746db81b740dc40e1e038901b849178845504530f979105c8575620f4662023421625117cf1ca0802c66222a821c291c2c8db7036e836d81c3e0b5f029010220255248a5079ba115408d08589445f12f09a100f4e8200a7539294d227a44e519880eba0fa686650e5e0773c446a44c2235c0e5a075a8fdd4662219921d180ec80f8e8fdd075a03b2c7ee8200a2459137c4823446b8237808e00936049b81cb41d3c075a03b282078082247ee42e831988165e059802cc816681d8c8761475fa95b40a06484d243421c290e18870d46db81b800dc40719072781c980df01109138da81382e8219258cc40af6481a815a8177e8719438d238d91b6e06dd06df01bc80dea0e47037a01ca409d284ea488481349191e8c8e43180196118dc137a0ba086496331011547c704833057b240d40ad419c105dfaf8e50e328e36455382a781b6e0dbe06fb81c881c8e06fa0647a13b418cc866013df05d0633101c290e18870d46db81b800dc40719072781c980df011090274b161034d6323a90028526039d01d640ee80f8f23f731988165e059802cc816680f8c87c443e1218180a063e494386a8b9876e63c4c0371080ac0f2cbf4b03d0a3d5d0df045574296813a91a9c897e79bf4662031d111748ff8859a8e3b466203ee110a81cfe0fb703e081f3432fef6f61ccc0f1f05af1198886501e3209fc1e868fd247e523f0a1dd816bf1f7a8e3a85b0238903dfe3ef415541dde0f7f05afc78985af91f718a4115368a4115ee1cbd111a0800848a633111e71102c087e043f811040e5a073d03a303a580806080e073fb1f2913fe47710e65466223e281cc9087a3e0d88bb09be0290119880c7444984217054800b9c8b9e6331010e410ee1bd246db21b790dc28db706df01b881b8e06f206fb8375c0df40e370987040e88f3a85500292039b987240e676331115d016ee074150f8aa8840b841d0e8cc512060914c78344ff917f48f123e47448f81480715886834342a19b80ce206b906bf8369c0d7a06cc0954b301a33101cf81d6e075d07d303ebe27ad19888ef48555039f03adc0eba0fa607d79122878b519888edec520446b81cb80eb8076903a823af9087a063a88bb45fd238fb1da10e5c0e664292810f62ced19888e40c761446b81d900ed20525786330e4431d014940c0c3e5b0200a24598cc4043d0281917b911be0470076b11d410a3c0a3f560f473b5e0e0ee000ec2859e157e91d1c0eacc7440ea9466220a90f40c763419210a5a08ee1619215250c1c0a6f053b0f21c32843a998e5e4722455381d510b64061907633198845ce870a4866c62c82e8319881b8e86e54ce0a36dc1b7c0e4f06f701c94221204e942fa91c489308f0703b0c1d4227e41d001d7d14560ae046e505af11c3c8e2446e6078b03b5c0ea0073203c4c4ab84b781dd41ddf122213fe470844b78397c0e9c07750777be47820022e7d8cc446f442aa81558155c0aaf02ac017600e78073e075b81d740f7c0fa607d78101808120ba6895b040045cfb198889ee84b8025c812e81cbc073003a683a781dce0eee03bf443884df46e283be81f483f2918ba16bc46db439c81d681efc0f8e08493b5a820031b5d08140816891146622223112210aaa073e075b81d741f4c0faf8c17466342b8016688d8446bb44b78397c0e9c0775077783bf80f091a7a0a4c073a03ac81dd01efe0f8f07cbc69ea338a10e010ec46a5235a21f601faf1a768d588555039e81d701ddc0f7e07d3816c228551a7516cc074603b201df81f1c0fa68d29087e039701cc01cec073e074703a5c0b6114828cfc4693446b81cb41d3c075a03ae81d940ed405b08a1104014417236d90dc28db703710391c1c6e467642d7119d40f5007a0039a810018cc4444622452103071589ffb8a030622074b01da40f060f9607d783f580b61141e8cc4bb720efa07d203f507e52280d19881e2e0f16076b81e480ea00732078f039980f220751078f81e2416bd12b2888e3c3a0ba0864942ef02ef8181c0c0f0304018240cac0cae03a401d241d9c0ecf03c001f200faa07e803f691909165e059802cc8166828a687e643f121f7509fa09ff0986a10f43c844ac8096845fe03eea18e861e88bef1968b18dd087a41ee0f2146354292c63485afc58384df116e90a063e5a02d7116983f3416c2280c19c5722c17410e18870d437001b880e4c06f8064731610cf5419250ad21f70459b81c291c2c870c46db81b740dc00e27038b0393c1c3e072602d00e2200cb0a81343300198458b4f2880f1885258c010b5f2304012d227ac2cbc0b30059902cd01f411f3cc4220f9b0b5e89ef07dd1ede878c85af448882aa839f80eb8075e03e0012d016be063a22f9af91e2855160d137c052522440c3d1080285d045f7916e90ab2055a03ea01f580fb20410020902edc0bba07ce4281816c8122c857a4385238591c2e870c4386a36dc0dba0dbe037001b880dd40de70727837980dca0726037c04c38221212964274a323d78381f2947cfa16784a6a046a4269212b412be0a1603180795426f514550ba086495e0e0b50c7ea486260627019541f8e9912028181678561e8e474392a36dc1b7c0db603753c3882ce88b9d0e148e17528d236dc1b7c096e187d310a8200a245908280443022201d240e98074058678c3d10a063c1c03a12167808d08dc74372a36dc1b7c071906f70385c09d285b20f9685d0828099809f23912201ccc0792078b81e400ea20f1f89370e77075b01f000f9207cc22b90f91c3c542dd8854a2e7a0a4a448803e121818087a30f442d90f0700f889d7f1dc00140c0b3c455722a802bd90f8c95a9435e26bb919be0b77036c0b8ec0f2c856c056bbbbb91730edcc789807a143daa1e5962523d5e166f05e21d7e07ce8a07040142e8225dc09780731074f81dd81dfe078103c29148c8a44c48803bca140c61e88bef04e7a1bd51bdc8db706df01ba81c9e06e5070784c380c74052508848245978380ef642cf0c46c08d4849e44af822fc0aa8877c42963148a2908f91c3b651220d25c13f813fe0edf228883d180e6c07a1031d113f189564514075fc50383d481d501e9efd4a8a00450a228423999087a0740461fc501878bb12acb86d13f1187e45010b64010f40fba0fbe89f105707641078a421e81f09187eec820f24079003a883c7e25641f7227ac15c017fcec8208008b9f6245112b10aac0aae055781560080c040905d303c5913fe44ad03e6a18e80c90c498421701480542c2a9d22600271d0c42c4d002e722e790ccc1da9158b219410cdc0dae43418339c0d12a29e0d7886bd466f819c41a3c06850244a6f490dc286e2071b840e855a207d058a0823b84c7c2fbc89608d77435ea19b80ce2068502442122555fc8524052301eb10f6c88e7023e10058eec87609297102a288e819228952857014e73b20a24e227fc151c078c431d11261085c1dd90aba076994d2e06894acf1d82831d1124489303e470f194332428e015400aa2054d02920291a1f5410b87c8e078c587a22fbc55fc851c552309be2233448782b83ca6831d0149489008606222ea6c0d0b645c0e08008b9f43242f6f50aac0aae055781560080c040905d301f3588ce2b1a4356a35790cdc067106d381af40d9805ce45cf218850ccc5af217dec77609fc05450547018e888b8445d03d103d1d539ce8460ae0fd4a085c4457421e830fc66001f36091486486223ae8450bf21c0a46bfa1b053e32866e0338835dc0d1006d505cf2e289897c10f47a3c1001173e840d04b7812e0097204ba039801d341d3c0774077701df80f00078302eb02d7c883e44321daf1a8a233f2ad20ebf819217bf01d824b0d817390cccf7867ea41de2165e059802cc816681dee877a43bc210f44c1205257ba9048a44df027fc87f68b2f02cc016640b340ef743bd21de187fc842e02900aa8d0d228d264693a19b80ce20672068701a640d7206a8035e81a180910be40024b212a0129e04fc1dbd063a216ca15420a7ccbb40a4007786119a2fbc0bfc43f242170aa75551d0b650aa00a4603b92abf455a63e0f5ce28ef782452192187bc43d745b3816d00e8a0ec703e901fa81e3c89ff7eab073903ac01ef80f94078944ff90600d4b41229173e864861d322eb8188e062503a501da00f2287bc47b3227fc0b6443ab1400a2fbc55fa43b4024b211f00a701b04469fa1a810d42aad303370337c0ce20fce434189d4119bc068d7c6904004687a1a2153e68cdf0338811d40d40067036370b2f02cc016641f9cc2de1f8d0400424530e3d102c087f022081cc91cdc89ff02d910e59165e059802cc81d0d85bc1d0687240e67579b90a983a0c14b412fe41c109e3438c427f027fc7874100186ec8b3621c0a3adc080c0409078b2c9a8086a2aed3b47040042452af4d0808048c03a82e2b183fa42ae4341b03b9c414100186ba840c03a821d5571588eae42d901a0d0d08868543370337c0ce2069406bf8369c1a5e06a81bc084aa40ea4af3703b021665c4150d301e2c0f0f42d910d4461c8c2e705f781e1955a6052d18a4078e8597816600b32078e616f078da1a4902202552dd6e08008b9f42ab01560080c040903d621ed90b6443370477077647e12be4142cf0a1d808f8325863670b2f02cc016640fa0c2de1f3d3f63216c83c581dae073203a801e240f2205b2025a10b8c85f2430644ff014000a843850579b81e3508008b5f0eec855d016ec1b055f2b89a5d1aee86bc43370337c1a1c068c0358019e41acc057e2183810397c2aa4720ac62f945cb9cf99820050bf561e88b5f02cf0a1d85e6e078661640f40c3c741e3561e88bef05afbc1c8547088a50a3c30f454148a1700f108bef031c82d7c85d0859e143b04c386258c2db05530c8e9e0e078d987222fbc78382f370f1b0b2f02cc016640f1cc2c90f1b3c51150189851437c391d621e1c9a173e864844ff90aed175c0baf064f81d280ed042c64597816600b320fce47e3216c850ec427c5fb3103a82d910afc1f8c84b41400a2fbc84f8986a0968052005af8a804d82d06e884a8426a025a010010a4042072151a10300ea485b221530bcdc3b0410d4405c86844342a337c0ce20679067f30e68d82a35dd81dcb9ee0800848a614aa205810fe04420733a16c85e6e074145bb06c155cf685fa2e67040045cfb07bd0aac0aaf02ac0101808120f2e42d910a245e6e3e7a850a9b0545af8c9a992c4122916be1b05435e2c96119be0917033c8359956bc17410c928b3702b4905e10e14870c46db81b801c4e0716038c8393c0e4c05a008848a04d7110a1aa08008b9f425c012e41cbc074d077381db509680520212aa2fbc0a040b5f02d90ab4c51023dc70ef506484325029dcd7342d7e119c1001173ec20a4206812e0097204ba04bb039780e9a0ee7020282e9c847c8967025a8151825aa8d0e4337019e01a5c7bb20a400b5f1eec908cd17de0460210c01de98452859e03374232941c84e1833c034b81aee149e0b0d87bb11dee852d20a90770835a8584d0d7886bd466f819c40cf20d2f06ab035bc1b3c0d2615900158809c0c20f030eaa0b832426c151aee86bc43370337c1b4e0d2f15902b4f852f816f008e8198d58998c5e8290012d08404873903ac01ef8352c92b15c71040060fb2103083fa0b5f715906834342a19b80ce20d7f06d381b30a2f410010914c1f0440b021fc088306a283da30f445afb306820022e7d0aac0aae055781560080c040905d30175483ac8bef081d21c651b6e0dc705af87ab06282103703e823e79166efda683988b5f0f560f788206e314107cf21f41166e409d0f45064845af8f78877001eac02a4a1885657c0cce0307102a0328434b91a5e866e066f835fc1b4e0d9728bd0400424522cbc0b300599059b1063508140816043f81104124e074143a1b05401cce84b4029001cd50c90c19f46bfa1b050cdc0671069701b55fa6c4aa4832e8540053b0e0b10c1c060c06171c7e85cfa30b80bb2be434697234bd0cdc0cdf06d38353e008c12290c90c06720bd22938149e0758077381ef80968052005af815251a9c86a84337019c41afe12a97c7d414e20b6c175857ba2bd9158cf1fa82e6076282df417103b0416fa0a801d480968052082d5077a477bb05403b6d059882cac16260a80f26a0b18fa655f2e1e6a82c0079942812ad3a0a803cb816be408809548f8f90ce2067a03440345c0d5006d51fff83c9d0b642b1345cf0502130a3127a073012d00a400ea7076f01e910914c13303e802d7c53d62a01204404aa47c7c8671034401a540d4c06a8036a8ffa01ebec0f902a4a297c80e4125a0f444112208f04aa4825405494354219c416bef8fa0914852d052f82d7c7c7c8671034401259129c0f3e42d9103b5939c12291afe86c14361219b80ce20ce70341835380d100ce62043054982452150081f286200954a35fd0d8286c24337019c419ce06780341834b80d2a0ce604eb8567409e489e7426002279127c093f2048048985af8a8047c7c8671034401a981aec06d51f280ff8d7caaf95221744aa60dcaa89c46df015a815ac0e171e390af7a037030fa071c1481a1041001173e8648425a01480812a855602ac03adc080c040907cf21f4116be40a045370150014de053a053b01ed964b040a80328219640c1c0b7702e621704817c8d0e4337019e01a5c0d6e1567022789b941229122c8496449f011d0559c8d6f435c2337c0ce20684068b81b647c82ae43447b018a4811e130e2041a12794f1a371e09148da746d7219b819ce0d6e03448ab3824b502740a92861e8105048a4324214b40a600a5f03d6301c8585a125a0800848a5a10211b008db00820b5c91ce0c9286ea4376a36dc0dc40e47810b0b5f03612cc08feac5676037c1ca82212f0fe261cfece1a9c8d4f43370337c0cf20d2f06b78ab38200a889e04a7013d10b64097f143b0c9cc3d6425386e4c05b264e70a5f2bfb040045cfa12e0097204ba2025830f92d5c1001173e8bef081d21c650e348e36471ba36dc0dba0dbe03710371c0ddc072c06eb81ca40dc211092021a12e0097204ba07738f97c0eda8ede52d5a19210d22869243370337c1b4e0d2f0f6a139c8245219217ed2402a45270293c0a52075802470f97c0968052003caa6a5924be87a046a721aa109aa066e0338844510cda0d2602601a718200212298020846c02368f97c0968052003a923a9d16be3e414341a1a110d0a866e066f819c41afe0da7036c01aa0802285401c16bc6d89cf0648825a014807fac8b5f1f1f219c40cf40688068b81a540d3006a6035401af40daa3feb5a1001001091486485ff6815250a740a76024b2194111ce0b7e1f26212910d0c889f4339021980838d8860c908a5e27393fe81f2f8f26829c36e682968de047fc615267ed412b20838227e091486485f2801731199e09570a79048a45378269c7f46b2c3427e2255999644c387cbe0b5f1f1f219c40cf80688068b81a340d2a0d3606a381aa00d7a06d51fe203c9d68403cfa7f44079a43cca27584c288f26454b0fecc091485495fd48fe8d0f28b2c342988269c2fd440220914891642a00f9400a740496449f011d0093cbf65094906495fd1a19646586865842e0b82189ce06488200a1229122c86484324afe05684007a4589622a580a9c07a55fc3815250a600a5f0328212590cc8094e032c2127908a80b7f0467a1299117ca2960c90be5002e621704199e3c3e0ca135855a1001229122c87a5599a0fdcc0a928538024b224f808e8311d5fb2849e8245219210a600a5f0328212590b88047c1a59abd29a35c3e790fa085b202b4b2e5845faa08895f86a882452192116ce05b403a283b1c0efa07d203f503c7913fe0520025a02d7c7ca885cc494e92a984df014940c0c3e5b1de2bf49830c0c4ac328413f813fc3c9a0a06048a43242fb25165e3eeb02d90fbf809683f2145b3816d40e8a0ec703be81f487cd6105a46bba1af10d7a866e066f819c40cda0d6f067701a1416be04004b8187d640f6088ee1f20a169109128425041b055dc437c10010914bf13443f81108124e074145af8e5cc360a8d77433706d400b3a1d0e76b40b5f0b8187d647e123c3143a681de93d583df8360b040045cfa15580ab00f9e43d622dd8360a88ee035e26c702d242e7d0c908bae05d7831180c480c9e064f81d280ed005d202ea032580c9a0fc6425a09bfd17fea95b0d8d04fe04ff014000a9005420547016740f5007a603d001cd40f4a8ede03d2216c80f443ed903a93e5794f00edcc2e063c2d02bd22b5c0ad8190c486d8692109d485a805a7816a40dea8db72ddb048a5f62212540e7210927b913e671f45812d07d2e3e990230016c87d6e8ef743bd2ab487d5c3e8e7cc505b21f558fa387cc4bead5f5703e780e82076077790c1e381d07d003a1bc31827f027f80a840a8e03d222d7c360a86bd4b818edb80ce20af743428f0b471580f2e07338f95c3cd416600b323efe1f9c8fc642cc0fa480b64fa4609fc1ea2381c8c1e03ceaa8a453c017037cbf048a432422d9c0b6805b603be81fa80fc887e042cc016c8096805cd435e21af919be067206b301b347ce00f365db982bdd0ab80583460b818594e9c27f8183c103750b68f07d4e9c1478147e07ba548707b082d93e64820c015842c2415a476dc2bda1e5c0e6703b6bca28987311c82e82187062262efe33bcb16e37d88c170f789a608b0da2d7df16414e4e84c12d07c7c92980b9919230801048a5c27064882f9061a91f605d98200212916ec6122615ec903578fd330661c90a9e09872425c27b413040c18279a0968243e09148917406b0670539905d0428c214690bea13760a04d15609900a66050ba6a14275410010914890f420c8239c081c84964212388f86bba1af10d7a866e066f819c41a1c068c035a835bc19dc0685024522dd854d28b3f1239012590b863dcc1f0a816910ac2f1e20800848a421281090121e84ac3b490d0e069f9b8d825a016c40a423bc45ee98f7100bf00bf6082eaa76c0d82886f03388140c778286d51899023b830fe874355430e6e86bba1af10d7a866e066f819c419ec0d0e034c834fc1aae06b003640369c0cf20d2f034f035980db00cee0342835795df42fbd959c369d0da8866e066f835dc0d7405ce4e84b894834ea1a790cdc0cdf035e16138281bc8986bba1af50cdc067106bf8369c0da4f2760800847602418c3e4437c3df9dad43bdd185e2a6c381106754677a19b80ce40d7f06d383699e4ecf455085c3ca8048b219251d7c04b41eab216600b320fb643ed2140c79480438043b07e1554e43c6e06db21b710dbc8dbf46db81b741b7c06e006e381bc80dea0df703830391c0dd206f40382838b80e3c072c06eb81be80e520715098704424466285a01ebfa115439e684ed045f812790a6a286442aa274f909c810db4335018d80adc2fba0f308f475eb381eb97aea06444637818e4705e04de139d091642e8231f80c623d6045dfac3e00b8c0c3605f7216b519ac89b702570482851f814b411dc04895e36a183816eef116122c8649432c2317c0cc406301e328c3e00aa8988214ff0b9f42e82c3d117de1fe842d70140c0c28061d05ef869810bc015740b0c0ee0078383b7b03ed221d83f0a8db6436e21b790dc28db7036e836f80dc40df703910391c0e3c072c06eb81be80e520e37088482efd471a0c6f03222f48908aa0f47430c8b6951f6c865917a40319909905e320f308f47430c83ed961f00bee44db83dbd0a3c2697161922e790a60b8d609683cdb42d70f3dc794e0ebe02818c3d117de3d0803cc2f07079521f6a77003c1c03ed2f4041f6c95a95e559aee950189b184c280f47512d0a8141edea02b03d7229bcd75416600b32059a07db21f690a062a031363098505efa3ca407a3a13a944b42a0503cc225f81edea02b03d7229bc0a5a1aeb46a7219b81b4e06485e1b939c83242f3010b30059902cd03ed90fb48503150189b184c282f7d1e5203d1d09d4a25a150281e6112fc0f6f501581eb914de052d0d75af0dc5850353a794e0ebe02818c3d117de0b5f1dc00f0700fb4bcaa51f12abf42e061f5903d7214b469a01aeb58a4041290a7271160a60c50a0f3099715efb059a05af0ec817648702a0fb4ad001f6d05701e18a2cbc0b30059979290648552f241740c7cbc970332865085cfa18a80be017667918908954e5838d91b7c0dd7028184c39c20c140c087a05b2772d04015e3105d082002369d0daaa2054337019c4098a06830338178b82e8215a815ac0bbf5e3904a5438cc1001081c866d4337019d40d066f96080285d0456382b1886bc16b8b86419210d0686854337019c41b4e06a81557865082e822efd09a47fa654e42a0313630f16d09d28ac7056311ab8200a174154e42a031363013a978a2057942b502b58b664385d4a348dbe04b701b9588dc1c290e1a8db70371036d80e3206f8540b0a5e0477028fc0c5c04895e190cbe89460644838d238d90dba0dbe039601ca5c1241b95896423b80c5c3bb642852a78836cc704036c4181809683bc845afbc219e13013a961d684c9026501c65623415960ba086f546f7a69c117aeb92e5da6bbec78390b9f42f082f182c1c75fc16ec1b054af2035dd0d78af9903370337c1a1c068c035801ad41afe0da7033c835981ade06d81e03211d80ac2498a0800848a45cfa1921081cbbf403282af5455fa0496453b823dc3de204ac42eca22d80bc20bc673a90b9f4306885b40bb2b92745e3014c40a606e2a0800848a4236011b408dc04040407816c8173e8b760d82a6fbd0d7886bd42a201478147e0cdf033883ab90eaa8d1e0697835bc19dc0685148721695121c850102f1021bd0ea4898e060f0225c27a4eef10ec0bbc202d93bc38290b8768b81bbb582d9202d8290816c40912b8764d4e06839dd0b0f48baea436c158c04ea4d6a0af785bbbbb49dd6bbb383172e4382818167850ec10350d3504c39896417410c92870a43862edb91b6e06e0055301c641c9e07260f9f8c8f85af858602bc83b7b1dcc8abf40b64233177311ec620bb05031dc901005610c859e0b81b0f38245224592b528d774337034381afe049644a70170c0c321f131c5404c38093c87a442cf0a1d988dc35390d54866e0673835f8b09c12290c90b0e717cc855dc2c3605ce4ecc2012838521c351b6e06e206db30ed82e821c290e18870d46db81b800dc406e8071381c580e320e4f039301be00b4011090647a13a909d29f623e97048a432421498149c0a4f0294039d80eb00ee703ba81ef80f9007ca07cb012440c9c3b2c02928ed0d17de060603e0a2d79d904ece00f828b5e1d90270291afe86c043370337c1aee06ba764f05700281816c82e061b03137c0e1641eac87b4428f012d052aa15260b30059a14e481f15552c1f06096805ce484585c5825a1ec6824521cf40eb8125a0800848a5d08a1470151c0a8f02a08151075dc8927024a0203809200b9f5d7d217440c908abe1d808173972241d825c3da19980da8866e066f81ab40d740572458f05c586bba1af55cac28084337019c41aaee2c675e08d77435f219b80ce40d7f06d381b340c42a8a40e6b0b9e45bbb8f9820021229756888d70236011b408dc0492049301cb80e9c075903ae01d901d9c0769029001478147e0750475721d55710c38d303b02eb34757e842e02818e3e00ec4ae56188caf9586cb21b310d9a866e0338819c81b4e0685035f02439085c05031c7c0c4c83b142e7d0c9086215ca78eadd0ba228080c97395885cfa755571b27786173e86485d340ea75192e105a54e9a35dd0d7886bd435f219b819be06710339035fc1b1e0d5e0366818850be22b1c1cfe0c1f824521921750c842e187a214980a520e7603ad01dd41efc0f8e03e403e580922064c0327014800a3c32fd43da2140c5388e16675042e8242452e9fc324412290c90ba6f424881938173eba7302e7235dd0d7a866e0338835fc1abc1de10bb3298005cfa1ae41afe4b060c9094df05cf275fc0c42865c140828b0824522e7d0c9085d11d108a020514c105a05cf21739749a860c1cf8a18850a520d9646cba1b313ace066e066f819c4562a0679069783578744a15d209148b9f43242ba090eea0f7e03e403e580922064c032701e550f1285011d1901885325a060a02f281f0d0ae886ad4357219b819be0d8f149aa9298200236590d98866e0338819b40d720d5e0573a15d10b8a8ace02b0040e85e78158009e88946113d3a1f57458d9685cfa18850bca261c4336a33790cdc0cdf0356835dc0d58057242e722c79380c12290c90b9f845b3816d00e8a0ec705cba35dd0d7a866e0338819b41afe0d5e1d00213f83d342e7d4c380ae75404106485cfa18300bb28c2e0f4d048a43242e775149c0a4f039c81d61cf542e7d0c180621485021b31179e067143011092025a015251a9c86a84337019c40cda068506af098700912b8b009110b9f5ca6213f409fc09fe04ff81520738685d173a7057e0b07073507538e641738c066e06bb864b10c90864a1c572e6cd0d929c244c3939904337035dcb0dc192172e0864a1cc581cd4736ab9ba5cdc8579130e4e6e10c2c7b8e173eb8af430b1d3f9cd3210b80800848a5cd4a11b4123e38ac4e3c217150d06866e0d7338af5cc82a894e22c3c397300075403d083d181dbe05251ccd23d380f520f2647a7ab2f87a70e65c0ec4e64e0f48906e5cc6a1da47320866e06bb99738336834384c38e2be1e4c8f4f53c10b9f42de82e791aee86bd4337019c41afe0d5e02eca17c558e41005122c8827020a0110c0888044603a481d300e84873443a221495cb0416f40c1a170f173d06485caf819411b4e86d546d7219b80ce20ce70341835dc0ce00689039a817397158a8320b38c04e72b6866e06bb873d42e742e7d1afe06150bb30b9f43242e53c0ca09c7e46d3a17940cdc06ad0ae90648432e0764c5cf42e7d71c6390342e882af8725638f61c99ae4f00c428c161c9f8e4e987a4b958350612d562870d965c779d7f896aa34391a1e866e066f81ab40d58ac6e3b2605744356a19b81a1c0d7f06d384b55c46410010914880e0248392685bb96549c8f235dd0d7aae560337019c41aae0d5e714739120310a3058723004b41c5385ce8da8219b80d5a0572458f012d02e7419211b2c86cc4337019c41aae0d5e02b9215a136a0864a05bb8e2d00c5a0c1635990b9f5c770e36471f48b76173d8ac71172e85f161f738f5496f0735930a06b95369ce145c434e3cd25a4e3b670f01d1c0310a7035737c703096ac2dddc7644b5587a412d0173e8b9e46bba19b81afe05d9461701cd587a410010914846c0236811b871a638da45bb812d0df7c4b78753c2e7d0c9086ad4337035fc1b4e4b0e173e8abe1c5d0e3210d5c8d5e466f819c41ade06cc14a185a68324215d1718206214c9681830717ebbaa0c908d9643370355c1afe0da71771865085bb818b4182c05a54310a42746b7c19210a8c065e173d0d5e56372a5a08012a32549f06484325061a82002122908d8046d121f2a291e4d1d82436a2337c0d7481420ad015ca173e8b7705cf235dd0d78866e066f81ad41afe0d6f036c02cfc0bb29e582ca7069a035d01b243cf004fc0c3505c3095904c80533178c85af0b9bd3afe4b220cb085c6031b05aa85af2ed38217010f4405c1d420d0686854337019c41afe0da7036630e5835c835fc1b4ebb76508a86153a650b9f43242e188173c85ce4e7a8e1a10cdc0d960368818850c7a863e432d1df38324235fc1b4e0650465b04ad0f60419211aee86be5178019b80ce40d7f06d381b3515d412290c908528029481d600922064e14b787899c2512d584ff027fc3c342ddc0b780650453b8496868721a210d12866e03388339c1b2c06c106d734548200a24594b3c108947dfa1c651c6c8e3746db836f80dc40dc706eb81b8408d488d6445f022fc8c14100521fe174266782e7e173e8c2e04fb013e80bb284c10279249bc270c19250cb2065846370185066b4cca50c24703e0c92853502aa214f809da06584309129799950dff87004b804587a22cbc0b300fbf47e7816c851029bd25b30236d96c40053506db8371dba043ed90b30c3d261e8859803cd2cc203d2cdfc81f8e07da42ce8dc2d091484ee187a2d8806dcc894e048bb6fa82ce0df651f7cb7db42770122961e8b6201b7322538122e37b8048b241b9512006e4424f21b740a6a06fc1b7e0a19112fcd29a0f3cb3080f5330f45b100df046d04b7d31b93106e82170a1b90d22869246932349d0cdc0cdf0338819c80cda069406d3834bc0d5006861bc0854d5b734122909dc04551b7322538122e05381bd1adec1085c1bd254372d4a11b6c845606db8371ce79c24594c28106e58830a240207406e4424f21b740a6a0de6037e0dbf1bb1424596f26842e08372a2401b8e86e44373212791b6e06dd0370014d40df20e4f037e378394372d4a11a4c84560338873cd509e06a806e3a1b990a928db70370014b00df20e4f038404425bbd4192112fe33080d75a275c0a722b200ca106484324a15512f188a6e04bf013b41e8e89ef44d38184809c292bb032c21a450a928664033702978c98415400a9a05240523375b820c089f8200a174113de84f64308b4968379037dd510cc3d165da0b2f02cc0166465a2368a5b9281f441f7e8fcf07afa1ee51f6cb6201b950dd0009d886f9437d236dc1b7c05b2038501b781c6c1bd250df048a42770115424c2b6e64234a10b837a48917029c011581b6c86de4370ad4a01b6e0dbe03710271d1bee0729071bb6b486e3a36dc1b6c1bd202d928769b63adc841edc36e90f71371703d68dba47af41be50df48db706df0371c0dbc1bd2205136201b85013b10df286fa46db836f81b8e06de1a8e06f48205034ef0f33048a42770db99129c09171b7e23e7d08aa36a40234a235908ac042e1b5a8f469b7483f1c6de636ee46e3a36dc1b6c07190de9312884538655508a4288b421ca8928234a235908ac042e1b5a87a49b52040a152706f4a091484964473814b86da636a342610130c251609c6492fa1a450d24853903370337c2c6c0679068b284983242567510cc066d4338219b80ce206780345035380daa089f6d7d07da43d723dbd0f9c3695422a8daed085c36a4205104a442a4a2df98a4cda95127c36a40234a11581e8eb52868ff05d04324a25f8098404c3027c24a2c0c220612092fa2efd0cb08a5e05ef01990e3f4da6140be371e138e869246932349d19be0671033901a780d50068610d28a0f848b211a5117e426209d88798437ca25fc6610356746db8239c1b8e3681421710289ac20d9a40fb48fb643d723dbd0f9c367c1a46879882002271d662286915af28d278200a174108aa34535a09827bd17ac366e42100a12109a288be06f32a274e79c24595120049e44a70d8607a3cd7d56cb607d107dfa3f3c1ebe87b95b30016c9440410e410ee289244a70d8603d2c17416caab63607b381eb46ca23d7a0ba08f6e03de81ee108aa34535a09827bd17ac3647421c821dc696233095125091642e829468512026141a2aa127920740bbf46e3a22fc0ad40db702bca18500e220b0e0b29040142e82d82c4a34362d42ac815680af086430af30916544801279129c08bf1b0c011a91b8e8db706db01c640b64d62e1a4e271e1a1c86884337019c40d2206700d38a5675436c1229134e32e7429702978092c97354344219b80ce206910338056744e341005085c0439043b8d7f85124882e445f836d91b6e0dc70e798d6c83d2424590ba08bb707cfad14d09a2b4b103792d040e79c10016b5c842e021c821dc6bbc8f2f43d6a3db96918b3081ab3a1a451a4eb3114473819b80ce4044c033681a18081c847d090d040142452a249105c894e06db236dc1b8e35b55a4621a450d248d264693a19b819be06710339034381a2c069e035401a18092ca00d052f815256b780f5f43dca25fc11ce0a0f450f8486845f811a5111c04a4447381ea965ce3cfa0f288f2747932269c65ce89c6452f28698200a17416b0cb5a542ac815680fa2a51a02d905789acf016c86b12b56703cca1e786aee1e6a6b2c079943cf01e694a3426141501816c9437c297c65ce05b203d2a94686b1a8db706e3840a03d2436d80e3207a9143787a487b383d796aee3d7e0f28b4201e7f09164497024f8694a34f91a82ad4646a94357607b701ef40f7287b8543b10289aa6023591b8e86e546db836f81b6c0719070b8d5a16ace0f2f03cca1e79437c1eb5aa7410010a5a097f19840d5606918b3114348a1a496a50866e066f833d80cf210cc08b9159d4433019b50ce0866e0338819e01a5c0695044f12aa87b38a1bc7af4115069e01e66085c35424447011500f3287b847af2cc21988c12296a6607aa43ca214b4691886914693219b80ce20d0e0354012590a92853a1e7f352e46e3a36dc1b6c351c37a50469422b0d4a0691809c644d38f26824521a451a4e866e0339034380d180686024b2d2cd08f805ca09110f2f43d6acc207a3410050ba0a8645a49a37dd0df8843906db81b741b6c06e8038b0385837a4848202ac81568156e0aef432085ac83d723dbd1e8e89a71973acc2014bc07984b9aad24d0cdc042e39e3097e1a678d3d4691e1e6269c834ee188d81e650f708f5e598407a482e821b910dca86dd06df037981c2e099f4301817b457bc10050914842e02100271d133c8691469321bc90cdc067106db834380d500db6024b26f491e5e87ad47b7214e0d75c229c69508b5f1a64a10b86668271e080285d0446b2371d0dc886e546db81b741b7c071906f301bf01c2e129745eb0134508200846057ba40e91eceb49f0f7b0538023e04ac82e82371d0dc88db7036e836d81bcc1bd245db84d183d723dbd16bed27e0b5c349144bf016c80f5c8f6f42452ccd011dc1a7154f9819b5092c866e023e18788268a2efd108ca7b2114e10e511ad348942d901eb91edeb3081e8f09c644e3a25fd433cd21c0b641f6a08a8333402d901e611ede90e5046b2cf787a3c269c4e3410050ba08977025e012f4097c074e03ba83bbc1dfc078103c201e14103e05dc1a2e212d065da05b20ef30400432422719138e84884341a19b80cda068c06d38194114ee0549425626bb4e154cfe068ac84b2054b82a780aa2cf620a40d14a0b3849820b32c3966826cc8e096830f4597682cbc0b30059903bca1df11decb447428134229a0502d7c66683424422a0d0890c92b35a5a07214d4085c054c027b227191bee86fc437ea1bf91dbe89a706db81b741b7c06e007732393c0e480dcf06ef8cba4191e865845bf818c008f2129a68448455683d076e476fa2d7c6668cd6e682604f6454f814d814cc341446db81c881c8e0c66191f337e122d091646fbaa13d1b6e08bf361105351432237dd38e41bf20a9a0524052301dc51dccb31303b72115409ec86fc436e81b901dbe926144d3810b8138c8b5f666933dc428e015400aa2054d0292029180ee28ee6425a0c3d165da0b5f02cc81de566680ef6598981db908aa04f6437e21b740dc80edf4930a269c085c271a678484b2054b82a780aa405200987225b80dd48dd6587a236dc0dba059906e7037dc0e000704077b211e065a40a17077323b7d0ee2b308664909164290012d061e8b2ed05af82cbc0b30059903bca1df11decb33419c7229b80a940a9619d40cd700edc8455027b237dd509e8db704af9b08849f0115053fa054959d081db966703b7e0c92b35a5432210b815dc0df746ff227191b6e06e2076fa393c0e2009a70773214f80cb08b7f03090b1799af210b8138cb369076facd44134e076e47732140808aa3381429ab322848b2cde51b6e06ea03818393c093c88bf663d09164324a371c1bee07220723811a509ec88bf054f814d814cc049e463301bb5661819160a580edf599c0269c0edc8ee6428101154664284f64b5f8e0e99ad01db91dbeb33866a30502022a823591b8e90e546db822fc0e060e4f663d040059a58567434e289c642601c2c85cfa19210cda86704673219b80ce20ce706a7036bc0daa06c202a4a29d80ca08b770307032f9185c69d60c90853019968b2d4d38c1a451a4e866e0339019b41a1c068653c304c125bd09c6589304fc82cd2e5a848b219250dd40e4f0e99849e83b72115427b465f99694155132fc0c7f0a330649542783b7d09ec852c02a5014d865ce06584773231b828cc14b465ce3b7e12fe052d04e3a1a45255c1a4a18dc06e203950658845f9cf385378269c95f44aa50a402a6e436124a10acecbb742e74ac690d5a9c0c54650a8e029003c580f120791076b83c780f18859a187a2166817fc078903c883b5c1e3ca73a0b34086e54ad07de42cd2801866b831b86474269c14de497e122c8719438d238d9624aa61446db81b741b7c08be02a901c280e240dd70467a15e108a80b0f11f7849e831c851982e8219250bbc0bbe06070303c0c10060903a401d241d9e078003e40514d61cc19210d5006bd02a4a19782e64122912ae0a77029d012a80b9c8d77433701ad00d9005900c3504b402d90cab864b032520b9d048a44a70245c187e161819338c99064d2b26a19470584d173c85ce4b0d86c140cdc05ba04ab812a40fa08f9e4341835380a92890f5173a91cd0a580472070b225b808a87b661aee86bc435ea35f90cdc0cdf03388339c1a6e0679034f035980d0a06aa156b83e790b3c2876172603cb964ee07ac429232738477014b4626694af121f0916542e07db5093c930e06db8c46d1c8e0aa63e8f04354d650f1659328bff83622775c3634c989927414800a422ffe148e052203d621ed911dc062c023e01699121e9c101adf0d77435e219b819be100546b7aace8245219212b52149e3b2b048a43242245c64520b9e46bba1af11afc866e066f8339c0d18069406d3834781a5e0d4606b781aa8168e85a4462b018b063d0958c0328226384d648a770241815250958a903430e8186008c209d713cd064842dd02dd816ee0f9e58f42c8751aee866e06d3819410c301e8a091486484ad48584d0b9c866e02e08171012ac09570254819e00d060d4e03688194108c4af3642a4a243d0da88dae4296827780b440cdf067381eb10c78869a036481a240c280c67030d213f1584e850304d302a9c152e04e9437aa1bd91b6e06dd0e9626a410e380ac604cb818400c6417ba63c616134337019d410de9d420d7a8671067706bb810de2aeb0fa1057005ff017f41e2c8525025a02d78636231b418db03cb90a0219ce0ce981180565e31b346bba1af10cdc0cdf035a019e41acc0d6f18e022dd855ae847438130f9e4c9ca670d35dc845605bb816410b4885c3023a100598ac0c6a83e8413f83d146c142b5264e6085c2a534356a19b81a1c315c45472a3298ae0c67c2e060b5e18c68584d0cdc0d4e028188cc03eb2c6420b5c318d086e0584d1f3c866e06a70140c54e426c6150184a5909d2a25a138181e890f6cb1290f590d77435e21af51afc866e066f819c419ce068106d3835981b3c06d8034281aa80a063178530a03e79183c0b760b07316d4307014c016ee1a9a065f23e790c5c26c615018c5903d6419210ca0b16303d62317838500f9e53630a80c53e84a5a0a5a0a3f047701525121e8539053b88fe82170b9350b5c1fa754a704b402d8056a50d788cdf068f01b6035dc860e029802ddc197c8619031702639721414e43284192162841aee02e725640626c122a16ee6ad2091486484ebf81885625c060e0617819411b4e866e06bb82e790b9c85bc255f097f141f0b9e42e722ddcd79416f0ac4418850c1c6a0e4b2010060c1c053013cf0a6f35d7059d081d2aae961984008200a1c651c6e8db7037101c280dc212f00af10a5f2957050261e1045432970db70e1306214306018850c1c0c2f030b1c7e838ca36dc1c3c0e3e5c730db70370036d80e32070c50df040146db01c449e2c22f8593c1c291c2e8db706df036d80dd406e561e1059e0563822985c9e235a3d38192208a2432e084812b2080285d0456f015b886bc2d7d8724921c466024884a330916446b294ecc2dc1c640df0040142e8213a5496413aa5eda122a08a0231e5d08188650722ed3174c8c1e929be12d205cf217390b821626183f0c2045a86307d1841226f86166050318672c33c0c0cc3164ad81d0261968740421eae0d962d8c315087a30c343bb01f0185841f380ef2c2c2080285d0585a0c2c10ab2055a07cfa1f450b380579470ba94691b7c096e022a10cb983f8edf8b6403afd4adab7fe58b630a243e601f190f848525021e8181855f0a2e603daa14783b522caa0f43309107df01f691f6c8525153906b946130842e14822e9e950189b1844b40f6f47a3a14783b52b2ca087a052503030aa3c091496134a4f019b8092c8d4e04abb085954b0fbf82d90abd956246baa5fe6c2022aee75d61e1c8b775965261c3eed048a42e18be7824b4ba185a86306f18388bfcc1ccc078643a881db17fa426f80a06c192080285d042ac81568156c0e7e03af01f000fa80f9f58178f2f983101cd1820c10050ba0b05044bb812f0097a0ef643bca692c0c0c0525022a813a134948dee454f036f80dca498660749d7f0aba0be7c0c42875446170c118173c8b775fa70b9f46bbab0a90cdc0c1624c90f3703cb01e781d4c076e03cc2be7d793410050ba0b02442ac81568156c0e7e077701f000fa80f9f574301f390a04045502cf0c0952e1a060602bca8ae57a04bfcc78bc1005122caff4422181110088c073003a481d300e848502174301d01602a2ff31ccd09be0292b00582e8211a11b8e86e546db836f80e22071906f706b9409d299c142fa017d82ca417414ad8043d02cf011a11b8e86e54ce0a36dc1b7c071106f7013a50be805f602ca0be7c3a2414097f94579165bc2459173e864957bc0be510ba205e0174c875fc2ae80621574281828182c2d4317cf8bec9137c2fd342928bf550a540a5703e6012600f84a6190caa818196a0cbed85f84bf1a0c908b9e42e7276090ccc06d446d72337c19ce06c903448186959f8b5fa5854052503d48bdf43d241fb00fc287e5526e886700fb88b3714f00673808aa0468445f197082170a4105f34043d5deb2f96174c2b2dc0f1c879203c6a3c7c166e2f974de9221dc1b6c86de46db836f80de40df7037d013b4a2c4b958ad4c1229122e093e13042afd821e87dc86bba70315f6c16c97264b2dc3c54be4c5cf4be417a9c19210c42865c5e9f0b9f4324235dd0d7a86be4e8e219b80ce20672033681ad41afe0d5e0366817650c4285f1032e0bde579aca780565e261908371950930e0ae7820022e7d097004b903ba01df80f000ba712d583b5d5ed8bd4e122e868e1aee86bc435ea1af90cdc0cdf0338819c819ec0d0e034c834fc1aae06b003640369c0cf20d2f034f035980db00cee0342835780d9aaefa173c9d7f05bb818853a6486484325019983a38173a0800842408b909164324a15280a6a0536024f219610b90335a11ac86e4436e8387c0b1485894305016e8324218860b3cb9325e501002167e2f0d45cf264841aee86bc4310a19b819be0da706b78bc883cb0746a08c4a9dc118d078643cca1e694c12aa5a0800864845bb82e7932420d77435e21af50c42866e066f819c4182c065a06bf835581ade0d5e0f45a2d1d0832158a0c90aeea43370369c5e028b7705cf264840d788621466f81968e05cbbf50d9a992143391d7985cfa18853b0486bc4e8e2337c0bca05e4504b040042452baad08d8046d076701da41d7c875245af012d1768c19211adc0d96176da188516ee065a0b4b0b9f4617818540bb2a701055f05728b1f20508d729a5a85cfa35b81b1c0d960310a307d0bc805e50b4d0b76173d8b9e975aa10b810dc075042818149453c02b2f175002e7d0c908760483701d895cac0b9e42e722ddc0b84065046d3a19b80d5a0d960310a74c9163c05e50ae5090e4341a1a150d0c866e0338819c81afe06cc06af905697448ba6109680525028182d7c2ae82e8503cc23ef85d3eae7b360b2e954fc2a1b850dc40e370d72970c8290ae48825a0ba1c2bc8b34653c004b4130c8ba3c328e19711f6d0b5e17412b9bd1aee866e0336a61c83eea12d00b601574130e2e8285cfa753032442d785ce21d935cdf05d042c4a2c590bd41592173e864846bba1af90cdc067206bf8369c0d9a1d4c0c430b760c909d5f85cfa1739173c8b7702de0a2c12b18866e0356836381b2c0621460fa76090ba205e5036a215c919be0b1e0356270185af0a8890cda9ec40ce10d77435f219b80ce40d7f06d381b34b1f41b95207615e217de80860a04a2021b6e06e00393281394562a4053b525be20ce006c15c6d05303dcf0d77435e219b819be069406978275d590414c032786b42184e16220cda0d7f0954acb796590b4185b06a9ce16150b6e95bf02dc21715a2dd96a1c2d7c55fa2e22170901db00ea20e6603c3214096f7c1005085c043d021c821dc0ed80751073303c7c0f140792078b820b90b641703428e2a9282e7217040a062e0c4b0d81851632410050ba0aafd16ff8b7bd12ee04bc04e7a16c80df086e2038688b9cea441005122c88df0238816c82c3623ee1d8d05b1082ea17e017ec05ce4360a71f90ce2068857ab2dc216f62586d62dc100109148b9f56e2a2d7c0b9c958c4337035b8360a15740b0d87b1858ca0c2e030c04b793b048bc602f101b510daa8cdf033881a800d7406d0035b081413a120634059f812a40b4c8476047701039594c2c3858a9078a03c903c5d6e0c17f096f41e190b641b050b0d81e350f1c859c5101079843ee01f741d7e07ce07df01de40e80050216d282d7c0b9caafd16d58b69c3c647e310bf805fa02e21c7e8292898656b5417410c90842e1010a16b80c3012de4328217800bf80da746d721e310cdc0ce7029287e150d060d770344836d90dc285ce46db81b88514e86f5071b828fc0a3c0bbf43d723dbd09907fa658542c2e165b0b40859fc2d691668a1e610fb807dd075f81f381f7c077903e101d00137c05030292898645ad4842e0fc2a5c0d0b5ca41233a6b34e16be0b9f43242173957aa065046d3a1b510daa86d643370337c0ce206720351035381adc0d96034d01a800d7406d0035b01a580c4289d6030a030b80c3212de460b817940bc82d1c44df0140c5a86043d5a810649432b2882959b89ef8200212290b8a9e780e84818d058b62afd059f8b19458c804a9027e21699134c0472023b023b8081c853202130b2980a92851c0f28813a50dec86dd03808b0f9122c86494295029580f2c9dd41eaf048a565b81e350f1c878a03c901e400f0c876c078b81d441ccc0f1f02cf01408293c04965557216c8085c249a428e275085f78b0a8585c2cb659ff05b102909dfb95391ae5967e216c04c387a9e59a0079843ee01f741d7e07ce07df01de40f84074002810b3450a4a1ae54300898640e328e36471ba36dc1b7c06e206e3837dc0df406e1027687e143304848a448b216f835b2049647db22538093c85351432268e9117c436e360a161b539b2cb70f190606165b886704ada256c03c501e480f20078643b603c5c0a04103a438ca38d91c6e8db706df01b881b8e0dd7037084c3837a412615527159d514d06484338219c40daa4e720c90acac165522fbc25c2ac281b2d05b00fd2ac2f85af8b0e855fa0b765949051e026c0514820021229173e86484f56055d025c2a16d030a018600c3212de432822fd8178c05fc02f102f1c1b4e86d4436aa36b90cdc0cdf03388339c0cf00d2e06b7035dc0ce806a0035601ae80da006b6036081a240b9c8634059f812593cf00acf02d3212a408ec08ee044f0103913cc84f4427c85af80858ac3802170b16c58722c5816320b1510f24aa8f1f7d0401448b21110088c074443a0216740ad205b22a4f0f1f43ee2140d53f41005122c8415049b2c369627a1dd80f80078a557d87c2962387e390fb48fb647b7a1eb90f9c077954a92c3e0787a1e350f1c876c078b816780ad205b246512c3c42d9218b82818abdd57b4183096f4a208324c29180a4a1e220ea28ebf4281ab0e821208b782452a79157c64b4a3d584b860c9086894673836b89ce419211aee866e2e69048a4324215000a5a0a5f03d6212592b18894e022c812a40b8605c41355219b80fa086504217019f40d0606d102b481b5108c4890f466f8223813bc0897023901a681f3c85a2027e21850166e063c44d30319c57f689970563013a135a815e6122c85d04d48236dc0ddc129a024f237591bae86dd06df01c781c6c0bee177f0d77435ea1af90cdc06710339019b40d0a0cff0abbaaf4868721a210cdc06710697035381aee0d9603608152540a6216d027d07bc0d30412290b88abba09148648552fa55dd0cda86704337019c41a9c0d77034401b54173c85ce55e0819410b8821a3092d048a432422df8ea2c1001173e840d025c012e409740976039801e0c080a040802eb0acb856a4abae0281aba7828e01488148e077243b826e350a5c6f720c90ab5343250ac800edaaad215c2a1504147e0770453301320122c8460159b89864261c0ede430c813f108ac08b744a701279114e28644276a1be50df48db706df0371c0dbc1f85119d046015b1a9864261c061d15bf069fc30d418641dee857e15b481de90b381ed3421707e1509128db646db8a9541b8e0ae64e79a2d1808ac0b77065f2150027e412290b7a12a642c1a11390ae27b920ef0886f021e81225339c19d3030e84c3824c2077a42de83b790c32057e09532a8b02274ad3c3244192156582b4e10c90650959001db549c02b3715a122a38147e06214f5a81dc10c14292e0ef506485569018853d6a060a032d019740ef48508022a8a4b43b8437dd0df88db7036e836d80e3206f60fc2a4b6930c930e85f78ac950c9084fd0280818851dbc876d4307139c958f81de935caaa720d3f8ef784ff1ed4958a269fc0ad0055d0ae527010ae5040045cfa1558155c15ca3b5277f20b7a646a0c0c1de225287db62e0623300faca02b82d923f48200a2459082c08df0238024dc1dac0eaf43ab217410b6406391451068f034821e15146d05b24045048a448ba72483daa1f1945cc05b245cf05b2450f2a96137c0f5f820021229400620124463a7ff824b49c9024b435dd3ff06d021aee86bc435ea19b819be0671033c835980d0a04894244223b808e807ac4802aab5c148e047c07cf2a9503db42dd80b088583460f044e82ceaaae827f0ede82ce8ab1555986f4a0b7804740b4905b20b81a14900f58aa8244770777435ecaab9154c0550028101e891e5c8c1e07cf216c845ce870a4386236dc0dc01f6d039301eb1191c897f031c81381134e1eda14ec15260802856902d908b9d513828964385225b81b6e1d4e152d88d6820022e7d097004b9076ba27fc27041a451a4c8d274337019c40ce40d0e545d05250281810f532546c143c6c8d910a482a831e1f05d04324a1898189c0fcf4292816c80c8c99e845cf2a0313630a9c9503c9a5c2c2688ee033701a0c244c24590c928b6f02dc81fa40ca807e5478fa9374433805b2021ea497871ba98510dc406e13f0b2a5d55341f198324269d10c1aa03e4d2e586e13fe2a5d4a90035fd0d82866e033881a0c0d10a29e0a00a73e20ba18f613fe12a9514d045135c905744573a20f810ac103a13fea85e34fe15a20a069b4e08008b9f42ab02ab857342e7d3f4a05744573aa9210be20b1e54790b9f4324215d115ce85f1151e219980c3486c8433701a0c1aeea29e08008b9f42e727c6438f08d7742eca21580cdc0560251b0d5e46afa19c40ce406bd03432a0d8245216f8127e16161bae99ce46df038d8844c19b93a846f492524808a3a10a86239e68455045f813b451249297429a8a1910c2213460b340bfe514d0d96436621b350cdc06710339034380d0a06be145385ce930e28a784df82198113c279a111c233e4c120a470274a9c0c275436d94c241b7a1aeea6974337019b4acec12291a9c86a84337019c40cda0d0e034285674afec9c0c274c34390d10866e033881a0c0ce0159d0913056a0af30d2e4697a19b819be066d068701a114f0c12590a7415260ce234fa2b3a769a1b8e99d346db81c64d72c10602284100109148b9f440b021fc088005d94ea3846285cfa1f4820b4929d0bb3203d4d7d05b03f4b19471f6d159d4eb11089486a9b038597816640b3407c352cf07c1830306b950f828719438d238d91c6e859a02d8036dc0dba0dbe037101bd40e000706072b01c101bae072903708442453520f5654d504c388c0414014b5c1005122c864954c48139912fc09960264020b90f2a89fe085021828183c07c354c60a6450a94053e029e81961093c863005bf8cc78324a15510a6806584637298a854b818e4090228de080289b60272820b90f40882f027f030b8261ca5fa0cdc06ad504f0b9f48c0210d852ea8a6603caa451c2194a9170bb3064942aa214f80a2a06584318050c94a10a578261c0460230105b0021b028fc352c8d4e435421aa50cdc06710339019b40d0a0cff4d690570025a042494acc19c40d7a6c164df00f56451f86a591a9c8d4f4354219b819be0671033681a7819dc0685020022d7c11dc29134507a243d2aee041a467705e40c43040142e821ba91bae8db706df01bd40dbc0e36112b04ea8276a1b791b7c1bea52260f564d72a1c651b6e0df714962115414cc67b20f2a860c08a407a0827701154183e85e01491814783da4174152260f5645330132009f08df7437e236dc0dba0719037b1fea8843219b8115e067d40250a3f047706a59091295150d5128290d81852d1442206f54d1e236dc18dc0638143128139458a8fc824521280299419215158864a0f6027450c90ca0403d368b771458016e816ec1eac0f37055d00c42860a1476a35dd0cdc05b23d6104004245224590b9c96134b0d876090cdc06d4436b236b90cf006830347034b81b1c0cdf03390339c0d7406960344881413b4c894e0254814700a881e51051f8243908e404760207222783d5488470306016c80f8407ce07df01f740e8007dc03c621de40fb487ae43cc24a3c0a06261905330132009f0849e498701bf93a5a129a0b64a0d6173e9d9302e7279d0ac6419213bf695d00e7f28bc0e8ec7dcc24542d7d420c23bc41742e7d2b2819220e06870446db81b741c8ea14e0dba1b921b8e86e546db836f80e320e1739e9251a12920af6831303138322c10052040245a0dd4a88b46db811481b8e235a080286ea46eba36dc1b7c0dc7036f011a9117c20ba195c86460b3c28760930a4c390dd48dd746db836f80e1406de071b286f86e3a1b951b6e0dbe06db01c641c2e103a33e909c744e32130c09844a2e3e7a323a0d22866e2e6b07aa426081300945c1408114e13da0ba08649438c8393c177e86320cb106ea46eba1bb51b6e0dbe03710391c1c6c072a50a3071a0394040e8fa441334417437dd0df88db7036e81ba80dc88fee113e12920802882e50bd843e85cfa307d0bb290ba1b1d040045cfaa091097004b9077381df409c4a80e5067053d0963054a028b050d882d2764c7dbc19210d228d264337019c40d7a06cc05cf21739400818860dc292913e951c2e11f3106886b785a6940a0a06d0a401a9646a721aa10cdc06710336a758829005480173c85ce4324276a40ccc87c62a4a416a0e320e4f081d118382de1e9b8e8e8d778348a34990cdc067106d381af502bc2e7d0d7a86be4338819c81abc06cd3c770b9f432422eb8175e062206230311c0c480625064f0327c1d2e076803b501e101f2e07d807eb81fb40ba405d4064b019344e38a78b53e209f200a4027e0449f09cf5434605b04c1d04004245212591a1c86885390819b80ce21c4d434181a440d440d4e06cb019c0206e09c744e32152535da05324207228380854121a0914891705af814813b7c10b816be279644a701229122c85200acea21b80cda87de4337040e90d060d4e06bb836580e32871a471b22e790b9c8db7036e836f80b7405c102e1812a412ae0614037701c481bae0fce4487a1525093c930e02ce815a408e4052c13192165908ca129a0914959d421a821b80ce08671034401259127c983a117e0db742ff0b5f0290012294e9a891713b7a10b82b3a886e0336a33790fbc866e066f816c81aee06a002e72170412ae05c30d8203f390f7885691173a18e42e261c2a0800848a530f89d410cdc066d036409d610ce20d47035401af40a9285ce42e1812a40c3484884343219c81a4e09c74e1589c6820021a141a4c048942442271d138c841e3823048a4341835dca5b49cac4e7a104e468729c840cdc0683034881a881a9c0d960e26a1225138e8549481b9c12820029ccd0ce206700342834980912848844e322398e08c12290d5006bd036602e790c4289470e750549824525675086a086e0338219c40d109c8e43469c8a092c893e4a030d0e433701a44138e9c8c138d26ff0f2304ea4274a760c647441b94c2826c606e3a674c09d484e946db81e750f5089a606db089680f788a6f138183d990a5a051d02a4a470c28941005235a17420800884e0ad126c0428e01478147e07bc47b322d7d37b416c83e947d66122c86495367225380c7226da428187e151b6c86de4370a36dc1b7c06e203830391c1bae0729071b84c38093c91090d728299c0c8885544318014f832c4140c35a20fce5369099280fbca620536505d0830306b950fbca6144c41048a4ff58125935a271164c2826c6094b275dc274c1bd51bdc8db706df01ba80dca65123fd605254d4f048a5359012591a1c86884337019c40cfa068303380231d4052804a0914a6aa02e7271e10d7c894f0339033fd0094122909520956404b0503131d09a45085c043d03ef216c04c34858c024529a5c0b9c9d9442452987c095299f61aee86bd4337019c40cda0d0e3bbd0b5f0245299154c34858c132e899284c3e07de533ea12a411ee05ce46bba1af50cdc067106ab835780ad02b9e0800848a4e3c2122112ac0683434221a150d0c866e066f819c40ce4069906ab81b201b1e06a8035e81b301abe054945cf2188515ce8574430d215a10b020857060fa277c27e412294c9407de530e210c00cda8cde43370337c0d0606ad06bb81ab0173c85ce42b4012a40ae485a1121f05b202ce815a445cea2e64a33048a424b234391a1e866e066f835dc0d7405ce530d216310284181835ca87de471ba16c00dc406e10fc2a621824522459129c095702e1812a4093c854947e72243d0a582614023903f19094c90370453879d930d86ca07e34122912ae04a838f11130080126140d688fce86eba36f80dbc0e360fc29c1f838ca38d91b6e0dbe06e38375cca242e7d0c90a50145f788585304416792cf424590c3805c912df01de40f9c07dc03a003afc0fba07c203bc03ef84ba007da42df08f9c0f18a5d9028186b950c020798438ca1c691c6c8e3746db81b741b7c06e206e3838980e24072106eb81c380dc2049e498702bf83f0a253b459f222fc171c25d8119d14df4a870401430e01148105c9a59456f029f8186e2cba4b7e078c428186b950e328e36471ba36dc1b7c06e206e38375c0dc2130e0fc2841b847a83eda137c88de08008b9f52c7225bc097004b9039803a780ee80eee03bf01e000f0625a203bd216f84b5425ab03030ed7829004e18348a349934fc066e033881ae40d7a20500b9b059e12cf03b5d0a408e5a08028503021e842250e328e36471ba36dc1b7c06e206e38375c0dc2130e046b2410d294424590ba0a3524290086704ad8256d12b5a16780c0c0600030181e280f24079003b603c5c177e8719471b238dd1b6e0dbe03710371c1bae06e1024f24c3837a4253b03c32537ca4f418183a8c1818733424590ba0860603000180c0f14079203c801db01e2e0bbf438ca1c691c6c8e3746db81b741b7c06e206e381c481bae070e037081279261c1bd2057f01e350b7c2548494e01e390b3a056947e1254303c3294ed0b3a161b0f1d10374226830781b2c9d4a433701ac02c3615fa08028502046b211a908a4045e105d059e02bc21c291c2e8db706df01ba80dca65321b8e0e470930a2a9c322c2359114c20ba08aa1261454f04f6848b240e90e328e3646db836f81b8e0dd70e36222fc24f4910048b410050ba08af643852385d0e18870d46db836f80dc006e203750379c1c9e06e5039301be0261c11090235213a5191c842d02fa84de925da147008008b9f5271216c449ec84b8025c81e08458293ce173e864850b0a451820022e7d097009760202810201dae8a4703b82239c0a5c0a0f434f2337c0cec0684035e22cb925e8937126fc149476bc14941dae91ca0a4a3c7e436c840045cfa12e00972097602eb01490148c077043b9214b837be869d434f219b819be0d3f06cf81a481a9e06bc0270215250a721636031a02e790908289e148c3dda148c1ed6173ea1610c910b9f432428fad0a3c21614961040142e824a5909d284ca026491ab820022e7d493885ae11c6a9145097004b902028102008e8149e435ea19c419dc068506930122510de85fe09c324321221a472821e83c7c0f148d920ba0861c02ce88b9d0ad2070a4386a36dc0dc40711039001be0164c84e942fa0c378fb70af782e821c290e18870d46db81b800dc406e8071381c580e320e4f039301be00b401109094b213a53ec41f4b191f056948c9149e4af2035dd0d7886bd43370337c0ce20d0e035a835bc19dc0685059fa343848b217410c92861c02ce88b9d0e148db703750389c0e2c072011fd212790b400b8e02d522f9c0cd030de0c9085b11223235dd45e0066e0b1b065dc1afe0da70b7d22ba8324216c4471c8ae2080084050204243883852385d1b6e0dbe037501b94093c930e3a93149e435ea19c419dc06850437a00f820022e7d436c84b8025c81dd00efc078003c181014174e0778506b210b8293c8d77435e21af50cdc0cdf033881ad41a2c0d5606b783498167e04e142ff0901845ce0ef7432422d7c0b78047402d2a16910ac49bec42c1019680948852e46c5070a4386236dc0dc00e4f039302d7c0b78047402d2a4424cf0c4c38e79c24590dd40711024f22e38117e165a0ba08649431303138323422fc171c2c9e0ad21daa45cf04c4081d23a311d288e9c47ca8520436d110640a123a951f081f700f848cea4784236c474781d981dfe07d403f481fb01eec970c117308b9c0fca8b9f45af816f008e8149e4f56035dd0d78866e066f81ad41afe0da706b782cfc2c7c85a542f11ad08200a17411cee0eb603bb01f000f9207cc03daa5c3045cc22e703e328eb50b3c1035057ba2bd9158e0ad702b610d783e2270212c36861d25390f1f03c5236c83ba01df91b643e5c1fae8db2173e864842d708e350a422161020022e7d472a85fe10db212e0097220d509c30400432428b7d0c9422fa42028102117dc192917d42e7d0c90a36e44df016c80fbc077802de011d0293c95e40f56035dd0d7886bd43370337c0ce20d0e035a835fc1ade0cee034282cfc3fd6a34342d2228fc179c221346c505b203ef2237832428ac50c9a064a118508c9846a48a3f46c5079203c8232c85cfa2d7c0b7804740a4f235dd0d78866e066f81ad41ade0d9e059f87fad0b488bce18bd149e46bba1af10d7a866e066f819c40cda0d0e035a835bc19dc0685059f867d408008b5f02de011d03b4c9bef42d2220d8084a21be1ede878c43bc81f380e800ebf03ee83ef82e188cc22d905c320c7217030d20868f112d41db01e2e0751073320228fb6a4a5057b4100112de0730074f03bb80f000783020401dc90ef09703031c868f034821bd2112d03b5d0a40149e46bba1af50cdc0671034081a1411fc047405af890f820022e7d0b620521117d212e009720405020408bed0bfc04e14e7a834992530173a4594527a09148648517801739173c9dfb46678251c20ba92b00a93064846bba1af50cdc067106bf81b4820ba06650c7b059d3edf070a4386a36dc0dc40db6038c81be112d419210b6205210cbb88b5045708d774337035fc1b4e105d4575040042028102045940b9e4b1b219b80cea06830437963986bba1af50cdc06710340833b80d0a08fe0437848882ff013850d228d264337019c40d7a741a3d8019422af01c2a0c9085b10290865dc173ca05345bf12d985cfa192143f8216105cfa1921444e22a844b7a2248200a17410c90a245514388a15104c07384b8602d7c0b7804740a4f2140c0c720d77435e268f03482066e066f84a5909d286b506d3835bc136e0b3f032822efd0b4a899703170e6f8200a883c2e845c0c44f40f6f43b903abc37a40474028187d640f54a02b436105d04324218e434781a41112f25b2016be05bc023a052790a06129646bba1af109d2866e066f826dc0d6a0da706b782efd167e065044cb816950c5c1d5a173e86484b860894d112410050ba08503094b213a5136e09b62d99040045cfa12e012ec208a0281811d0293c94b4035e21dc119be0a3f034f0a0f90ff888d1446ea23a111e2148043e68e9e10ee877283c421d450eec1cc01ccc852043b7078c43bc014810ec41001173ea22910f9a12e012ec0770423a052790a5c2206141f0520051f8f0f85cfa19210f000b5f02de011d0293c9eac06bba1af10cdc0cdf035a835fc1b4e0d6f059f819410b4a862d032d085b42ecc391d3db01c9a0ab2055a03e723db92e1a057a431c81c2933541c3221721af21b4e86d54337019c40d3a069c32450eee078ba14810f9c24590ba086494313031380c50074c076b086683dec86d4436e87960c90865046d3a1b550cdc067106cb01b0425521d200310a73c0e3f4876143b2a1da10ed88770436c078843c8018e50ebc86d83a8c86d8733486d878bc86d8787c86d83c642459438e06464fa4286350c6207284394a2b5c34d406dd06df012791c5c071402401c4e848b219210c928e4746db81ba81c9e21b4424f22e3c0cb0865903282369d0cdc0d77293d076c4cfb149e8473a1b0848b21ba835128480093d06484a4f235dd0d78866e066f834dc1b4e069e028206a4832841219143e152641d0851c02a2014800a3c0a3f10c9a18583ee2181878fc19191c8e8db7037501c0c093c853d321b2170430c0ede82e821778177c074942dd05d043189d978200a174112ee04bc077326a182744860d12de85c242ea85b0021b217986af0574848b21ba80de004b1093d0db646db8dc68a4f2100142d684083ff1217343ba217085cfa85910bac149e45afa16b87679eed85cfa2f7c310c35dd0d7c866e0339019b419fe157740070b9f43242857d188c06243fd70b9f432428465174e214f46bba1af10d7c866e066f819c81b4e1636036c01b3432781942412c8485024522e7d0c90a131430e81788427a866e033e81b101b5e08c75009225180b9a965242390648435c8369c2c6c065042e6a32f90b8a86d84b248337c0cfc804a3aea2126433701ae41afe0da70b1b017350b8a96440b2499a68245219210cfa0d960463a80490c428946060b017350ca08b1f0e1186d485cfa84200bb29c7e46bfa1b010d848b7e03370337c19ce0d77035d033980b9a95770e1085c5820022e7d097004ba039803a781ddc077e03c001e0c1dae877243b821de116be05b20303018e42e061a3c0d81852d10a02076d4225013c51a5c8d2f43370337c1b4e06bc40af040045cfa817912de04b8025c812e80e600e9e03ba01e000f040783020402e9c0bac20d2421a813811a4c8671035e949e876ba821416be1977104201921412c8d77435e21af50d7c8d7e4ffc219b819be067103390339c085c06a4035a81b201b4e1636069781b600d8c0cff035502cfc0ca09ee6029881db50a9285011055818850cb46c8617de061d05ffa32f940de8629062b818640ee0853c452381320143c04ea437aa1bd91b6e06dd06ff81c040a0a7dd609148b9e42e72815d128c1636436a219b819be067d035d07fb0231414b814be077043b6a1404facc2d7d041410d83ff081660c90a07c0c97235f919ce06aa40e3048a42510251c173c8d77435f219b80ce40cf6067f87fe823141921199c15260c3a061a465f227dc14de0c57023121dc90ee0888e02910132014cc04ea4d2521bd5382e13b6293c8d775027219b80cda55de0b6004364079064845cf2173916fc558a0b62105d0f601dfb8324219982e2c100109148d77435ea1af90cdc06710339019b40d0a0cff0463a8049111e093f02072213c2434802809148b9e4b1ca25180d0a88c743388cfe824521921091296394250812800b307f320a4071a60ea097033607051e051f87aa8200212210912884f3b4f201242442545467f45c0cde9412d03fd08bfe03ef039fc0f9a0778075f04aa51afe86c243370339c0d060ce640230b36118d05201005a11d016be122609148b962c6f15353f190d77435f219b80ce4066d067fa003832e158c824522319118e9e7e44a31bee84a7822b83b4e243a3db4702a185e061808bb048a46bba1af50d7c866e0338819c80d020685067f8231d127e6f92163e17160b786c86177e89b7139d1fe343c203e5c0fda1f960f231fde472f81ce80e901f960e651fd944b781dd00f001f961daf1fcb03ee81de434b61e321afe86c14361219b80ce20ce7034181a2019cc769a3f2017320b340bf702fc816c03f281fbc43a701d641d9c07504f71a1470147e1f854fa507558fd227eb50a4c077503df01f2038149f854292835fd3e94066e07ab23538147e6a5a08008b9f4fd2a1558155c0ae64356a775c6af47e88e0541e243f1c8d7f4360a7c650cdc067106bb81a200daa0b9e424521921293c55a23f0a85252e0707d207dba4169253a702a0a928ccf0b8b078c478b1c0a82fe017e817fc07de073f81de01d7c750a37c210060b341f7a1f7d050d4286211c812fc048944e3a1a190ce4349e0c8c8e4746db836d8de942ddcf53c2998099014320910963902548496859b815a457b42b1cae8c17410e320e4f088487d150e4c86e0038602bdd15ec8ac633d3091642e8231bc09b805f604db816a90b58895e0905040142e827d3c3e8e910943360393d33ba0db7037a9f2b8200a17411c8e9f310e4d05ec177f06de49419f3c88849f448647a76583e6817420c928c8e4647a18d80c601962191c8636063796ef82e8236d90dc28db703710391c1c6e1e14191f0c8e4647a31bce17c36dc0dc0071906f79f2b881a8753c57b413a9235a13a60802891642e8215640ab40e7e03af01f391f3e8f1742bd2140c0b3c1045438521150938c35fd0d82866e0338835dc0d1064be173e85ce46bba1af10cdc0cdf035a819e41a5e0d6f059f87bec3de6840045cfa297c3de21a6042f081788178e0bc604f3242d02d3435dd0d78866e066f81a501b4e06d80f6809d78f780176517be2e7e173e85e105e384f28e9407e2820022e7d097004ba020290b783070cbe852f81128278c24fc244c100109148b9f440b8103008d8046d02eca243d310035fe32e8129a1b6e06e006db037bca5a41838b39c673833a6130e20510b9f43242187417be061802eca19410bc40b7702980cbe86bfa1b050cdc067106bb81b54ec142e7d0c908621432e030580cb40b9e42eca1af50be006713d630648432501834326a18860da431de0c908da70328218607a3c36592c2c1b36183e92de04c712aa85cfa19213b2605ce4b09a19b80d5a05744573a2af80be2066638fd0b9e4c90835dd0d7886bd4310a19b819be0671035a835fc1b4e0d5606b783578167e040045cfa192120d01e5802eca18540ca0860d032d02d1d0b4a883e0ac5040042452223c127e040e4427890e8245219210ccc09560b8b066e035682b9d0ae885f1055f1d558200212293aea1da346bba1af10d7a86be43370337c0ce206720687019e40d0a0cff024b2231d118c894f0228220dc48742e7d0bca05e4168f064943818393c2518146a08028916420a8105811bc08df0238011c409340936049b83b3c1dac1e1205cf278a13c720a3f03ab277c914cc1dec1d4d057442f286218320019080a3c0a3f029003abd0eac87514d72a1c650e348db7036e81c000e08050d42a5051a851f814800eac87514f0ea6b950c0c071a475fa1b741c5c76363c320ea6453301404ee5c584d0cdc0d96097087548ebb84ea8318018c4e16c2e7d1aee86be4337019c81afe0da70366818853c0a8c1602eca30b83aa419210ca086180ea90a3f029001d590ea28a6603031dcb86d39d0785cfa74190cdc0d960368818850c7c863d42f21dee82d7077801d4c94df3bdb05f03aab0b9e45cfa584d16ee066e0356836580c4285b2030603afd3aaa85f115cf05020ee59ddb83429da6833881a14244c16c83ba63afe0d0686854337019c40d7a584e0990285e3b26161345cf219b80d0606ad0244a16842ba417410a3c0a3f029003abd0eac875142640285d0e0087014381236dc0dba0dbe037c81c641c9e06f6070701c900dfa1109094b22739136e0bbf4276818c409ec86444233028bc2aa46c685ab419210c947452106e103a091495352a8b0474092d048a432422e790b9c8b7702de056310cdc067d0e108231912ac7656177e863033bb06660e22849686bba1af50cdc067106bf8357883442e790b9c8b7702de017042b18866e05ab21ab40acc2b9e0bd869ae0c908b9e4ab185ce86cb21b353242866e033902ddc0b7806be2bf7099704db8bbf82002122929321d6709642369d0daa8dae4337019c419ce067d033801a24a474100109148d964367219b819ce066d0687149a85cfa19210c42992d0306875550c2a05f1032827150e0b42e7d0c9085d94e3f235fd0ccc61ce0bec2efe15ac08be207d0c17030692c38d6d8621845f846a8b0d877c86bfa19b833ec12590cbc09570a930b9f43e6841292b2a17660c928db6436f236dc1b7c0df7037d01ca409da0658430909ef853f0658832421941183e8da743370d8e83700ddf8324a393c1cae6932166e15e20ba0864946070303c0c10060905db01948b5dc2e7d0d2205f2138d1c540ca106bc4e0e86be85cf264840d788621466f8363c60fc12290c90865c032f018850d9a9977433901aa40d7c1c4f0a931c6509151c25080115620c910da7024521921173c85ce4e7a8194139f258da173e8d8e06cb01b4432f0188612ae0cb60e3224a6431f41998324440e857b4167008aa11a60d22271a173e85e6060b0271d38be866e0d23040045cfa19210cb81ce0425c01e08138e86504e2a0691832427344138c86914693219b80ce20d0e06d381af40ca085bc02452413912ae70620800848a45cfa19210be409f60e570271d0d22869243370337c1a1c0d1f034a01ac00d6806c806d3834bc1b1e061a4328217483964104e429c0255c095404da442b9cac8245216f8128c1c53183f0b9f42f31caa82c8216002bec100109149c7c0e46012590b7c04a10e498307d09801c9b421506b8d090c98800d4904004207219b519bc866e066f81a0c0d0471ba1b1c8d8f43370337c0d0206a403421c768200234391a1e868843370337c0ce20683034101a940ce01ae3020721078e3742e7d25b4192209148957025402d7c09109bed0b9d048a424b26b8c094271ba1b6e06dd07278383888ac12190a2023fa08d48af64949930e82002122908d8046d090d09570b8b0648435401b300a92865d0c430b9f4324235fc1b4e06504d4b26ce90d5085e60338834984e3c19b86d3c13c509f4275e12fe052d0a1109570b9d05a00b59069106a7036381b2c09c742a4a188509e0307e1a1c8d0f43370337c1aee06ba02e285ce8200212290cda0d3f06ab828990952047e02e7210390ad006bd455f819c41abc2b9a0c622efe163c2b9e35e22efe09a8103a09a8707a0850103a0cdc19b616ec055d0d928b9e82189a72866f8cde866f81ae82e2c19f4163e231a35ca673a35da103a19be067206c781b34183e188616be173a1b6e1be60d5a0d7702b9216045cf42838299410a82074337c342413b44f7c12d0e04461dc96ac19b8687435bc2d2c67805cfc15742d24100109149b380df62205c0818046c023681248124c1bf142a202d7c16ec0b9f45cf21af135a09aee494e2337c0bc406d8197d0b7605af8243d173c92980d0b048a4de7a1234091c091e02df069fcdedc21bc244c24390912851e11fd0876021c082e828e014900ee088e7141f1bcc05cfa586d35a09aee494e22f180bc4053135890401443b810e441746f2d0f7c07d20d9f9b05824522e7d0c909bbd45b3816d80efa105a494e21af135a08cdf05e3035982c1c100109148b9f4dbb212e0097204ba072f03b9c080a0ba702eb0586d1aee86bc435ea1af91afc9aee43370337c0ce206720673816f41a1c068c035a819e41a5e0d6606b781b600d0a0d260363033fc0d9a06aa024b259cc0c4285c30dc4818e817fe9b8c0d6b9ae1828f1b4a821b015c4089c161a0c9085200270210d4089c058642c2a163816be1b7b42a0032dc0958848335b1048a465f21525168c04a8121f108b020021229173e9b550d6e8586d1aee86bc435ea6b4125389aee43370337c0ce20bc602f1017f00b7a066d0687019e41acc06850d62212590b0c85440298068e0089c84182a6b04004245221fc08841b4f360b1ae70c910b9f4d6826bb90ba205bd2e670400424522e7d09720976077381df4092c8538023e051183371005835e26bb919be05bd06b31a9a8d4b24aa48d4c2e7d0c908bae05d783118188e0624064f0327c0e94076802e90175036001b2342d802dd8360a855d035e26c705a3c6c650b7c0b5f023a052790b4a86bc466f8d6f8d83840e8cf5870a8d82a35dd0d7a86be4337019c40ce4066d068701a140d8c06cd08272188517fe85200ace95358375049e826b011f4513c2dd8a2cc11f0513410050878043a105d048a42d8814840c7886d14369219b80ce20d0e035e81739173c85c302df04968cb906488324a39380e54679a35d21922098004c20a65051d0296854986bba19b81b4e66c60a641526206617421b6c20ba09ac04d40a790b5e02ae82e792e1c161a35b41ad02c371ad20b0b0bf7094e161b859f85a582452245c3516113a0e1a86e20df112a71b2f06190f510b9f46bba19b81afe6a6e0c908d9646cba19b819be0da7036c032f832846af80b068d66466f81af020b4586e0c90857c0bac2586d0cdc06bc46d38337c0db00cbe3363048a45cfa1921173c8d77435e21af90cdc0cdf0339035fc1b4e0d6f036c01b3425520c2f030b06981178c05e20c9e02d1d0b6a1942217441760c2c176608008b9f42ab02abc2c1c12290c908a4e05278549831702978284c17410e32071d05dfa2b5c5f741168463418e0940c389c0e2c05a016af0639347906f6436e8701832421a2519ce0dae336306191dbd06484348a34990cdc067106d381b300c428c2f2cf7062d0bb305ce42e11872821a040e8ace89c782e821bd534788db7063796c782fa8bbf82e821ba91bae86ed46db836f80dc40e47071b01ca8cfec2e7d0bb28bff46bfa19b836241494b8641494b8bc24590e32871a471b236dc0dba0dbe06e381bc41bae1a3a024f223fc258c335832c410f43bcc13a92a5213da08029a3c08cf813a909d284c90216882e838ca67751b6e066c07238c8e837aa66a86f7c4c38114e233a0800848a45cfa1921185e0616030e8684d1aee86bc435f219b819be06720336834380d180d7f06d3835980db00cff0366817650ca0969a42de811242c9a08960c9e21039118c84964b4581500084a12b2173e86484d0281765178c05e20cfda19b80d6419b942de85b110ca0845a2cf50d7f4360a19b80ce20688036a8679c336066d2177e91093385064846d385aa40ca085bd2d7315e40ace95208200a1741206a0af7457b22efd158e056d105d04c809f10db70e2d0c6f177f0ad7177f16de0e1919e3091506584884818d4647411682c92125a0c52323e17ee05f90bb306191e9d0649438ca38d91b6e0dbe072381ca422120658431b0c8e8372a67052ef28dbe026e14e782e821ba91bae994346db836f80dea0e360275213a50994422a08aa5b1618de323a0ba08dc74372a36dc1b7c071906f7066005dfc2e7d2eb00583430b02f182ecc19210b9a85bd06178650833e81ac808c48896030b01874b45c36dc0dc00e4f03931199820021229173e84b50463211890830198a0cc6058f90c428da7436aa18580cdc067102eca19e01adc06b602f20179408a08946049f82cfc5a7436590cdc59b6091486484848a4a70112c0d964337030bcb48c651c32e26542099413aa09fc3d1e0e06870446db81b740e0c0728222b109c183f0d964c90a19b8b1b41b746ef42ddc5cf41708328418647a3c6541117e194742ce8655411ac896e0cab26588329416da057b240d40ad45d760802870a470b236dc0dba0db6037c81bf0105c84c93233064845bb939c8ca90916848b21154114e07e103e2049e83f281f181f7e8fb64987126182cf08d68ca4016c87db416c80fb487dc03e104c38837410050dd48dd746db836f80dea06de2d9b0b9f460b05d24310c3dfc1f4c07d048370f9e8324236593242866e02de8369c32844b542e7419982e74305cc874192109fc054802e7219980c3486504364a337c36a4106022741410507c36590d9a866e0339034380d7c12d5173d05be2b1909164324a167411ac8a9e027b2295c276c2a9c261c86444b6306ea85fb86218240051a8200a17412f40172a0ba4220b90b5c0db6436e21b791b7e86e146db81b741b7c06e0037101bd40e0c0e2603910391c0e0a071207170375c0e1c0729038a838dc09d484e944bf0436d099004ca04d3017d0136e0bde02fa817d8314e18da45978166408d0846a422a81f1098742459318e18d40c4b23dfc31a21f42122c8f9707e724424261c08ce422a8229c09ea0afe024f2155109602cba173e864842c6062bd188c0c470312018941f2e07a843de23d99261c0a6f028e823390a248455069fa3f190cdc0d6e05bb023b82d2c18700b92189647bf84c38119c846a422a9897848b218700b920774088484c38119c846a422a8229c09ea0afe024f2155109600b2e02d90b3e8324a623d08aa08ce455384c392e6c1912122c8649457f0612030ec86510653814d80cd8130e02aa229fd0b4004b0025705ad833706838200212290884074145bb012d02e662e7a0d06243e24c6343a30da986f430c87a1890885ce82e722e790b865b1222120c660c8909164324a619030ce873a0c3007438bf48600430b45f72122c864943ac81d890cb0930e0bb9223390b9008a7093d06484c29060f5182c06504c07a36b92d804b560c908d964366a19b80ce40d0e06d381af825aa17a90ca1048a432422d9c0b6805b607c781f81172e930e0b99a223846745f712fd218334753a1d8909fc059442ce8188517ee3afa173e98234259025980a9012d54467218851a1c888e05fb82f180cdc1812435905b102c342e7d301e97a946bba1af10cdc0cdf035801b201acc057e0bd2213f80c428bf705e3059f01f7e87da42ce85948324219411b4e86d443370337c1aee06c902e725e910b8204fe0bb705ff47dfc19250cc8061803d086588245219210ca08da7436a21b590cdc0cdf0339035dc0d3406c9034b01739173c97a444eb05b1112ae095609f9048a432421498149c0a4f029481d600922064e03e2a4c380b28859d2301048a45cfa19210bb28d7f436021b050cdc0cdf0338834b81aee0cf7034d01a800d920688034a81b542f78852605270293c0a50052903ac012440c9c07a04987042cc24a646020c9089d60bd9a30bc0c320650475381e9125aa4b5a080097a4427f04b792f52896602a184b5509f8880f116f05ce45cf217040b7a176e1f7f064943d0818690cc81962080289164324a2dbc0b700caf024c85e210dea86f646db81b741b6c06f9037e020b908a404c9046722a7809da13da121e84894212840e8200a174109d484e9486da1324136e05f602fa820b90db886dd0374838b8090416b608028dc74372a36dc1b7c0db606f716cd82e825d882edc85f409d3040142e825d752ec404ea4274a13240bec082e459721b710dba1c4a0c3806f64bab21b741c7e309a0ba090db05dfa13a921421c661aee058d0b9b0401437aa1bd91bdc8db7036e836f81b6c06fc0372820b908a404c92d9505e2197d040142e8219252e54082e46db236dc0dea07220723813a909d290db4264013280bea119f43232329c633419211b4e4e72173e8d77435e219b819be0d7f06b301765182e1616122c864942290132409d486f64b8fa1b740a540a57037e04f68200a1bd51bdc8db706df036d80dd406e52dbb06de4370a36f80dc45bf21b6e0e27038b016802d541615254e1af2087a1f3a08028438021e821d80f8407dc07df01d00105c8db6436f21b851b6e0dbe03710391c0e520e372ded105d42d8835fd24222e7a0ba0864948cfa442418de06360647a2efd18be19620ba08649438b01c641c9e0b5745dfa44240c6c04ca032c213a918be0def4647a1b80393420b9261c0452119d040142e8219250c4c0c4e03cf219191c8e872646db81b801b6c0def0972882e8417213305dfc13e1153c233a087a3afe0e322efe1b6e391e261c233a0914864842de816f8ad0c339c344c1b7437e415100a8014520cb819420fba859e2c63064842e6a170c0b1a05854359235991ace866e066f819c81a1c0da7036281b682ce419420914864846870369c0ca085bd02e6a170c0b1a049642c1a12881ace8cbe433906da85cfa19210c2c0c2f030e817650ca08bc602de858686870369c092c865042e1816f42e6c1229173e864842e181634092c86884344a19c419ce06c106d7017650ca08bc602de85838306865086d3a1b550cdc0671033e819c02aee231a0a6013ca091484964b1b014c42ca42e7a0800848a45cfa19210cda0d0e035801ad01b4e040e42be858f9109c059046cba17080b860cdf030b058d80ca08496436c017650a620c1603168cbe85cfa1874197c8c7602f10bff82002122908b0045a295b0648461782c7c0ca08b7e0b9b067d4340219b819ce0da7036702e7d0c908621430b030bcac941229173c84a10913048a4324234381b4e1392092d148a0ace222382c3a8550025a01154261a079c43f325438b0dc19b50ce08ce64337019c419ce0d96036a81b08964412d02c34584616be56a6261c93d028ef067d467fa19b80ce406be05af85278b06c578c2bc8160c022a879c8afe0b9e8245211502ba815fa43c8251940a4012a94a4f035fd0d82866e033881a0c0d101535092d0b770ac605ce8afb81e4108a85752173e86484290051d10cdc069106a703658138e89c64310a17980be4060e0278017650a9286c14667156585af9574822a811500f3895d403c8256750cda86704673219b80ce20ce706cb01b540d84517a0a06130d0ae487e682b6082e86bba1af90cdc067206bf8369c0d9a559e0802848a448b22d7c2b528d77435e21af90cdc0cdf0339034381afe0da7068b01b3425908bef0ad601259129c049e4947a1ba91b6e0dc7037a811a9085a13a60b780a5f023a04a4824521921293c0b9e42e722ddc0b8605c2024b219410d128ce71b5d125508010400425a055852b0e8b5f0aba0140cab344024360c30b80c3005d9460b06508344a170819ce0dae0ca1048a4324234381b4e149b092d040045af855d02afa08d64977a211c081c88660a8207908a7884c39162c86ea46db8e1e8849930e8200210c810bc103a091486484336a19c10cdc067106bb81a200daa149e05cf217392938125a20ba4b2224aa1e420ce206d50ca10b77033306508200a1229122c85c90a6c01629162c8ac702dd0550c28b68d77433703438092c893e02e0238bd0e308db7036e836d80dd406e404172127929e2045e119f0496423a04898a8a01e712a48145b46bba1af50cdc0671033681a140a04152503c8254bc08008b5f0244a122108ec08f7081d0606051f81ec9099009ee427521bf10dba1bda15ec94fb0b2905202a41051c0a8e01e4128b68d774337035fc255252aa0a440f774a2da2d7c08f806bd4244219c4342c54310aa0130d03f32170c0b9a9465029287908a7d054100f20946505cf216b82a048bef28eb05030986947782e6a17040b8607e642b482c9915ec92940e2314e645f7853c429ea05200f210503046b253ac0a3c3dde0b92096e0987217010dd48db71c5f06e54977a36f8136c0dee09d3052003c82140c261a07e642e1817351aee86be4337019c81afe0da7036692c8870f2387d1b6e06dd037501b90261c08d642810140c1e9e879c43c825194298694c54337035fc255252e60d0605202971048a4a5e24aa50d82867103440527824b44b851b2c866e02901474824522d7c091084a90b9d04014275213a5132c09b6105d0549450f8504824b2223c207416f025242e7d0d7a86be4338819c81a4c06cd04e32271d0c4285f202f305d985af816f05cf42ddc0b8819420d00523a0800848a46bfa1b050d84866e03388339c0cfa0688067302319118e84480225129f8200a10f40872087703c8220b909680db6436e236dc0dba06f206fb838780e24145803ce2519428ba07e6430c8f4f897201001173e866d06bf8369c259086cc433883498138e89c6426001304081c89af0bb30d77435f219b80ce40d7f06d381b3425524b22268e8464058b216e816be2e7a08aa050204f7227bd14cc1346080289164597816600b32059a059b01f990fc487dd49e804c382870079c422a81408261a8439043b84bbc105c846946db222fc1b6e049e46fb92978a14a10b8087a0790425a01480187c134242600271d1a4e8672034302d7c08ec122608008b9f4986a140c1e9e87904a07a1518151e12d5468721a210cdc06710348834b80d8212a909e12130009c289c7426a810600bb2860c09e9040149f984bbc0a400c3e09d9a20bc0980082e46db21b711b6e06dd070f01c4827f808cf42caa2e38947c4fe810cc271e0d22869243370337c1afe0da703619346848b2211c117c0ad602ca21c451b6e0dc70467a1150093c894e0290030f809149391426002198138e869146932349d0cdc0671033901a041a1c06a803430125914be08e602a4a121914de23fa080286ea46eb2375d1b6e06dd06df038780e2406de0973820b9117c0ad60b290b9f44b30259c151e12d54808a34390d1084d40337019c40d2206c10270a1304837c1001122c8648429004dc5272212ef09cda22fc093c893e042f810392022866d4338214e80cdc067106a701b540a928530030c06508200a233d114c128f441721b710dba071205c7059585bf0650820021229122c86484423822f815ac040e42ca219b50ce087114337019c41b6e0d2e06a701a200daa0dc70467a223808a8049e44a70125914be0549453b019410c1c04fa13cf04004200a2459173e864849a181039108e04d40977827190d22869243370337c1afe0da7033c834bc0d86134e041722298119e88bf024f2187825920618049f017650ca0889e0260814c027a436d90db88db7036e838780e24134602b4859485cfa192108ca4c5e265e2e7e0802842e021e810e410ee07904417214801b6c86dc46db81b741c3c071207a7a1001173e93250207219b519cc866e067381a440d8409c744e32130409aa1766173e8648426a027190d22869243370337c1afe0da70361815a40b28846402c5218782592061802ae017650ca084c1031685e889808916848b24bfd117c0ad602ca21c450e248db7036e8371c1bac1028425b025b824f41005122c92ef0814212d812dc128f024f21ba91bae8db706df038780dbc058a4563882e8200a371d0dc88db7036e836d81c3e082e4563822982c541324275419b81e9e8d960310a18300c1c0b9f4324230b80c3005d9432821b050ce21b560b7a2e7a0914896604b38496868721a210d12866e03388339c1b2c06c106d712c886170f4f85cfa19210c42860c0307017650c2a19420bb286160b8b06711a4d052d04bf815251a9c86a84337019c41afe0d26095484e1831f24a64366413f87a7c19b86a7442e86a74170c24b419b819be069406978275c278c2e7d0bf449c219be359a1aee86bc43370337c0d600d6602bf0585824b222b8207448446bfc35dd23ea1afa14ce129a0ce21b4a0ce21af60a6a27be0a0613aa15ee8db70e151107207506e14371038dc81d410052044245a0cda103a18dc196208008b9f44d7013580bb2840e43612339c673436f80e5244260ba086e1493e01b881c6e2efe0c928db6436f2467d1b6e0dbe06370391c0e520658462f8c8f8849849e82fe05d988808692848b219250b9204a5024f211e90b80853d029a032fc2aa435fc2ecc19b86cb42cfc2d24167808aa235a080084b402a4a35390d50866e0338819b41a4c09c6442f82198207410050ba090920911248b4147e0f5649188407009d4906d037aa1bd91bde8db7036e81b801b6c0719072781c040e4c0bbf48de01478105c87b44884818c40f4086444878a28b80842143a2456899706db8371c8e1417410bb446621b6c11984200a1330132e082e47ab226d80a3a1ed20ba091f108dc8480512fc121046e3a1b951b6e0dbe038c8393c0e4a0bbf4884817b00b64323e0cdc35de20da11bc086d81e55096810a042a4a30781a9e87c3466f816781a5e08d6444704f1880e040c420da11a642cf01674096807c343e2a15251a9c86a94337019c81afe06cd212305e008f50407009d486f546db836d88dec10050ba0897e08eaa371d0dca8db706df036d80e320e1705dfa13700bec082e4264821180f2a8579430602cbc850410050ba0906d08e1213700bea07a04878a1088105c8db6436f236dc1b7c0e470394844240b64323a2128353a0ba08bbf471ba1b880dc211ba234d106002352167482fc1001173e8bde04db817650f4087b443602337c19ee069a0350118784cb82658177e84dc105d06a94310a19c8366c100508d488d64216820b908a411040f2b0db6436f236dc1b7c0e47039484424647410050ba0851e051f81ed11eac89b604db82efd0e328e3746db81b880dea06e10275226584174186409f88511442788b788848c8f84172114424f42e7d0f82859a025a016c0212407a048b6a17e417ee05d946bfa1b010cdc0cdf06bb81ae80b9c86190b8b040142e8245040a92851e051f81ed11eac915703caa44b9099009a604db026dc206210fd44172178008a40bbf486710f1820022e7d228e1148433701ab4185c05d9487ea1b0119be0690026ca10c010ae2b9e21702e7e0c180621485023659098c066e2195040045cfa35390d5086a94337019c40ce4066d06bf835780d9a06214617017650bca057442180219c207424590a3c0a3f03da23d5909900a66027321bd50dec8dee46db81b741b7c06ea037c8393c0df80e0f02768442409ec85544453814f424f444242aa42e7d1a9c8d4f43370337c1afe0679069781765113c060c13cf064943361105880e8e36888006ba866b865884470229821a6424219be34be19be1b02132c099721af0b9f4617018640bb2840046bfa1b010cdc0cdf0356833dc0d34428e119c88d6422b013f10d32869a43370337c1b2c06c00310a41d082f424591b8e86e446db81b740dd406fc024f214d427b42dd85cf410050ba084c90265020b9177e86e143710e3783e1a365d183c0cdf069789e786e3a36dc38cc100844f41b9446b41001173e866d06bf81039185c05d9430601885214086cc45e7819c41abc05724427057483370d7f866f869e86bf906f8278a13c9183c227a106e227a080085d0427f0186409f888b7430e8213c09e40795426501320177e8f5644db842883da4426c27e41474288c36dc37ac13c90c428d2f466f8d9782f2063e845ba10a408482b9e093c84ed437621b806fb419b869fc36dc375413f83d04418c5cfc1148114c079543e1a27f881bc18643d0413705dfc17410c0a0602177f040046bfa1b090cdc0ce7069701ab41b1c0d960673015d10c42840e441f815780ac0041d02788c1f85cfa16700f8687a0460b830b82ecc167081442cbc0b30059903e2a40a03e1c2e7d0ae88ae7455f017c42ecc18850c2c0c170bb308be03d0218643e2c2e7d0bf00bf60bb3048a432422d9c0b681736173e8621482921794828c2d782ba417650be20b5e15cf048a432423278193e125a09148fb703e0849682e8217a42684235920782bde122c88d642352115008bc127a08d48af64372a36f870bc17410c060600177f0599060f062182cf02b1857bc18100c022efe0ba08db64370a36dc0dc406f5071b813a90c082efe08028916423522359117c08bf045301150105c849e436f236f86ebc17411b8e86e546db836f80e320dee02752139917cc0605177f0400424521f200faa07e80207212590ce086710d11048a43ca83cd824b410010914866d0687010390fa4125a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16615 20710 == neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16615 20710 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 65, 85, 86, 97, 106, 111, 113, 128, 145, 152, 174, 193, 212, 215, 249] := by
    by_contra hno
    have : (neg 12 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b12 b32 b42 b43 b48 b53 b55 b56 b64 b72 b76 b87 b96 b106 b107 b124
