import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9866141827)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719709601923)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 118482109776551452418818180) (leaf 1138699))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 24740957888517) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25840603766799)))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044590043146) (.fork (leaf 81605370723245044522893318) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198828687)))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 88520417992841))))) (.fork (.fork (.fork (leaf 114908697043081) (leaf 120900256599719085723467916)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945346057)))))) (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929289)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))) (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 100617059360903) (leaf 127005875364007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104984289417))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59927477723149)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (leaf 33538661720085)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 99517816152213) (leaf 134702859460773)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680295)) (.fork (leaf 34638307680279) (leaf 30239992635415))) (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 135801968418967)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 125908377247941)))) (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 48933166964805) (leaf 99135754527527676485877828))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 131405532684431) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 102158438020456222074355730)) (.fork (leaf 1744981) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 134704470319253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018385) (.fork (leaf 53332690018337) (leaf 53332555800657)))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007331) (.fork (leaf 16309313731) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (leaf 136904835915945))) (.fork (.fork (leaf 136904835899561) (leaf 147497805479605312215908520)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 2023543)) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300009) (leaf 141303956283625)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))) (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (leaf 4292893))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4292927)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4276549) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))) (.fork (.fork (leaf 4325725) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4325727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (leaf 4309357)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4309359)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4276599) (leaf 4227449)) (.fork (leaf 4276601) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424073) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4424089) (leaf 4456857)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (leaf 4506027))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4440523) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4538831) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4538839) (leaf 4424157))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424165))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4555257) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))))) (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 109962840309806)))) (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 16308944950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (leaf 1597627))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 37850546188) (leaf 38924746820))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39058980934) (leaf 39193231434)) (.fork (leaf 39327498320) (.fork (leaf 39864483934) (leaf 40133034092)))) (.fork (.fork (leaf 40401535092) (leaf 40535769206)) (.fork (leaf 5046837) (.fork (leaf 5128809) (leaf 5210739))))) (.fork (.fork (.fork (leaf 5292669) (leaf 5374599)) (.fork (leaf 5456529) (.fork (leaf 5538459) (leaf 5620389)))) (.fork (.fork (leaf 5702319) (leaf 46847615557)) (.fork (leaf 5784249) (.fork (leaf 47518786119) (leaf 5800635)))))) (.fork (.fork (.fork (.fork (leaf 5866179) (leaf 48189956681)) (.fork (leaf 5882565) (.fork (leaf 48861127243) (leaf 48995361355)))) (.fork (.fork (leaf 6046425) (leaf 6062811)) (.fork (leaf 6128355) (.fork (leaf 6144741) (leaf 6210285))))) (.fork (.fork (.fork (leaf 6226671) (leaf 51680043603)) (.fork (leaf 51814277715) (.fork (leaf 6390531) (leaf 6406917)))) (.fork (.fork (leaf 53156618839) (leaf 6488847)) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x28fd14aad14ec0e8e076301e240f8407c807cb12d45a5568a76074701e241e2c07c303e403e5892d48b2e0f8b529f4261039d80e780f2603ca947e896c484bc07732110496ba1e020802d28f42090110c1cde0e77074783a580ea2075428fd010c80e9a8b2e24b50d5725aa52ee00ba086466926a2ebc0bb0061e061f818800c9a064e075303b780ee007dd28fd01190a4ae84ba04bb012f0156c0abe08de21df90cfa867e467f21994199c0668033c034dc199e043226c18886d0882217b47d721b890dca93cb05970d4b91b8c06e605a781ca40e580de703988524c21f41f9f689d0f7ea89b81f690b2c2a1845fb010c89b06b58d44e30ea847d7548c4a3f4524342ca81658165c0b2f03b481f58a0b01f5295084f81291d81f540e9807c403b412b9a7e9c10010ba0840e0262013140e740eaf03ac81e200f21294e091a52214235039b80eb20ec7076701db4a3f4522645970769a4b5010c8088207695b070eb78647231d80a74520d432903a9c1dbe079403e501f480fb851fa0232148450b2c51371f6d496a2907011043d0d22a07d7c1190098251fe42d881d400ed8079107c783e78a3f43886690022cb83eb525a891501f5aa3e44b524597147e5157f2d6e44100441039e81e681e7c496a289bd0ae82e8227180a14513644bb025dc156c055d055f087f4a3c685d903a481f000f9d2f5e080085d068b494761098804c5039d03abc0f1004e44f4d11bc8200224b90ba2d19c4222011180942074c4597113e9169e1f9f5ec381d09901c0e7e450f010c810fc217b56f981b891b8e86e54374237180dc806e60374837780dec0e2703948395c0e580e67037d01c841bce07312216043e80e9cd13a03a23468c2b82074064d432d95176c08f6054bba1b868b21a310cca06680362836d80da4e802a32a859502cb02cb80f8807d4661fcc3b84972191992b6853d029f01d880c9407c4627d32bc4169e1f9f5ec381ec1a2fcc70c44cb8469921a684390304027393b5f45ae0f8cc47528b5a33381a2e043210bda139962be06e244d781ee11b8c063a14e78d49d0e52072c02b2513a836a818a0b33417410c8c8c9e074f83b5c0f2007d54597113e9169e1f9f5ec381ed50864217b437121b950dd08dc6037301ba41c4e072903960399c1bce07310727043e8a27407bd689b8c57d0fb08d166250111d40cca0f4e468f01b14143c04e902ed217b4227649a80f59092f5d44812264b9c166282c544b51d3e079003e701f55999c8b2e02ac82ade27e5340ca2388a5e02981448d0f9887b243dd22cb879c32996a242503a9ff1074c43a221d09165c3ce190cf0400449721745191cd0df440b81110088a04460447012840934049d03a633f1443fa0b2e2433a10c810fc217b45a781b891b8e86e5437427e7d7b0e0dc6037201b980dd2074246ef01bd80e080e2703960399c0e420de7038101cc41c9c3d76087d039f98858074e5e9d89a31196e0ca74316815300c8485f602f0326a00bd005ea4b1550d203e201f300ed0217b686b216540b2c4d810fa948575d10a2d3c17ec4ac20ba08b2e030092995169e50ca43b281758f7a543210ec4d4960800892e4219021f842f6b55c43712371d0dca86e8446b011b07b000dc6037201b980dd24b3f43ae237780dec072c073381c840e620e4e8859092e65a922cb8a0d40441075b03bfc0e7a079a079f01e791e6e48a34219021f80878217b45a781b891b8e86e546e72df381b8c06e403730373c8d863d8706ef01bd81cae071106f381c300f30cb642838942040ac0854d26922aa4c095446c40f33092e4497a17450a84054402a1812911e5c84b2050f055ad095284b005bf0e86d176c4f820d4486a54332819a40d8a0db606d33a0085971419d08821cf6995e4d032259141850eca496f1e6f29292543a2d3c42f69f9f43712371d0dcacfec1b9d058927e4214b4157c0559055b941011d3e0ed703c801f381f6e07dc03eaa2cb82112a38c03603171d0cca0b4f03320d5a4452c3cfaa06487c003e481f28a0744f810f89048d0260912c90f888530059712979a0421ec20ba0d02042ec81d240eca07d103e9125bc1e6e8532029801de50f6484c103e622cb890c28b4f7b0f0400680a220581d4c0ea727d8212340e988b2e26adb2d0d169f1816a0244d039ff9061e2807a12366c241df90a640a5f029881e811efc8f6e450f8877d0dc486e546e301b980dec0de708e7818c052b888ae96994ff84246814c89f032f4a9fc04fd34260933fc42f6844103712371d0dca8dce43d087e7d1b8c06e403730373c7b0e497b46ef01cb00e220731038602439beb4271814bc0530021913f4d09824fd425a1a2cb81eee8f6747d7bce285a7cfd2a7c08ef690bda1b891b8c072903960ceac9f94bd846ab90f775e708f67a661831d89b133f06143c050d073f31fd03a053e250ad80ace02b48473d0de48de7437aa37180dcc06e903960399c0e4c0e6627d7a3a989f021d320ba0cfa6459713e0554308baf076f01df9525aea860ba28c8e43ea83bd91f5c07c403c681da00f980faf1b302271808643a5802d713e281ececb8107bbb3e30194e862d0322a19094b3605f60bc10c6f146d3a9783184b1ea6c613e040faa0ef643a601f100f1a07689f010b2e94f9092e657322cb80f980faf1b30227189ea48a6f029b0f1d11ece8f7745ff845910d8a86c646c72363d0d90c78b240581994199c06680334833580cda067a0340834580d3006a2036a034dc19fc0d2f0335049384a0c04a44473096ed0a88241913b92e148219016b86f9c4e4042d502e5c9ca44efc445793cf01eaeceed64c1216f41bacbe0946e30331818dc05c4030a82ab8f73c1745191c84fa278c8ecd09e528dd65d51af8251b8c06500663031b80b8807241d798cced3dce8c5e219504014497a6f1977b0042c02308b84d0952883f08e6213d50c1c054209bd2ea50539e3dde0802892f4252816f8152e4f070de3210b05c26883e041f812c50dec86f846e30373c0e0007067041040142e8a375d7546cda94372020fc0bd40dee037e0c9e84d7424bd0f4cceb9425913b60095288ae02df13bb59608473707b3a3ddd0c60063a66a305d147aba4b846aba8dd646eba1bb175468dc6037201b981c6c0724072f81c680e5c10fa143c8178115ee05e80b2505d1464721bc91bcc8de7437aa37180dc806e6037481cb01cce0e3703930399821f43a4054e783ddd9702473707b3a4b840c60287903212178118dc05e80653a2a5971ec1005125ece604255015189d3e8dd646e301bc80df206fd0380038380952cba804eb011840b8a0f7765c091cdc1eae85561d7caeeb508611bc20802ce8f02b031efc0d4486a347aba1994199c355d434101128083c095f5709a108e36541005125e854d2736811a5083c2e134216810b89ce60f57673d012a50b8a46f0437d237d90dc80dcf038081c2673a437990de886e406e78383c0e0609d64d1b4b04239b83d9d1eee8630031d341c8497a4b8508c24b04239b8154409528f6747bbb1ebd539e0630032a47918200240a50cfa8cfe4332819a01a2c0ccf04e721399099804cd040f21370f81424bd15ae0a1e028681e991eaec781239b83d9d1eee8630031d019090e588dc6037901be497512cee125cc70043340337819fc06830348034980d2a0d3e035081a901aee0d7e036101b480db84dc026eb8129109544e25450f014340f4c8f5765a74b398200a24bd9bdc07a665a7015181ececb3902b0218c01eae92e10275015349c00355d46eb21bb57546b33b6590037181b9e0c7e037901be40dfa070007070397c0e2c056d4254a2758152c3af9658fbbad8200210050c8c844a020f0279909e0ae1343050133008460c9f440f219800cc885cd4332819e920cc100509d808af26f306f199b20842c041fae138647237590ddabe0946e30373c0ca00cc603790397c0e6c3af3038b12d2c8df615b6125c84b2024c12e38124e867a433e219940cd20664036281a3426fa84e644cb12e481eae84ea028692e740f4c88af26d4c982849731e2c760609ce427322658971407a6427492e08143c08af26ce212c89b5249824de332e4908b40664499081994971b1c961bac8dd74376ac56d21e48dc603720373c09e80700072f81c140e2cf736125c84a4515d812a80b723b342392a257d4ade0542061b2181827ccef609304bb3a63b6c6fb830f03a9874b2ea66091a04c1029d136051d4c3a9947d72180510dc1001125ccd5a440b0205c094204a2075381268093a074c45971356d43fa4a654219021f842f68b4f03712371d0dca86e846e301b900dcc06e91ec3837780dec072c073381c840e620e4e03a1310b0620639fa8ddd30ca999c092e6682227189a064d4d43b101f00126c049e03e2287f4165cd4960ba0cd4443b2817580f988b2e0300810c831fe63b20864087e021e085ed0dc486e546e301b981bac06f606fb81c100e52072c06f381c089a2c33ab1be7134b1165c355c65d78f6003ae41da09a1c4d2002b0215349a464d0642550e87dd15c12c80aa0113e752b4d142683212c862d6cd1a4ae8b36387b3a150c0f4c8a1e6acf0b4f261f4b438497a12a80a8c04a943d3211865d841a890d4886650334019900d8a068c08b24bc9849732fe025253409903d2bc289644cf845a7ccfda5e922cba3774110442ca8f37075b02cba435c10c808822165421e085ed1e6e0eb603d082cb80dc48dc74372a373970ceb7ce08dc8e7b092e20dc6037201b981b9e04ec06eb037780df406fe070781c440e04070c1ec392d9013ac079865d28150c1e5e8560637b0153455261e66125c864642d902d981dae079003e701f55165c05ce4e044caf8323212e812ec0977025e02ad80aba4c85464f03a7c1dae079003e703edc0fb8077c429d01f55165c4cae02208f3e82e82271843fa486745a78f61c0864087e021e085ed0f6a86e246e3a1b950dd08dc6037201b980dd20dd606ef01bd80e580e67037d01bf81c1e0721038101cc41c9c442c04eb03d39974a0997238d81eb1139c868c43343d10849721919989c853e03c401f000f9207ca0777a17410a74225d03e221e69165c21fd2433a2d3c7b0e07b04219021f80878217b43712371d0dca86e846e301b900dcc06e906eb037780dec072c073381be80dfc0e0f039081c080e620e4e2216027581e8ecba504cb81ea921a689ce489d8182021b0345a0ba0cc3b45a7930fd175e05d8075303b78205a8cfe43340333c1f5c8b2e1aa7a21b85afcc3d8597211da54222cb9093d3044986e4a8445970ef6829d130b898644be845fb4bf0875381cf5520a13f097d5040044972271898248816040b81110088c0ea703a622cb87b0e07426407039f910fc043c10bda1b890dca8dc60373037580dec0df703820379c0e052ebe43fb2fa20ba0864645d7817600c3c0ea6076f01754192c077e4816a19f919fc8cce033403678199e053a07d722cb84436a1fd0e30058d47b0e3dba0cfa8cfe50fe819940cd00d1606678363a5e4c87f495dc4bea1104125a9165d2f4a1d4e1f9f0e71040065f1a103092d48b2e0ed1092e42e8212910cfa8cfe4332819a01a2c0ccf06c712f590bb2496c92d54bd11104125a9165c85961f5f2312080085d065e621310098a139292d48b2e077b210c80878217b4273227390dc489af25c9037181eae92e106eb01434436436df5aaea155889f41d281e2e07c107cf83e9897628abf967b4b5b967b0a1e378d092f450f022bc378cb567423092d30254c171408c209175945355d428681188227c85c502ab11bc1122eee96125c84a465c70249d0cf4867c4332819a40d1a4b8b454747c482002174109b204da8e133b5b125d067a025a092789233b4b82e831f00099a47d002ed215810be409de186d473e080104005dda8c57d1a2c8d17434621a350cca0cce0334019a40cc80d1e069b036d80d2406a4033e0f26c78bec74b02408158109228474028a02079136c14968de624be0a24a1b1144d0e7603ac01e3096ae3ac00f01078e4300bb538507814200a12050a96a7078e45970110653e4e23a53e410ca51341f5a46241f1595d88b2e92ff4b040275474a82df327a851391db479c00f5747bba2ab80c2a0c6f71374a6503a681d300ed1225e0ed4c8037b5107cd459748b88254a16f99a2424b98e008668067f034980d4806d2036e036fc8e5847bf42a8015448f5e84a445bb818280cb2b53963b931b550d8a84cd033281b5062b418e999dc10c237cc17450c2c056c05670473d8ffe86f246f3a1bd51b8c06e6037481c340e52072c07338385c1ccc064242fb018150bd405e813b1ab8f518de289a0a863adb638d815448f5e860a23b921b410da286d24332833380cd00664068f01a580d240699034647228597497c839d01e22422414e40a743b9e0ef087c5657421429c41c10c86ab8e20e091a4acd428512b810f843a9b0f8b4a7c03e6120017430916445a782fd80d908cd603350493891700c8e6568219480eaa87da0ed2074d03eb255ca55c12b0d0adc0e96076701e300f840f9e03e912ad479bc1f1495688b4f03cea14e40f1c07cd13a4a2fd8139e4ab174314a7c45ab81f0a559525ae54ad2abd91212256912122760a100509933d074c049732a41138c050a245c12a549534849c03ab214c87bca867a467ba19940cd006bd036281b080da4116475494800039c83bf81d5c077d90af0e9603b283b381f3c07d290cd4a8a42b703a581d9c0f9e03e93a65a54421da2448522e254343ada435c1d340ed121e609780abf039c01de80ee40eef03be03b9a4b55292494a44a6d2538929281dce8f37077f83ad80e7a079a911304c2073b01e280f1928d60a144a654261039d80eb0078a03c612000773529790adc0e96076701f001f3c07d290c3040042e83219d098804c5039d039dc1d5e075903c403c5c0f2325f616ae073803ab01de41dcc4a4a0773a1429e32c271a522c1e400f9c225724bf077c850f928b894808ec707c7c6fa8200328e1102c08172376214200a12043294194844251aa15ba515518798dd885fc05ff015789120a1560ead0b57039c83bf80ef521da1d2c0ece07cf01f4949552679165c4a172506213081cec075803c501e300f24079503c03224108820b571dcd0a76074703b180f1207c203e403e581e6cc890422082d5c3bc52751087a087f0220927cc94088fa603eec9eaa4fda15b80e940766078b81f041f3e077a45abc881a4f5216c40ea0076c03c883e3c1f3c49e00efb04430737839dc1d1e0e9603a881d500e728b57912149dd24efa11a81cdc0759076383b380eda0770075722d5e43f41005905210560c3c0ea7076f81e500f9407d203ee03bf916af21f6191c879c079b83bfc0f420eb6039e83cf81e5e8f2e439f01e801d6e0f3f03cd12181169e0b570773a14e809821f9f50bdab7cc0dc48dc74372a37180dc806e6071381cb01cce0e0f06f381cc421f449a8431c019090c5a0ca74557074ca37e424bd0ba285e049f0231780bd0054c065b215b516fc438a1f5c079d4200a1f34087a087f03b481e380e9807d503e281d341f5e07c403eb01da00f4c878d020aa1b890dca8dc60373037581bce11cf24c111bd243cc165825c21bc60fa93a9b8ddf0b578c3d0794906b05a890cf092f43cc214b80f32863a02448a73c61a804a9447b33ce82d40d572376525ac92d8496a90cd0b2e0f993a640f990400425d025d812ee04bc025e82ad80aba0abe24ada1d94080c040903bca10c8839424bd191cc8ce44e3124f492408a7f02a083b182378867d467f21a018fec06650334033580f4886d006c701b74143c11641e9284b6d70640f8e430803d5908c4cc26125e8c8e45b3816d80ed811bc433ea33f90d00c7f60332819a019ac0f4f4368036380dba0a1e08b20f4940c3ab83203eca18180f5a859804578164539a886ca922a8755076f81dc41dfc91bc467f219a01b1c11641e92b7cda486046f10cfa8cfe4332819a01a2c06d006c737ae8200224b908d408d60236039bc08080756463b014e80ed0a1fd2433a16a0169e0b961ec383af90864087e10bdac40c0dc48dc74372a1ba10eb88dc6037201b980dd22df306ef01bd80e580e67039081cc491c8442c0ed50646646ba1b410da2b1c00332833381abe0db6033702c3c193e84517a77061d49890182491a086650362836d9d0041a600da911c69198a2111d6d11bc467f219a01b1c48c6614f0f36a31d1230d0b2ca4a43ced1bb128c80b4f1e92922ec0e720eae077f42739c45811040e7cdf360adc07662455212f0157c11bc433ea33f90cca0668068b01b401b1c37ae8b1948a743e6a10c9b0750da00ef4ba185bce07cda37601cf80f42079c075b83cfe42bd22641e6c84321aae07c584e311bb03e2c1da40f9b21e2086448921d5f878084e311bb03c7414289114878043c72110491123b9a90e122226f39187a086448742440921f90e72b73b6438874d83bd21f356b11187a90d6c8775b9da18608c3c076907d7c868877f03ab80efaa4aa0ef0b73b43e2a186230f41234711c458c1c41811040f420eb7079fc86083eb48668300c61e9495121811e6e850a03e632148323521658c3c8bf61bce018041dce8b5f3f3f48574285079d821901e756a26c800108eb7ce9d330dd011aae86ad4332819a01b6c06c2036902e79173e861d430e232f8949410010ba0840e026101310098a0e77075781d640f120f1703c881e50906a850a9055482b45a7920bc1dfe84321be73513a41601dc916ae1e360a710f8e9042292a1dff06e24374237180dd2072c072704fc00b5c4dc2138c050a240ea2cb83c6d20440ee4c8134296829780a600f0e43c2a130416be5256900286010f1b053202190d9c1b3b4150c132e47fd09e106c546c7219940cd00691035101a400db8f26e0d80c7c570572ca409c93aa97431056c1a8f91cf8348a1a490cca0cce0362836d80da2476219fcb7a82373064663f4a1b150d8c8d8e4332833380cd00691034a01b72390c191922c847db42ac015448fba860a03040327d35aa8db7488ac70584f3243463b9417418dfe05da6381a1a450d2486650667036d80d4606d18f0d05aa1aa611c010cd00cfe0350835f80db8470b239eb1c7e38f4435c8b241828429889e64266045282993b3782e821581224886a24351a1a910d4a84da0332833380cd00669036281a480d180da68e1b0646464fa36d90db886650334034580d2206d006c70f4548ee4864642ac815400aa20c9f4d6aa36d91b6e84da0332833381a2c0670034a0139109cc84ed1d25c705864721bc90dea8dc6037481cb23c4416a80d90baa58da70e66087d46c582e8219190ac0c6ff05473cea84972150c132e471b1d568eb6d0aa0055123b891dc90c1425cd44730124052dc129279fe30da0da4ba3a4334021bcbc041001125c8646427491d680ac0855002a881291193e88e605bb91c2112be867c4453219a410de041a776d092e4323215140a880c9f425224c8d0b8409661d38aec0c08ec3b4b6380aed6092742a79e2fc19190a8609971e4d84f110ac0a14c027831cf4193ea00a033005cd820d08a68497219198e1605cd4330025b8553424b97528854e026c02a380a8c3cf71e73212910cca048175ef092e432322a380a8c0c9f425221709d4351c790b9a915822c9054375cf13231d2a8c9f854f9d0e825e11c0122a617360d8a8d8e46c7a1b210cca06680334833581a2c0691034c01a401a5e066a75cf3d150bb51f311e8f092e5e91064693b205da82002257d78d012520c2404da13fd04cd030404f2825e09268667b529826d01848229cf39a3de617460a923d9e0f831aea191c8ca75d79958b82a705431d26c2d3d14b412a5743e05c502ab1ee885abc6ec85a7884758c3c8bf602fe02ff828c886c54363236390cca0cce0334019e80d0c069103510355c0d7406c00368019e00d5406be067f469682b0227dc278c1b151b1c86c84332819a019ac067a067f019a900241001125c8664033e8eae840f444d4320c2a78252419f519fc86804332819a019ac06d006c701b75d00424b90c8c8a76074781e200f1407c003e481f28093c064c1a90814e48d4c8bf603e231879169e0b570a078eef83e231a81169e0b57095804e4c777d187928c886c5436321994199c06c0035f010c84442440e125cc68e44bb025dc09784675510808844252424b9173e8b9e632ca16e416de05b810a5a6b550b844675634021d280ecc1292125cc67902522110c1cdc07500753c6728235039bc0ed80edf8ce5092e439e83ad825241001125c84321be7319a0094888d6046b8124816be1d5a0800892e420501110088c040304070884174c00aff02688161109e08b36055b8494a31a11898125c892f6329a1266326419190b788c8f0497224bd0b86849c1bce016b88c8684a803a401d900f860f97112e0f36a2c6118dc8c7e87557557463b439e03c9844b81e028c72c2981e7f4636231aaf7f875bd0a8839f47e7e139c1001125c8b7602dd07eb835aa8c3742e1016288c4c04a4440782bfc0864161208860e6e073b03a380e94075007538de6c39ec1001125cc4fa429681578157c0559055b9171d08140443022201118094204a20737039d81d1c074a03a803a9c0806080e024d01276300414c80a60073843a121305ec3c10c88bf845f9488c45fba258839f98bad0e068bb886d04368a1b491b4c86650667019a00cd20cef06a781ab40d860b0e45cfa2bd9166c45de039c2884016be04c1039ea29780a6007444a4a8742852f81215c27419190c3a861c62e6b16753fe716a60a640a5e029801ce10e88874250bda16c00982f54a0c8cc5aa465702e7d0d8490d9810f040044973166908d408d6046b824fc09400e6f03ac03b180ecc076c076f81010093845b003ab316cc0865169e0da48668067bbda9a2d5a29780a6007605e868ebea2d40eb69f3cbe8e86570b9f82d8140f82e8219190c3a861c4fdc904ec8b3a85d2151d84c4e0a241741544cc0ef405905d06294116352112b532436121b0d0cd006690356836980c3885f171cb04328b1743680ef5457522c2903d170560b9f62820b9e8497217410c8c8936024f019280c98456d030ea18718ac6c55b535ea19941aae06c029bd092e432331551126c049e0325019308ace86d046d3219940cd206bd0361910382e8218712034455b05cf21b010d848665033401b140d5a202c0bb514b043328355c0d7406c005cfaae5c2de4191924ec1fdf090c82e7d173cc549030eaada9195c2aa36a33040042e8219190da086d1436927f9c0cca0cce03340337c1a3c0d2703628dc8c0d240d4f03568176984e485864587217c40be80afe020e820d813ce84f04657013a96f14045c0a01092e42e82191908642a3b084482e7d173cc50f4304112c50c3a853e036821b450da49fd10332833380cd03723033701a480d5a4501161d092e42e8219198a08849e03260962c0c3a8bc70587252c46abce0d489fa866559430bce02bc0279d095c114a6e4703d214bc05307a19092e42e82191918ec44c742d902d981d3e0ed703248325c0b9886c04360a1b090d8686650667019a00cd20664036281b381b2e0cf703568369889988508028481428157e0f3e6269a1748086405d0458722f1def4c17410bb484320220816190ef885f16b2105d0430e210c80b0caa3b2121092e43233119d14ec0a77029e014f80e8c0e8f03b103b1c0f1407c107c781f28126c049e224fa1424890644aa112e879a82e8218200c3a90d3436922f380cd0966a0ba0c47402190f4a10ba0c469030e217c40be444700b0d1f6b203505d047a3b11dc89060eef429d02d7c281e079a4e04111d0890ac4750fb5817690c3a861c42f8817c888e0058342c32162838c085cc5eed066683e321668f98c12f00ac086a24352219940cd00664067b81ab4526604945efe892782850a4a83cd47dac98941b217bbe8cd66a5106280a310d5746af2199419ac066403470718027341b416a4476ba0ba0c24d4507814200a12050a050b02afc0ab4055c21f6217480bc24454474703b181e6c844121fd8778a20f81cf41d6c079c03d081cf81e7e0eb703c00f491889043fb1dcf05d1429d0130416be043210bda21f80dc48dc74372a1ba15be60dc6037201b980dd205e046ef01bd80e580e67039081cc40c7010fa0321310a80f3cb7e05651ba1f8647215d426028b0e46aba18b40cca0ca74367036d8196edd8208824414220b1106087f6077a07574411873701d2a208c11a80ecd10461cec075821fd8ee6829c90ff888180efe039ca929a20410fed08860ea75253040044078f7950cf4867c4332819a4086406a90357293783a801db00efac3ca433281b000da00b9f61f904c446e76b75c5267064646478f7b187b28d9e4a592933832330e39191e43c721f12110c1cdc0e760747438485af93fa821910f781d6c43cd873b044121e790f641d5c0739872b0400449730f3511ae049c1ef2a6b290b86867a433286bd876301de17bdcc3ca5ab515c38332019f45266f7ba0800892e42e8216e825ca860905cfa1b010d8286c24332833380cd00664034b034d80d8a066e068701a641ace06d506df01ab40bb493a9032ca17c40be005f202c32160d7bc0116142bb0315908a2849909c4a20790a2284250a51079c039f03adc0f00079e4773af4915c0e3cbe08820ef743be81de80eea877447734264a184b0c7086de4387474703b1886e01de287008443073b01d280ea00ea71495073da1be83ad886e03b9e86ee8e6f03ac01d980ed80edf5255437003be81de80e720efe02d703b9914b50c583234123470f23883026090da00882073d86cf04410f39092f422090d5d1d6c073e079f8f491094a04aa054b8f730869692464ab62199416dc6eea08028441021e021f80e7c0f3f0797ac5ad082aba1f023101559d19c1001125c85d0432322e7942c806c04360a1b090d8685da4332833380cd00669066f819f40d08069606db01b800cec0682068701a640daa066c035683698193eb5350314018440cc2861a431902f987bae8b170288816190aec0a2f043b2e27408f004257ba1046a073703add08820646475730c3d52668ccf5bae219a03f5c86dc235305d05b9daf7b93f5c85f10fe4867d82e82191984c042d9436821b450da48da64332833380cd006690332033bc0cfa0696069b01b141b6c0d0e034c8353c0daa0cf7035681b0c0bb48c9f5a9a82e7d173c85c2213710a848554040142e8b0a99131e04c8026481cf00eb00f2603c123c7d0f08b5507bf905d0432330b3835aa8c9f4f77036d90c34866502f88355dc72d0b250cca06c006cb0f7a05cf417410cc80cef033e81a581a6c06c50370017690c220661430d2f7a10b84060606cba1b31199c0668067b01ab00d820d0f034d01aa00dac0b9f5a9a909b8854242a7423503add6aa0f7fa7158429d473781cf96aa004410e730ec6079b2d54008821de27bf2429743b603cfd6aa004410efb428f42b4813047bca3550077f03b9d0b5ca49e8518bde542208eb68200224b90948b5500255016e409580628028d0144084e48402020b0120c149c05ae213d309e477f509cd0882043c03cca3cbd154e3a43745722961dcf0400440f22bd815fc160e08860e6e073b03a380e94075003a0239f90e7a874e42310a4c8378c908f43bf064660c6909580c348c174f772365d0cba0cce03608b9e832321b411b4c86650334836d80d860c9f432e8b9e8200224b90ba0c0fc60f4a1028088604440447039b81cec0e8e03a501d401d4e0403040701268093a42162119103bc831a061c4368219940d8b05ce0ba0864646478f4ec8452061c42f80176983f61b1a0ba086d04368a1b491b4c86650667019a00cd206bd03628353c0d5a06c302ed22f980b068af642dc1d0182e8219190ba441eb2100a323c181c061d4368a3699199c066906df01b0c816840fb200d212f00e70853a02d8403d8323307e80c38865c064fa36dd199c51960c8c86d04368a36990cca0cce0334836d81aec06c3064fa19740b9885bc457740fa8607815d4fabc1001125c8646608f211a811ac08d70236011b41cde0758076301d980ed80edf02020203c0932049c20ac212e8097804bd055b015740eac853a20bf906718362b82b09892303c0aea06d04368a1b490cca0cce0334036d80d3206c9036a819b00d5a0c9f45872197410ec85cc45b78f65d74ac04cd03150bcfa0d4819190c3a861c4304019707d4e9dbc70ad0646436821b451b4c86650667019a41b6c0d7603618327d0cba181b0b9905d06077906340c3886d04368b062c0cca0cce03628353c0bb48be602c1a166857b417417c00191a0ba086d04368a1994199c06c5034c81b540bb48be61ef0016b9f5a41919191e409820b321b410da486650334034d80d8a0dae0346417182ed22f99c72d05a908640441075b21741161c8bce139d05d042ed22f9c0a4a319e0ba08646430ea18710c120cae0607017c00bb486c5433281b0081e4401f0b9905d04323304d40c3a861c4fdc819700be0414b4607018280bb490d772610646464fa6b551b6c860803328e159f2c417410c8cc13b064fa6b551b6c8bc703328355c58741919195c4098060702e7d3fe7021e0c8c86d04369236990cca06680334836d819ee06a503618f795173c853a032e8327d8168056042d801534281e04320d618eb6a085904550da08da64984219940cd22006101c114f82e8218750c389fb902f8103d12432060803050e8fc5cf417410c8c897608de24b6d19fc8680432e017c00cd00cd60993836380dba12490c3b059a81c905b8428906d04369219940cd006a90356bdd896520e861f26c1b4070ba860a0c3b05d043232355d0d5a8665033401b141b6c06d202ed2c6a464fc1001125c86465ffb2323c80d6846a046b0235c08d80e6f03ac03b180ecc076c076f8101009384098204d018750da086d14369236990cca0cce0334019a41a6c06bd034c833dc0d1806c3204e302d0814c8656028c03af914de40b105cf212e8097805ae1ec387568323215740cb02e7e0ba0c0a642e48f7950a7405b0021902c39179c09ce0a078eb685cfa4efd09780ab6062701d59149c0ebe429d0f4343b0502390b747406181c0609811d064646aba1ab50cca0668036101b480c3ac01b065705cc8323301f4810e0b9e45cfa32b84b1618760d8086c14361a1994199c066903628353c1b4c3df20c390646425d012f00aba0756429d016c08040404a432321b451b4c8cce033481a640d8605cc432b3eb383233006912ec04bc02ae8742d0800892e43232110c0888088e0737039d81d1c074a03a803a9c08060738429d016c07a764031201e901310d5a8668036101b48384c17320c8cc040030ea1871195c05cc436021b050cca0cce03628353def941b45199c0d4f803905d04607018750da48668034601ab408640b0e45e702738281e1cf60ba085c92013a30380c3a86d249dfa19a00bca06ad7c51402046aba1ab50cca0668035e81b4942fc962c8036866506a702bd9f1441af542fd0061705646f680243a1810030b2907c9a9219173f040044972100c093a3ffd05cf21b010d8286c24361a1994199c0668033481b141a9e06ad06d3018750c388c0e7be53ffb4a5886c0832322e7d195c06581e9c861d8497219197da886d04368a1b491b4c8da74332833380cd00669066b0337c19de067d068f0349c0d2c0d3603548357c0d8a0db60370019d81a1c0692034c81a781ace0d76036a819b019ee068c035681a940d860674064fa32dc7f3e3fb21fe282e79173e85bc424d2038820021741097811bc4221839b81cec0e8e03a501d401d4e080e039c216c0452c073d421901619657a139a0800892e42e8211a811ac046c073781d601d8c076603b603b7c093205bc05cfa15747db6862849f9862a8200224b90ba0bf1e1fb3a11a811ac08d70236024f81cde0758076301d980ed80edf04078fe01156c3f860330a18440bb48aff02ba858382e8217247db68b0f02c6a179431441919191c8b9e5ef2a17040cc0053a02d801581149c054203b0212240c74161419e7211f011ec2f1c462f018b4167e3a250653ac5b02d24fbd50800892e42e82191908860444022281118111c0e6e073b03a380e94075007538100c101c049a024e84ea5163c932305b7015d40e8085da43088fc80173cbd2c0330015810b5c05421f9aafcf509e485430268a11e4087412520ba085484219016190928892742fa01451b12c24bd0e708483029d013047b0e074242a1839f97e480744424482a9c0878087e0ab621295d15c17410a5089b702fa3a53855b01724330c1001125c85d04607830580bb486281f7ba102808860e6e073b03a380e94075007538100c101c049a024e8fbe5097404bc055b015740e7088ef029d016c009063d8703a1214610a3485115a9aa26dc29442e7d0b14f8a209d23ef208de04c2140702e7a0800892e4323211a811ac046c073781d601d8c076603b603b7c09383edb1ef2a2e79173e85b00330080280b143db848703865825d012f00aba0756428c014e80b60faca0800892e430ea18717c903e71425d025d812ee04bc02ae8fa9d7a4ab82b0989011a811ac046c073781d601d8c076603b603b7c0eac853a02d80fac50d8a8665034c01b500c5005181ec38ebe82e82e0dd0bb48db646dba17c40cca0cce06ab81af9f16417410c8cbe791f4a846f10cfa867e48dc8ddb80cca0cce1e98a1ae80d800d9e02e9016f039e2309e08008ec603b603b7c0808076a5f440f4c523608db64332835381aaef7ca0ba0864645e3818200eb88a1e1f3d219941b6c0c9f5983832dc0ebcbe0943650d577c5106464362a36390cca0668035d01b000db873ce3f723e684362a36390cca0668035101b000db87b420ba086465f2c0327d23600cbf065f0184471669eda45cf22f1c0cd02bb446ab01ab5ba0c24b91b6c8db74332833380d7406c0035f02e79173ebd320b7938ad1cdd21de81dcc0eae736904004497219191d1c075007538100c101c049a024e8f89c193e8db646dba1b710cca0cce0334035381aae06c0035f036380ba0be2a0d6aaf7c90be2058342c537be82e822f1c08642c3a0c8c8cb7065f01844184c07405f0aa1b150d8c866506670355c0d7406c00355017310b78858a7bb105d042ed24c480c10074e473f2285c7c123e0a05cf210c95da412e90d9432391bac8dd746e301b901cbe07340653a1531d02c19700be06b5608823aba6c7210021dcc84620260bab483a501d980f8207cd43ce2d54008821dea0ba085da457b017c42c1cd5c06b12dcee0c8c8c8f06570309c30d41919191e0cbe216b040044972235811ae09260ead05740b0706c543642199419ac066a6a5d0cce035f256f857f858382e822e7942c806c242ed219a017cc513a12de04a445bb095f887d3831820022dbc0ae80b9f436021b050d8486650667019a00cc806b406b701ab40b32059c42c1a2c39105e084e103d04004497211a811ac08d70236039bc0eb00ec603b301db01dbe3da803ab22d5c0864124a09823d920219085ed088206e24372ab7cc1d6c8dc6037301c101c4e072903960379c0e62f5ca0c3aba1e4368a1145199c19ba203486d1466701a640a74140f075b2f6107b0e0ebe42a1ba56823e818c054e0cfa214bc053003b02525475f410c842f68441037123ad91b8c0dde1ebb03af914dcf5d60a60c40e08fa0630153833e683ae2f53c143c053a087d04a8d125e85d14647218587aac268c465b8329d0a98062d02b6a19090a9a0638031d018150ec0860d02f50c50009f290e30ebd0a5e029801d811d7c847d02a4818c19d3424b90c8c8c8f0304816e80c3a85ce436821b450cca0cce06af81af40cdc0d6705878170d3eb093ae024c04518304816e8fac41b411b4c8665033481af40d4a1d0e0ac104984adf0c17570827bb91b2e861174830400449721110088a11960bb48608026690d39e8f11bc828481428797416e00b720c9f42a904a4833ea33f90d0086650334033580da00d8e036ebb3c82668182009c88c3644fb04f18369018756a3c18720b60a9c21d3e0ed70844a1b010d8486c44332819a019ac0664034e01a986ad285720ba08612027e827dc0bb484cd0278a449c272417410c8c867d467f21a010cca0668066b01b4079cc8d8e036e81368193e85da46130182061b434580d4406d01d9c84e4908e949585a7949582900f36d0b2c3c671d0c3a219e3601f511f5e3cb55d0c2eed4779c892e4276022bc78be8498054f010c862bebb894346211680cd01bc6570d01a901bac8dd74376a15811b8c06e406e7815080de40700072f837b80df80734038b043e9e4a410c862be8d16468ba1a310cca0cce0334034781b6c069203520f26c0f4c8ef650bda10f010fc06e24372a37180dcc0dd606fb81c100e04d59e0c8c89971d568503109d40a9f1bb08c9f8323232390adab83142a682658790009d707aba27bd09b00c1e0272245c8194e8d1642b0232dc0cca0545262b04014497a32390aac0aae0254a329d16fe0c1e065b212c50c58dff60ad0056a02b10159414de0536029d0f191e3342cb875ea35694e043a13841708a69d293569877b210c9aae4e8617536059502cb0f101dea424b9094888e602a20f13077c684ce04cf044d009cc9124468b2345d153e06650667049ec0cdc06825c2906464927221bc0cc88ccf4332819a00cda0681035101b70114cf0de1f5e07d447b3a3ddd0f9a3bb51de7222bc0864f0d212be856045bbba5784972effd095404a4454f0120478520469422d04b857712ed521bac8dd746e301b900e000724072f81c1413ae84fa1e07027391a2c868c4346aee250cca066803348337c1a6c06a4033e011750ac0849144db24c682e8a3239132c04ce04cf013e52268060e060f044910bc08ca742a2817b4196e6b56125c892f42e8a323976683bd846eb237180de4070003920397c095289d742590129111cc05441df1a265809f2860e060f01781194e861405c7018d8f73c27391a2e868c4346a33380cd00669034c81a900cf825b8145d092f4234a86c808c2433a76fa07d447b3a3ddd0f9a3bc303d32265c755a3ba24473010c8080089ce5d5ca345977581a36080285d144578ece9766809ef45eb020fc5c2689ae445f81bf164406f1a0d1a273a0cfa8cfe4332819a01a2c0ccf09bea49398af4ee91346c19940cd2089e0332019f0103c8482092336df428321850271410010a8609971d568ee4c76aebab9468b2345d7712866506670337c0cdc10e108bb124e443781991199e86650334019b40d220690022911658497234590d1a86650334819f40d08067c02522ed69090205ca124f0faf03ea23d9d1eee87cd04570edbd09b03a945d56815144048866502191bb682e8a32391eae92e11aaea37591bae8dc60372038380e480e5f039a014190c28061502f02329d0c580b7f591904b474fb0a9e0240896f896b8664827322739132ec4e609b0139a0802841403ac01e280f18079203ca81e59d77410010c8c84e644e72249d0cf48665033201a101b6c0c9f42a90158112de940e2b4b05961d5512db9d9a3abb82b022a39d7e416a86a823b03765f092f43822b8691b8c046128693b1402002eca0249c137d427321330ad3c17410c8c86644667a19a90cca0668066b01a880dbc06dc0364015810aa20c9f42dc01828186c8659430913b782e821919151c3afc027224df509b40ccf4335219a019ac06dc03640327d0bb48c2603043539868b21a350cca06690332019f40cf8d4ea099a09de08e28c368497a1bc887e41a581a6cd5a2165c3ac2703b092f464721bc81cbe1ef109533ac0425e02af823788ee65d5f2eaf08dcc1001132e04e44a3382739103c882f04170e95909e08511426c04ea820021919132e054302b021a890d4686a44332833380cd00664034901a640daa068c04e72519c103c882f04170146913ce8655030406288597049d9ab4c10c86ab81e3a0f04b1054597078e845784f5823904a484cb8150c139c8d1648b48d178497a22bc43648dd6487923718094a43260a9c04d822ed04324ae738370c3b116442990d97d0d90912d249d285f173d0dd64872ba928597018040f3407a0077f83cf9bce42cb80874d83a1f5c8b2e54310cc6063786449aae8f57826c01538892417451bac86ec4377237180dcc06e9072f81cb8add418e8122e28eb0c85092e5d3a215440aa004a4467f2a5b90cd00ccf249d092e5d3a2259c09488cfe5aa4219a0091c0ccf53193a6a5a960e9bc1aee06c26a9b0646435201b080ac086580b9b0646435101ae80d808afa0c02292a1e6f0b4f05ab81de5452a4e4e0a860531023b01581124c8a9f02a904858219016b9be742a7c64fc265c51741828151c279a10ec161a199e866a4fb5819a019ace80a125cba4a0949378b080111c942a801b410ac0866505470491899b4243c090cc5ae21a0187252d2323a0ba0864642ed26b5554341b16080086d04369219940cd0066403461f598497a371d0dca86e4037301be81bce11d109530401420aac5ad1b8e846102e293638200a17450b02058021d304321a8a2165824437a7830ea7d5d257e1b42191c8616022b31629cf522d3c16ae05aa1cec3a06833221999199e86650667019a00d4406d0035f033f80db8061d4f69861c9cff079d86472329d0c5abfc60db806c8030eae0dc30e4de910a6437a65bc9a19940cd0066a435101b000da00cfe06bf01b7019ac061d430e21b20706e7b4e0d4492170d4b064656520e7457056213605cfa2e7916ec3861030e27ee4197c05ae064fa1b710cd00ccf1bca21f580ed2074d03e681e380f8a0faf452d39be490c82e7d173c92761ce10e70d0ed2074d03e681e381f5e053902d7383e9ccc879d94998874456d4b968724b39b003d321e380ed2e6e6715a1dd273688f171cda8e2b43bd4e6c03e6ce6691cee399b43a6ae0e47340a93343322333d6eb88665033401b000da03930436e02e7d4af4061d460737919cb40e4c1724a06650362abb79c568739850f39979bc9a494dcc6c1741717638e41c9ea17487282846402cd0e6040f8ae5b66f4885321bd3219940cd006a2036001b400db80b9f430e2de84f684191972d0a933433221999199e866a5bae21994199c0668066b01b000da00d9e036e01b20173c861d59839bcd82190d4500b5c373b5cb0aa8ec593e0b9f45cf2ada96a38921a0da5079d43eb0e5600c3a86d05aad219940a5a066471d3092e46070e54c173eb5366f2306c04360a1b090d8886650667019a019ac0664033e836d80d3c0cf703530e3a50a5a09275021049483bc01df4726885ae720d05d05c970e4c10cca06640362836d80bb4b9331c570ee79bca2e49452667f220d8006d07259391a5c9587789c828b9f821901f15724a383515dba435d650c10010da086d2496a219940cd00402021c01b140d5a10ab6e77390105cfa2e7971703905436821b490cca06680332019f46e788cf702968e4250efab7920fad05ae1c832de49c74c3bf914b419190c3a861c465738b482e821b010d8486c34332819a00cd206640362836d80d5a0da602ed218710be238ef43beae3b83eb4e3b5c734a4cc2c3410c80b5c1fc8029c8877d1f5e379a28370ef642190586820021741098804c503c481e44081005d405d701dc91e3ca868077fa10c843be878d437121b951b8c06e606eb01c101bce070208e78a4f4125e8b9f5c5c086c8378c89d70230812a509540a97187c2de45134c20064298878582468e2b5440ee2be3fce05b8030ea18713ddc86464647832f83a482e7a1dfe843259590b5e7125040142e8a263c0992073c078b03c981e3e878243c021e11115e050e02310b8688e641001084811760ada892f464721584152e054c0254a329d171c198a711a388a42190d45008821cfa0864351402208eb79c428e2090864351402208f3f82190d45008823cda70f8844103ce2b2b10f9ab81d70f1386a42190d45008821e020c8cb56943322333d6eb88665033401b000da006dc05cfa95e80c3a8cae6f2304321a8a011040f3c84c16ff904004232a2339084822fa0da08da64332819a4ff0419190d6c06d01c2b218750b7006550b3b05d0435b036580da0061d460ba2f18178e167a09249ff3033d233d919ee867c4332833380cd00669035481af40d8a0d4f036901ab8842c877d0dd086e9072704fc095c448f45266e0d60ba09f900c8d05a81c0f87fcdc0e4dff830ec323909ea84f942b6a275d183c4cee0ba08646436021b0d0cca06690362836d81b4c061d4fc8061c84ebb0f885b784c20fdcc2719c03c1741173c8b9f42dc016e46a32924643328355c1b2c06d0030ea1871182e9fea42e902f1c1b6e8583466701aa94b04d44d0b50356943322333d6eb88665033401b010a2ccc1c30e410844d7410c842f686e246e3a1b950dd08dc6037201b980dd20dde037b01cb01cce072106f381cc41c9c37e65a89ad8381f5edf3a125e87a107972b28c0952890e02e8a14e821f41efe424b274f517dc05f602d322cfc321414b4092c847d03cc214b80f3290fa02aa15ea85fb255c825d025d812ee0abe08de219f519fc86804332819a019ac0d160368036380dbadef64ade17326f5c079e4219085ed440c06e2430e2187523600dc6198383cb91bac0f2f450f21b288b201875086405d044e7279a08fe46b4c8b2424398b5c333c1b1cde8a0cc806c508b2379382990d97d400c924e4897116485abb766829ca9469bca21da40f9a0faf03c701d3548341e75249cd44e5266d4726f1805bc45cf235d9199c1b063798491a08481172125c85d04323212606ef08665036001b40173c91c9425b01708193e9ad546dba2f7c199c06940a0105d0432321b141b6c06e0092301769193e8b9e50af12198323219f50d008665066b01b400dba3763193f35884a32244b9499c1420184c18720a1285320c8c8c9f4613a142109b424b90ba08646433221999199e86650667019a01aae06c006cb01b400d540cfe036e02e7d173c861a46570327d0b8404a445bb0305d0ba40bc714b0058382002174115bc0adf0b072006407136794296815780ab20ab702990299c0a620a5f1b6502e7d173cb71345fb018710da086d24332819a00d5206ad1b8d01e756deedc8a0b744b9a0ba2860303020db881f5e078e03a68a4142f0410010ba085865ad88dc0d08100bae15ff370f077f83cdc6e061e766e1684c203c60dc0c3c74dc1d1cee0e961b81874d9b8121e240f8407c55b6b36f082320db886dee36fc07d781f594a34dbb86de6294643ca01f49b77c1d641d9c20b35ac4076983c883e780facb6ee1ac420e99098849b1286211fb030e219940cda069106ab84d7d6b62215b6b11056e078b8db643e6c371d0dca86e403730383c0e04d4826b10061c5098a0e98200217416d98200211a5883a5081005d405d708cf11ab417f017fcd6ea0ba086c0436121b0d0cca066803348349c0d8a06ad0365036980c388c3745fb017886d6e85d61ad886028200217416d2884c20262813181cee075903c483c5c0f220794077fa3c390f0a84fe03c1a2a9c09bc050c10efa1b890dca8dc60373037f81c4e0de70398813a1239e10fa02b6a1528146ea5720ba0b58802ed217b40f9a0faf03c701f140ed207d603a6887fd1ece8f77431d0174543be86e24372a1ba11b8c06e6037481cb00e620e4e087d20189aad0d9440f98d9a6080085d04262013141dfe850a138f0d16434621a350cca06680334819f5ab641f341f5e078e03c681f140ed207d603a68d97c52541e766ca8a16442850d951243c06c546c7219940cd0067a067f351584e30142822c8d44e0800b624433ea19f919fc86650667019a00cf40d4e06ab81b0053080678069b81aa8199e04944493ad6c4173e8b9e5b1a8d620161c8586420e010a840f410010ba08646426282638080a040802ea02eb815fe0584459b02bd9252e8660032e81498242c10010ba0b5701ad88d6e5098404c50263039dc0eb20789078b81e440f280405020401750175c35de5af8ad8386c1a3bfe0a14d56e0a7236085b048d631a8acd62c33d416190b088bf61afe0d455092889274360223fc0cca0d27069b35cd833d233d919ee86650667019a01a9e06c205cfa49b016ec2bda125c84a454c2212d00cca092743548491919ec8cf7457f833380cd0058446a781b08173e926c02dd0af685cf26b290d8086c2447f819940cd00d27069b01aa419ee0494549ba2fd80c020eff54058877d1b8e86e403888d71511cc078542d7217a849721291289e293604b303c390a020783431d02a9c09bc14b2142c8e2e0ba0b5ad1ac402e79161c8586430d22f1dacf410010ba08ade056f858482e8219196b100b0e42c3218710c34850905e38d678173eb51542c5032b83a4433da080086c04360a1b09528806650667019a00cc80d4f067b812515262041c15ed0586430d2a4c460bc16b91ca41b010cca06a915ff358645ff017f114a417410c8c8b0e42c3217c46af48cbe0613a1b390cca067a03603515820021741173ca1640d6521b010bb4842a0332815e089e41ab50d5c8668033481b080cf8d5460ccaa61238c0d5720a201496378c88af10d90118413ae316b48a822a5c61f0860e135d050d61f30b2e0300b514836821b491b4c86650334019a40cfa0cf703618d4545cf4a4cda8ac180438c0a6a60b7817360d80a944433281990927419f519fc86650334019e8199e124e092906d04369219940cd00664033e833dc249c8012186c86d05a9606d2824c29ad820021341295a6fb20ba087ce0844a45602ed434581aaea69e0cca06680332049394c6419a8e304371d284c373a2764b51343512561ce3042cb83e242758281c85dc379418480c10176a6a2a8a5f0298a0e982e827fcc173ca0f4248d2197125d09c604972191959588b4f1a80a128c14ec0e8f076381e200f140f8f03e5019280c982c9155d8214b55cdcb44c69e285b103a881db40f2407c803ee04225568c921e429d014c014bc07b5553807bd8497a323961b8348b45b3816d00b6a075203b703c980fa007de1a4901df50a74092e5a6381ed90a603103090f0c4040948b1bc1a6ba16a03eb41001125cb19302e7225b80b84314713462273909cc9e634bd02133809b806680667881e85138d2a80f7c84890318010050ba2847d02d0a1c750e3c8e3f46e301b900dd206e2039001c901bbe0e1f02d221695092c85f80567021780bc08a3f426a8415849722978243c3153188081291153c31bc1a4ea798d61d009b718a384e6820021741295409ce4273226dc136c1d4342f20267c60dc1876125c8532093384878620204a458de31a8989b0c7ad0a5a0ab70533014c80a600a5e19ce21624680e0eae077f01de80ef00739077721dd90c7406300497224bd683e34531a30a37180dc406f203920397c095290fa0259019090948872d48dc81b900ee8870e02a48bedc51fc1005171e070d038e81c8c0e5806424567815b0198e0a3f5a0e217000844168e080285d142a50d0d91b8c070d0396028fd0c84864344cb0159015ae056c0663843e90bd43404099704fbc0e6285e043ba21b9817de09a70372814b10918105608028c8e437101c801cbe10fa032121cb50dc8070e071781c78147e89961a0201dd1134e04d4020aa15f40b02048c1a0305a3847f011f8649804014497aab691b8c072c03212190d0ac810fa54e781cc10e6284a9437201b98122e05c5037d01b94097288c6082b339e67e70b7e14388b4e82002c0bc20348c160869a13950da086d14332833380cc80d1e0349013a913ce84d9044f881e99ec86ee51efe076103a283dd808fa063019f42aa9d0c70be5267cca1ae1bbd049644870122042f6887e18b5a1b891b9c854a06e30373c0e1a070c27432e0319d00c84c677e0f6f0244818e861a833ce447b0bbc17cac3239292084964316837790de295cf46e301ba418fe0e1603880397c1cbc295e2bd533a942b602b1c283e86f246f3237180dc80729039601c440ba286160244818e80a58aaa7432222fbc18be18160ba285dd376b05d14a4aa1775615c1b890dca8dc6037301cb05dea4f9a0ee22a471d7f092f554f0c8e84972ccd509d8302f08dc812910964335e59c8a1d200ec8c8725c0604014497acdf5104e046e046f0237c0ee2041003b0a3afd0982049646efa573d0dc806fc03870409903ac24bd0982321319690cda41ebe87b44244818e85db404a94457023d80b7c1490424b2605d0c5a0dde42b0aee499690cd98292a1ef2125e847d1818222b80b7c115750bda423837b43ab81dfc077a03bc01ce41dee8eee43bb218e80c60324c19a8a16f984d424bd6688064343212a73c159e10fa4254a397d115c047e06e301bd8258c24bd0e58872d46e301b900de40dee0254a22b993d437590dd88dc603730397c0e5c4e2a125c86465974812910cfa867e467f21a010cca0cce0334033581a2c06c006cb01b400d7c0d8e036e818710c3a861003030cc1c662e0ef642d4095bc0b9c8cae267104014497acc08603a33054224011241cfe8e9e43a2a1d0509820a1e0553886c95be8141a0ba0924b0c8d092f57a721295970c24bd0c8c8c8e453f815000a8207a443dcacbdc0b9c8cbe2b2305d04323232b8193e8c174613017901eac84e55549a285c135e07124a2085048497a32390964326317a58c0746596ae0319098cb4865b807a255238f4682608c7b910fc043c10bda22bc62d686e246e301bd8f7841745191c8621031103dfd1edeaaa763d90efe03bd01ce41dee8eee43bb21dd10a920ef642d4018e80c602e261716b2bc82fa0aff8232022bc143c324c0497a1919191c8598191621f890da086d146d324cd90cca0cce03348323c0ca80d5f0362836b80cdc06c309f782c3c18ce08a702e72c8cc0fca8fbe45b7019581ffe07e643f223f391ffc0fcf43ff01fa10ffa07e947fb81fa91fac8fd743f621fb90fe08fe643fa21fd91fdeb27907e321710194e8e5f4733237180dd206f6037a812a508fc455e0ba287f943fd03fd90ff007fc07f703f1d0fea060e07f3817810fe407f102c003f7c1fbc07e143f681f810b2005821f7f05c802e10c87c1d5c0efe03bd01de00e720ef7477721dd90ee888af031d01524143c0ef642d4018c05c4c2e2d19258c8b151804b82080085d0436821b450da486650667019a00d5206c5092321b540d1806ad032a04fbc646613bf49f1a17480bcc05e50272a56cc2c2c17410ba286060607013e50bb484d462c7061c430ea18400c0c2e3a44f7a11f80b7c09d74258a86c91bdc86e41baf301d17018c86d0878b806642604c1190a81ea40f4494951e8d0a1e0260b21287d3aa7382e8a323910fc043c10bdac5ad0dc486e546e722a5c08ac0dc603730373c1bac0df7038201c340e04070c18f7286c813ae09ef427aa18180c1c061d49dfa26b90c4a29c64ae8814790c480489144d07bc43da212254e341001125c85d043232487862a6310102522c6f0635031c446478c5c80b9c896e0bd0219a0199e0cee034601ab40d6a0d6f035c836380db006da04e7213992f7085f4026e01368103c841d080c03bd90e9a07695c19268c42e1017390b34c64e0da4b17d433402678bc0417410c8cb1b70baaa323d8b4c10010ba085d20f36a19940cc80d5f05878c6210b90317213462154862fa06110c3904004497217410b54319302e7217080968096e13462c51c624417a044e72139909228668041b8333c19dc0d8e34fd05d042e40c5c84d18933602a9018710c3ab1470ee1a17904e741739248cacc04304819a03eb0868c04e721399083404dc103d05d0436821b4930f686650334018440dc0068c0330a2f9c27341919191e0cae032c0a6ec21fe187625721cc208029012125f055202e1061c40bb4989808cc06c582f685e08c0d212c50cb4307e139c84e644cf0133889a424bd1bac8dd746e301b900de40705087204a983232c0bc23ce89ce4332813340da01e6d030e218752034060a62850d164346219940cd02cc03dc51ad5465f977f8ae0a13601a2c868c4332819a02f404b1a1ebe84cd026611348200a17450828098f026501cf01e2c079602ee017786218852d189201e0924ce31030773229b83c3413b0621ac3da0cf48cf6467ba19f10cca0cce0334019a40cc806c5068701a780d4806d20bd001a340ac0861c44e72503827024146091ac41661ee078642980c3d9091a310303c1216683f427e72132e302f139d067d43402199419ac06d0036e818715a48187608c411a6143cc3d261e60ee645ab878e822b04f5830b011f40c600a3e4386a1c391b8c06e4072f81ca80e5ab11e125c9e6342dc026dc3cda85ce4273219940d18867d03340b300252424b9093004aa16f8214b40a640530052f30cc85638507d1bcc8de7437201b980e220e172b7d092f46472c09d605e30bc45b3816d40ea4076e079301f400efa87b64318011f4579a16866174875a5e3b092f5859a12980ee20ebf43b0aa91c7574c2ac615cb04f47cb8c2b03d8c3bf80eec8630615307c31827877a8497a3239613c8a7e02a001d200ef087b1423e81479435c1c36609e073903bb23bb960d888fe020021005125e863a15678c1e91b8c072c03212190d0ac80acf056b843e9539e132e0398a12a5288086e604d781b9409ca841542660108c137c081e43baa48c033241001080286e21427a1055135e042304df013950eea84cc08e4a20792b0e1b42125e8c8e431d0ab3c562a8dc6037901c801cbe07361427a12a521f409af02aa0245c0c8484e54396a26580dc8070e051fa2a58194e85c6033129665164c2d3a125e85d146472c0f50c420622031201d54176e05dd07bfabe251b8c06f20388012a50aa8048614ad302815398b80c125eaf9507afa11f4098221ad46e303778092c890e0808a17b868b21a310cca06680362836d80da446c25f2ebbc25ee8301d178e8c0381ddc87b907bf81d141ebe86305d9904014497a11b811bc08df075fa3ab90eba85490318014790e1c86e406ef8130424b424bd191caf1d1803229f814fe0540154d07788200a24bd0ba2aff942b883a5c1ecc877a4318011f45d64871d5530071e97d783bf80e72077443bb218c00a92063a5fe10c1e5c7b2e2d17130bfa90ad80642491f072c8200a24bd0ba2afcc46e301c340e5806424321a159015ae0cc7087d2a368265c13ef0398a12a5288086e605f781b940bc084d402f4028fd09ec88fe04eba26f820ac1005125e86e2037901c901cbe284f4254a43e80aa8091717db819090e5a86e40387028fd11fc0415442f817152ccc10050ba284d404d381781082a848a0270259582e8a32395f3686210311018900eaa0bb702ee83dbd0f52aaa702a4811f40a3caf894387237180dc80ddf5efd2f9657cb818c00c5abbb20c601d0e5c06063a5f0d05d1430b02b38283e86f24f95237180e1a0729051fa17a8302c18580e52072c375f2aa709c80bdf91b8c072c032122b3c0912bc720802892f437101bc80e2004a942aa012180a589bab568f04014497a1745191c8b6702da81d480edc0f2603e801f780efa87b643df23d3d0c600549023e816850e3a871e471fa37180dc806e9037101c400e48072d070f828fd09a809a702f0210550c72090f02702bf58497a32395e8e8a7e053f8150055361de20802892f579b0bc79111e044903aa81ce50e8a8743473fa18c00a92063a1713027bd15ac52560802892f42370237c0ee20ebf43b0a3b590eba863002a4814790e1a870e470f237180dc806e6072f81cb40e6a10fa171ea31bc3214bc2954dc3b9a08029390155386eac5e188dc60396019090ac80ad7087d24cb80e62852c4373010b8a9ec10050dc4ad22125e85d146472ba095de286210311018901ede8f7f43d4aaa9c08fa0549028f21c350e1c8dc6037201bc81bbea6ae1bbc070d024b214a428f4bb450c60062d0ddca3d98125e863a0244858505db404a942aa0bb851b8c0e16028920b786ef01ca40e581bab14758bb65159e191251b47caa0802a8eb02aa0978c0c888415456b810b8a4dcbb315d6807b4431d0aa9ca4ac24bd1e8c8f5f42a4811f45d788dc606ef01c340a3c8a26470ba1b981bce04a94a0f9ba98497a1bc81c2c04a94a0f82898121c14690a3d2ead153807a28200a174515cc0f66423e85a2831d0ba9915ae0566032121cb11b8cb96a125e939015538ba490e58872e46e301b980de40e1603880397c0e2a04a9487d01550090c056d452b21524289424bd0c868642546d01590159e10fa4254a4cb80e62848603730125914ac8e17023e85128200a24bd0ba2877a077f01dd10eec8eee477ba15240c60063a17130b8b45c982e5a46e301cb00c86864254e7815900ad80cc7087d212a5265c13ef0398a5101122e28f6437302fbc08b006e502f02105509a809be4b15092f4379038580e200e5f039b012a521f405541434a1cb50dc8073414aeae3d8497a2b5c158c0642439621cb51b8c06e403790397c0e6c07340254ab8f50b8a198a191c90fa099d0ca78200a17450c742e26027ca27bd09a809a717168275d5c44ae2704df10e9838021c0d1b8c0dcf039601cc89c5426fd71141c110e0a8dc6037219bb8497aa13d1b8c072c03212190d4a38a9cf211507044382a37180dc806f206eba7b08453095f8200a10554b20110a0ba08c1742ed2435c6cb41f510f4c9bcf07aba1f3408c404c10de3286b86eb424bd129eb7f6125e8c8e42a001f0d6fe41d55525c1ec50f728630031d0122408fa04c108a60496885f0dd6872721ba40dd085ee125c8646490f06f285b20848d16ed817390b72095e05bb82dd85aa6268c430e232fc0c2205604bbfa1a8d38847a4a125c85d04323217205b588c8f065f019740cc0061c436821b450da48da64332833380cd00669033201ad00d8a11e70687035b80daa068c035681ae40db406a502cc8273909cc856042a20255c5b6085a916d922f380bcc2cfa29b80629167d05d056af8b5693d3216b60ba0a68c4f31a79b50cca0664033e834fc0d7a0db616cd818710be404e64346219a00d48b45e0da286d246d3233380cd00669034101a300d4a09ce56c784e682cd2d8d83232b5a064fc19195a5a86680667819e419ee0d0f034501a300d3406a8035681ae41b1c06d6036d0273909cc9a3a16a7018750da086d146d321994199c0669033e834fc1b6c11e7034101a945aa605ce56b3a323c151e78560ba08646464fa19740cc0056042a20b5750c7885e618af2d5a4f4c8a4602d6c17410bb494dc02fa026dc0b0a27060b5b092e42e40257816ee0b764e3504004497217410c8c85e402ed22f9c3cda85f2026d01370136e0665030e220790cfa0d1e06af8479c0da2841a020e820dc199c068206b38365c5a608cae04af19a784afa2a3c4b0a305e0d480d7e036901b700c38861d565a8b4910ccab45e0ba08646468b079b4139c85e4168ca323c197e0cbe0c4c1dc38323278b064fcb4544ade173a125ca5710c8d0400449721741098804c504c701e240f20079103ca01014081005d405d7013951a2c8d17434621a390cca0cce03340335819be067d034201aa41b6c0676034c8353c1aec06d5067301b080da40d5e030e21875596c2cd703b9214c80b540b571672212614f9424b90c8c84a456652b3005960091e02e7232b8193e8cbf0613011744b7c24b9091a053a165e81291597408ef02608b3290a600a5e03c2a525478741919598005ce4657016f1193e8628080d032fc0a3252aa125c924644b717a0849721260597285a80f1b078d565882bd8aa5c2d583c6c19190c14054609168c9f85bb28678497223394a34a00a2b0d040042e82b265098804c503c401e4009caaa7d57e704593de10554097306c003682bb6833ea33f90cca06680368036395dbcad0c5926852d029d0ad185922ae1a582a05ae591706464325019301dde85325761060c196d2c235642216c40f2407c807cf81f716054b1fd14ec078a07c781f295d8c24bd0ba28c8e55c3214c014bc2c5d42da016d41e4c07d003ef01ed90f7c863a0244816950e4087214391237180dc806e906ef01cb00e4a0e260908215b0158e064250bb214b118be579a080285d1430b0b119099004ca078b01e580bb805de03c323c3d0c740489052ba1c410e228dc6037201ca40e5807300302a1788497a3239586a2c12453f815000f6287b95549a18e80912071046e3037780e58121042b613a382e8a32390c420622065301d540bba0f6f47bfaaa9c09121210437821bc51b9e06e9072b03978ddacad1858302c1a160e0b0490f942c161dfd078a160b0ee6853b0b0583bc43e3c0efa8532570d0ec703b6882cd5c34b0290f820f9f15c3214c80a600a5e1539877a95cb2afe5211286c0436121b0d0cca0668033481b140d1806ad06d3018710faa8b0e55e6058695d88ae190a600a5e57d3064242b2052c8323234590d188665033401b080da40b9f45cf28e4c30ecaf150da48da64984219a00cd20b6e035681b0c173c85c11526a2c390b0c8ae702bf0a92c57a01bb9431d01224169c872143720371d0bdc18c008fa05a350d7071d820021741215685f1042b01769179c13960c8c861c430eaaee50d8a8d8e50b2219940cd00cbe036001b70949c16685764abb405cfaada85cf41b012eecade60e9aa9d61d1eae8e0ba093b2435121a910d4a86650334019a40d8a178a0346036983cd4176a0f88ab9b09d921a890d4886650334019914d4c14c014bc07b0553807b893af909495a30ae311dde853209d921a890d4886650334019914c64ae190a640530039c81dd90c60ae0e243c0b9f55a60b9e82cd0addd0d8086c34332819a40d8a0db606d303bd90ba0aa3b550d0b9f45cf22db856988530052f01dd91ddc8ef6431d0ada90da4919b56cf0646430ea32b9062c24b90da086d24332819a00cfa1246435681291426c0b0e425903bdd15ce2b5242a5011f8098008ae02d1a7bf0258c24bd0952aacf146d0ac18402a168e0c8ca00613462a8689234a13d085c10560ef890894299121e849721260126c093702550a8850a5a0532029802978416605ae153e8aae41ddc8776477301de01dfc077a03be81ce40802892f42e8a18e80c602acf15830ac551b8c06f2037c81bf40e40284f556d212a5103e0554048b81714169c84b942fd0231c270c24bd0e1a072c03212190d0ac80acf056b8a368265c0a3f4254a2658288089af09cb04014497a174511fc2ada46e301c100e5806424321a1590159e0ad70663843e951b4132e09f781cc10e6287324254a1b900dcc0dcf048b851010df406e503818295917de0415451b01781137c085f02f40275c097284f602e081dd124322e7a0802892f437101bc80df2284f420aa12a5122c085f02aa11d18200a24bd0ad80ace032121cb10e5a8dc6037201b880de407201427a1c38095289af048b812e009ca8b4e44cb010c52db424bd191caaaa45b3816d00b6a07be43db218e8091205a54318011f40e409cd30b432aa255518aa907d7c15b0283e92dd0c852a8f0ba105b94239092f46472166855228a7e053f815000f7287b14318011f40a3c870d46e301c400c74048914ad05d05524aaa150d8086c3551d819940cd206c506db036983f90176a0ba08b9f45cf22ddc418a9327552e2174951fc34590d1886650334036d80d8406d212bd061c87b3aa9c07bbc3a5c1eec8f66424485850a4ac1005125e85d144c7813280e780f160787a1e190c60047d051f21c350e1c8dc6037201bc81bbea6b2544c8611030e21b450da493084667019a016ec05b906a781a300d5a2a4607d781f580f8aa9260e8aaa470e870f6747bba1304a4ac10010ba08b0e42c322bd90be8041d09cb2a3b05cfa2e790b72a8d20ba086c24361a19a00cd206ad06d320a3820021741418a86d04369219940cd006a9034601ab4161c858645e704ce457fc17413f5c05da430e24494362c1919243c0b9f45cf22ddc4070a68c4332832f884ac17410c8c8baf02ec018780c9a064e03aa03b780ee0079507cb03e980fba0ba602ea81920192c296142190a7dd169e29fe54fe82d7c53021dfa53f8853253f129f905af8a7a03bf4a69016be1dfa539c29f04296814e853da4f2e09540464523129c914e801df953d084aa14c0a119016aea4620800892e4252219f519fca96e0332819a02bc2867a068b01a740d4406d0066784068139c84e642b0250380a90881e428a810a4248c1234b99c18e946d424b9093029bc14df0a7010a640a5e14d7877e90bda10f00dc495d106e30377824b4a6902e661dfa0a5a29a4279729b652cb054d02ac06b0c0c389ba20c3b048d029d05ccd14bc296447bf21254b0a4a5912d883dfa0954a462283e04a942430496834601ab4139c84e64e3784008200224b9526c29844332819900d9c298c4334034f80d4806c2036901581173c861c425a0309d124e867c433481a34139c95a609cd0400467b81a300928892744e721399106e51ae125c867a0360121282002a5dd0cd00ccf067b81a30092889274273211c8a35c24b90d4806c2036902e7d0c38861d44af06e882b0419f50cca0d1604e726b8c273419150c888c6e094d937a8d48877e829802978292c3dba52541e820800884e15ff0555194f05c60cc5092f464721b890dca86e846e301b980dd20e2703960379c0e620e4e0254a473c21f413f002aa019050ada8c6f054b0ca790efa16b895841b010d8486650334019900cfa0cf7400906c04361219940cd006a9035682bfc2c3424b912dc0967359511020801292d239f04004493a2c390854519a1bce86e60372a1df829c816b82814877e0ba2856c08e7a1bc91bcc8de746e301b900dcc072c039304fc00c889fa850058645942322fd81f5c078e03e681f580e9a076903e281e341f5e2847148401f51520e853250bd290203cea4fc11c9c86e9037421df84e3014c84c7c25f309270499c0b5c121e03d322878115e0598515705d1430b01c100e52072c147581909159e132e0a2022fbd43e41745191c861602f4818b40c0a8bef05f7051010e228e26437201ba40e6007220653a17185a741745191c86160379237991bce86f546e301b900dcc06e9039481cb00e220e170733043e80c84863002f4818b40a2406054653a2fbc0aaa14aa0ba2861602b602b1c239e86f246f32379d1b8c06e4037301ca40e580711070b819090c6005e902890181517de14aa51528dc65129092f437101bc81c2c071003920397c095291cf087d0118408d286ec437301cb850d20f7753b689ea00c3886104f03092f4375037580e08072903960a1690ba2861606f321bd10dea86e406e781ba41c6e07030733043e850e08ace02b48233c50f2060542f5017a027cc1745191c85f602fa82fb80c848594431681710653c100508d2a1b2045f8275c0884883f50af053650a3053209c90d164346219940cd006bd036101b480b9ca56f0c39263e12f984938243ca13a239e04a942308469827aa47310a840561030309d8430ec1550122e57aa4d6424be16ec277a02e729c180b86975553d486bd8533a7e993f7214b408640c76029c829bc0a6c05ae03cea10010ba08646541221760187c0c3f031003db91efc88e602a2014610d3086994332833380cc80cef069b033d81a2e06a30a19894242b0417415014121e131f097cc0f9a07d603a681da41f5e255c07bba499c4ef4276d030e218754f5e05ce45bb89a313b868a9f02f205e04f6d414e477fc10010ba084c4026282638175c0a6f029b01e151e1c85440a29a1a610d3286650667034d81b5c0d17035181b04138e8560454f849ec18cc0b9f448f8a4f93b12297c1f5c05ae13eda74c8323216b04fbc86c053670199424f613270362836d8254e9afa0c8c85ac13ae26bc83c6898f84be6124e090f09dec0f1c07cd03eb01d340ed207c507d784ac0287a27a812ae0499c4eda061d53bd018710f4c860603ea21840143c08af02cc09e051b8c0dd6038c89ebc0b9c8b6e05bb816494d188af7061304de825c211cf378d064652b7a32f80d7aa68c4f1621994f36c1001080285d042e8a15f80b00058102f0210550bc20416040f244d00904279008b2017694eda061c4309079b50cca0cd7066f9ec48362a1b191b1c86650667019a00cf40686068b01a880da806de035001b704ada1246125e86f2071b012a50b8a04610b2905ac4d830b7602e7219194eda061d430e21824197c9a320c508c564547813384a321582080086d2433401a3009cc937d44db826d830f6899f103d06300a3b05ae4ebd0da64d6190fe887b256f83eb01f153adc323d36c419194d6a8c96064789b6c0f1a27534299274c93a721b010cca066409ae274c88fd89d200f3a878e03e681da495c424b94be6124e1383017390958095e05bb09c7d0cca066d033d01a040d220698035101b400da806de0f67015810c38916445ff81b191b1c8d8f4667019a00cd20678034801b701a5e25841353096b84c8e12b003a681da5229c1a200d8a1164093389c613dc2854d4e230646430e29c40184c0cbf03088137489246b0cf70c17410c8c861c430ea32fc3b869eda42f2019a00d18519e0800892e432321980197c26ed4332819e80d0c0d16035101b400ac0861c44ab815100a8c116445ff812450d8ca5894667010080cf012160800892e467781b1422c8061c4369236990cd00669067b81a300d4a04e642b02255c09228429090b05ac053381e34125c8646536702e79173ea037433002578211a916a0ac10646436021b090d8686650334019a40d8a06da06d3042340c7a865c0c390600131f097d10c84850864fc1af52b7c19190b580a67099382e7d4aec8b7723810c76135303eb935841bc80e2052360f1c26a943e689aac0ed25166080284112571078d134ea14c83cec24bd0ba28c8e4310818880c48075503b8896d47bfc98e44c8e059a12d701da40f3aa5f30927048782560143d100a89a3d0c743dde1eee874d4d01050d0a070646464fa36d90db88665033401b401b1c11640f368187537506b5628720f674200a24bd0ba28c8e43180190d0e58872d46e301b900de406f9037e81c401cbe070e039401cd0095290fa048b851014cae23ac4218817e8082a85e04270a15f011fc04d502d1a17b1147e865a0567097490a0412e6191c85c102e301739194e8b6e05bb849ed152c0cb64332818180da0258e030ea2ffcd6ac10050ba284c8026501cf00eb407864787a18e931ec4d748fdc50e40c60052a49fa06438200a1745144e08e602a2098184c5484c8026501cf00eb40f0f431d050e4472414aa125e8f7743cea1f340e9a0769031d097354be6143d0a1c82ddc249c121e02e7217044bf6092f42e8a190d0c888c5e056782b5c0ad810fa42f024de8265c07304254a1b90122e14404390817e85a74191923f686c04360a1994199c069606db01a640a2213ab193f072c46e301bc81c2c07100254a144896c449390cc886664667a19a90cca0cce0334033580d4406c0036801af819fc06dc0364045912bfc24bd0dc48dc74372a37391b8c06e403730373c0e58071106f381c300c8884a942890159096c4190d0e588dc6072f843e8f73c1919193e8db6436e219940cd00d16034c01a880da80ccf069701581249c0511128ca1461133c18a211cc0544028c212450a4415824b3828fe0c86872c46e301bc80e2004a942aa12d88200a24bd0ba28572057303a5c1d9e0f6647bb218c00c7406434396237180de407200254a245c2d3423f820ac183099d41ab4587424bd0de406f9025c84a98497a1bc80e2004a942aa052c83712371837541741186e85ee0c3b14b10da109d709ed0400440f213480852271e161e163a0c8c8c9f431402a7c0a2214620c3a861c4f69a95bc16ec173a0c8c8b9f45cf22ddc914c16b0211a2142406f0c8e432921f684af048b493dc1919197c170e0800892e4323212b011cc09570239051540b9c8560440f2198027ca0c9f44e3a19650c14134a44422394430002ffc0bfa060107d701d300f8807cc03c701f540f8a078d03b4045910d8a86c646c72363d0d9086650667019a00cd20cd60336819c40cea067a034081a181a2c0691034c01a740d440d4e06b301ae80d800d96036801b500dbc0670033c01a140d120694069b81a800d7c0d9e06d781b8419fc0690035881b701a5e066a128b8897c77b415903df043ea165e119a138e9247145d04004299093fd14de053607b3a3ddd4a0c21fd447301510092285604241066e4103c84ce138f0481054f012450ac08514023a044d0292c1001125c864649580930043faa4014912812d812cc04b5022d012450ac0a4df02e7219600b789f3812742145408e815a5138f0400423ca152108040837060b04ded08ba84fc186f064642ca81658165e0c2f03ea2932c193e8c6602a282a381ece851003d3218c02ba808af050f03ddd0c7490760cc286345262844d008f285140a4b04004201011d008ba851028c304004497212604940a4a51259a255c0922884f125a01739165e11720b8292460800864642b02914d0cc00c9f524c810010922895f4427820793372041a138f092e425602578092885c848a7246b42e08926d0b90241924fd064652489ee482390239828aa081e432ca4f940c1404d2138f040144972191912ae0544025681518151e0491424a23d9d0f4c8c9f447f816a80b940cbe061ba2c3c0c600606060ba163915ce057a420b0105510bc23ac4fdea13500bd88e4f4394237180dc80e5f0396a17884972191948a6855804af015100a8c0a8f02e723d9d0f4c84e9064fa16540b2c0c2f050f04c8c0fa886614970818c0115e0631483b040042b02905d0b2a05960597818640fa8a41902e6a16a8486ea3ee4a2a831590922895f521ea12080a44081e420d13a2820021444090a93a242010265c453424b90c8c8c9f431401544153e0f57427504b841eee85110286818e8484489560473027981ece87a64318022bd20ec257d0a30044a07b3a18c00c8692e0039724f08234c24b9172e49f20802892e4323247ec0b9c8b6e025602ddc09228c9f431408054153e048542888108c0a30041547b3a1080107c06300b47092e4323287f5244a141b11e188f910a9a055802a902a7812ce0c9f47bba1245124e863a11f608ea50c320b970cb30625062b214580c8689c74396226bc1b8c50c20800840143232158112de8542047f81200090223a2040f23ddd0c6805ce420b018e8185e04154330810b8193e8a8e02a281e9909d20f67450f027fc0c600f57497002a9c265c14b20802892e43232170412dc04b402e10158109228c9f4633015141ece8510023ca18c02ba8041607bba10550c74042d042f0190d169c935b0e59064642e728e890aa40550064fa32b8adac10010c8c856044b7a196009000481064fa20790c68140e0330a271d238a1376459c898e195c491a0e20871146e301b900e5807302217079044af232011a588d990d8086c1436121b0d0cca0cce0334019a40cc806a90362819d819ee06ad067381199119ca36b11ba21e20a3241001125c84a45138825983594849242988106423cc1001125c8936119e2102107f41001125c8b9e45cfa8d79126c233c4204225184972191946ac8788024f0193028c894af0d8d092e4252212d808cc86714339233990cca0cce0334033bd196c19f50cfc86650667019c40d7406c0036801af808cc88ce45cf22e7d401420f8186f092e424c08cb0173c8b9f4257023390ce28672467321994199c06680677819f40d528b4a125c86c0436121b0d0cca06680334833bc19ee0ce7046722558a2e41001125c85d0516c21310098a04c603c401014081022ea436021b050d8486c34332833380cd006690677819f41a6c06a906d7036d80dc0066e0349033dc0d5a0ce702332233945f884980473945c8497219190948944f025b012d412cc06340d6522bfc156e058442ba01151429804f1464fa30b8330c24b90c8c8b9e48fd849b10cca06710233212d80948867e4ae1a3338197c0660033801a5009fc22fa125c86465128a12780c98110928c9067606a7833dc0d5a89fa4594879507cb089643d048b191cec0e8e112c873d9161213080f1222591dff22b503c701f14452c1e760b9a8560432c05bc849721919205284ac04ab8894c2e6c2cb817fc05fc05ab8895c454e8758076303ad942ac852d02988877d42f43afa4526a299453b01e280f80146450efa14e40d8aa17a033281ec10d4405312765229443c601f0843be85392815229028c9079a079b887fd0d8a86c646c7285910cca0cce0334019d40cf40d4e06ab81b000cf006aa067f01b70173ea2660200224b944e2849805bb012b024fc8492452f812150804042a057b05848200224b9094884b40493a12490a62047942010107015fe1612125c864648fd9231912e03cd81dce8780029d04ac10bdc1104777c11041dcc077810efa14e495841f380faa908948ac146482b0219802e1c1001125c86464947a51910d8a86c646c721b2123ec06650667019a019ac0671035d01b001b2c06d0035f0367819fc066a0467288ad093004b6045b022dc173c85ce440f216a04014141a02de230dd191e309e125c86464252212b8089c05ce507c0170d186e8c8f182f097604bb812f043fa2208110d2545c3bf424b94426079a079f01cf41d6c124d43ff22101107a11043ab4110439c488191b1c8668067f011041dde077c23790eff422087728200287fd2530946442030102420e41de60f3a8f3728c90bff02fe818041f5c074c03c681da0f8141745191c8bbe05df818780c4206220311832981d4e0edf03b881e500f9407d203ee02edc0ca2219810ef23ebd0c0221d00f431457080321ac10c2886c01dfca1ca07d7a2d5c43a007a14933814c84040121e42fd05b842590401421e821fc082a86e246e3121f8200a283c0a100509028503d790f5287a1421e821fc082a86e24372a37180dcc0dd6071701c740e460de708e7886c8125e8b8f43290462378d0489242106434396237180dc485ee0ba084bc055f02afc23788efe433ea33f908820665033403ebd0f428d16036803638165c1e6804e7247f030ec14b50c74249d24fc04b40949057d02d021689096017020a1412674057053a029b014e41dfc8f7f43d0a12f00a14218445970faf890f085f024ce0faf45ab86f1038989f6b3f7306011f5f1463080306e548962170887d217586e3136d90b405d18647219110c8a8c6e03170ca782e8a1b890dd08dc6037481cb01c9c207c0c8b06444322a18e0adfc4a603cec1b151b1c8665033401b0019fc4c520ba085ee252305340ac1040042e821310098c040521ad04004497217410818040d046b0235c0bb48926496b86c58305127f8362a36390cca0668036004d7d0db87faa181c06260cb305d04323218750c388cae060701954173e85da4361217c00cd084ca0c8c8c8f030484c6830ec1b6863bc1b411b4c8665033481b0c936417410c8c9ff305cf28498936416c077b419941aae06d00587216190c388aee02f8832f8d6ac2d7c77b42e7d261006c04360a1b090c3a861c4332833380cd006b40362836d81a9e0d6e035681664080085d043232425041d805da43088327d0c120655059ba1675083815e60800892e444b02558103c884f0925092e4323232f8096c170e0cca0d57036801619161c861c42f882bb8fd741741178e0bc6166f040044972191941aa8c8f065702ddc0c3a86d1436924c9d199c0668025a019d819ee06ad024922c39083811e60800892e5062a1b410da486650334033bc248c8cf7035681260095805864249210a8242c24b90c8c861c4fdc832f8193e8db646dba1994199c06ba035f016f10930170e191c8710072f844d452b41005125e88260413811b811bc08df023801298129c0771020808168173e8b6e02d720a1858722f1c30ec82390a620532075fa3add412c93f04392237180e3a06300b43209003180823d0a3c90fa49a8070d8567818c09d043ab940e804c1024b237791bbe86f146e301b900dd20724037e01c3840f4205b075fa17452794862e062f95b689f803add204c0530075fa18c051f41304092c8dde46efa1bc51b8c06e4037481c900e1c206449f803add0a600ebf42a49fa082e8a816c1d7e8549028f2147109a805e04317141e8297201682e821b010d8486c34332819a00cd206c506db01ab41b4c061d430e28125181c05da4fe4076982e821919193e86110fd722f1c161c1da60800892e43232327d197e056044ab815210948847424410db6386b05d04e12a19940da006d9030ea18710c7c863d45e3017c0fd7417c42c344878173c9c254fdd26f700cca1e6d2eab064646db04b190aa2327e3fe6126c45cfa19940cf40d57024a22cd85874178118be19062b9e1d860e3a871e46e301b901cbe072d087d019110c8a8c5e3f7b0bd73f7b092e4323212b80b187eee0c8c8c8f3a33092e49129228849721919173e8b9e42dc016e4248c8665033881b4008cc861c425b032f82b8612920d8086c24361a19940cd00669036281ab41b4c425a0c8c8b9f49150b9e836823699261086650334816e00b7206c324d104004497247d83fa211b046db21b710dba86650334033580ce20ccf034011eb8200224b90da08da74332833580cc8067d23ef101c0b0d05d04323218750c38861102f88327d0b0c8cae0356a454c5cfc1745287a4d52195c16f238562e7e0ba08646430ea1871262406090fd7218440be20c9f4bbb146f82e8219190bb49ad54362a32f896ac17451bfe072d0274219150c8885f9267b09c63e6306300a3d0401429d0506ca31c10050ba2898f0264013240eb4078a03c603c7d0f2404c10f9c9f8e8607818248d5424bd191c878e450f07dac0c3a861c4faaa4c480c0c060903080471408ac078442310141508d010c94707a1c291b8c06e4037481c101bcc0718039801c7009ec84a942c402c9d0a980b8e194f040042e821b410da486650334019900d8a068c03568718009cc9e9902ed213700be8081e42bb10188a33881e89e6061d830ea4f0058f424bd191c861d430e21818181e060903080471423988784438221c19142e0dc606e781bc81c1c0e5f037c014110ac205560557012a5194e88f605bf04b18300878e8200224b9269613c3446725068089c456a0b120b5e0f7b218040c000bff02fe9f2183792379d0dea8dc6037301ba40e58072607331efe82e8219193e0807c403e601f540bb486c5436323639086406650667019a0243c06a2035c01ae80d7c06dc02d682e7d173c935f4f7d016f1197c1d0e032c056084bb025dc0ba087cc0814a49302ed417450a7456ea1bde86e61c7d135a45bb9ed0850724310398474b53afc7b0e086464f20bea0bef141d0aaf194f0a97047b1ee983232327d182e8db643328d9682df04b1846384b986472397c0e6c4dbe0ac086603a1d17a03db5092e46d324cd90cd206a5036187b202b0424b90d480d770361015810b9c895e0b79064648de07b1c0c8c8c9f449721919197e0cbe02b024ce112bc173a191e0cae0f0097a0822f085782002174108641ebb0f41a1e280f181eb60f1d040042e823b1c1d9c0769490f07a910ba41e680f36a19940cc806bd0f54a1b490cd0068c03569da382e8219190c3a861c4f3a9dc382e82798c3a869c5a0f4c818753d2485e408de22739374619f60da086d24332819a00cc8068c03569d918497217410c8c861d430e21790375089ce465f032fc0d1885ce4334016f10d4851f2080085d04f3b22b7815be07c002eb01f3120308d574332819f4237864f2243c7982195c061102f90173909cc868c433407438bd0417411a2c06d00273217c830e41741237892db433ea17c8ddbc1919191e064a3c950401432322878115e043c043f010550dc486e54374237180dcc06e906fb81c100e1a07020727077a5191e064a0f0a078b00c3a86d04368a1b490cca0cce0334019900cfa0688034b034fc0d6806c506d7036d80cec06820687035b80d1806ad035c81b68237809ce427325ee10ab0697a0ba086464607032bc195c05da4362a1b191b1c86c84332833380cd00cd60340834580d4406a0067f019a8139c84e648de0690c2b0417410c8c85ed0f00018750c388caf0657017c809cc8d164346219940cd0067d035e81a90237805604e8705ce8200217410ba286d04369219940cd00664034601ab4139c84e644cb017d009b8081e42670107420300f6742a4817810c1c13e6080085d04edd877310da086d24332819a00cc8068c03568273909cc89960ee70750d0be804dc040f21338083a101807b3a11f40a920a6e03180a3f82e821748c9e417410c8c861d430e2770d0ba41ba84326032fcc2cc191929061d43460ba4ec80c220d964bbb0c9f82e8225d812ee1d9e0ea1a76b80c3a861c460ba17c81b2e84e646670d178200217410da086d24332819a00cc8067d034601ab4205293864273217d009b81c6c203105d042e9017843b1e86d04369219940cd00664033e81a300d5a102949c3274dc273424b90ba08646430ea18710c0c05e408eb2273913ae8d16427d019940cfa06ce025221930613c1005125e85d1432321db40f2407ce032481f5538101089429d012e80aba0a1e0457810c80878087e020aa1b890dca86e84a0da37180dcc06e906ef037dc0e08072c07338379c0e620e4e087d074f50bda0bb602fb019090c4a063003daa26b83a86899e04e72345d0d188cce033401a640da4051a430ea11c40c0c1bd3092d05d042ed261ec0d8a861d43329bc882e8a178127c0860e02f48153099d410010ba0899f05e7045dc40f424bd08c00aae0254a2a5c2b6c24b90c8c9d2642d902d980f9c1bc70b991c8a03e61d208360a5204361c33381b2e305e0c8c9d004647819283a1a1d190de38b9f849721919195c0658030ea3699264e8669035281b0c2bc41582235024ba0c8c897608de24c9c0cfa867e430ea1994199c0cae036001af80b8617320c8c87c40e78225dc25b691bc433ea1a010cca0cd6035d01b000dba05bc064fa32f82e6424b90ba086464e69219941a2c06a2035d01b001b2c06d005cfa2e790c3a861c42de2305d197c095e02e901790193e85604272236dd09fa0cce06cf0c2789a68dd786e3071d84972191919be0cef033e81a100d100696069b01b141b6c0c9f4e5ba70d4173c86c14361a1b11199c0669066b035d81b4c06a602de2187112bc48b60800892e42e821919173e93080360a1b090d88921e4de8818750c388cce033403358197c065c065f830980c220699034f019b00d1806a602ed215810bc80bc60a338139110ee845d026ea20bc391e849802a201440a49c24b90948854844b7a148c28cc17410c8c9c1d0e04071313802864a0e3d219941a2c0d96036801875182e85e4021909ce8200219900d8a1c600e35a1b490cd0068c035684e1909cc8b0e42c322158083a207a0ba0861d430e2717d0cd006cc060ba1790178e138648bc8b0e8a85040082e821a300d5006ad0df9138682e821ae91aec86bc4332833380cd20664068b81b440d9a1386430ea179060bc24b90c8c8b9f45cf27105126c064a09d9216f10d468cce1aed092e4323270b50cca0db60e1aa323c195c0658093da187512dc43fe125c8646464fa4919197c066004af043fc30e4174137d6191a0c8c9c25433281b40380c8cae0c3b0db6049721919173e8b9e4dee0327d37c049ee080085d0432322b7815be07c005d38160d1aae86ac4356a1994199c0668033e8365c0d8406d208de0187526982e7e243c843937af05d046cb01b400db213280c3b05d048de24b6d0cfa8cfe4332819a01a2c0d4e06ab81b40199e0d8e09c3218750bc805da42f9017c429320af60b07041d161d0d1606cb01b400c3a861c46570305d197c05e4064fa49b49c3425b80cac17a048ab063e8323232f80cba061c48b5863d820021b01243c866537a51bae09f30436227906c04dd6921e87aba285c3d3432f8613c16f10cca1aea0ce290d724110d96182f0432243d05980457846985cfa2e790b7005b90923219941a2c10bc4273226d885a41b005cfc14c014bc3d7e0cca0d1609cd05d14647218580c42062205db81814321c2a5c893419940cc849060802883e092d090e092d05d042f203038139c978a43328d168200217410c8c8b6e065706e5d09880f2704e72327d2eec345a0ba086464db7813991a2c8d17434621a350cca0cce0334019a40cfa06ce06db01a640d84067c064fa30f80c40075403b801e541f2c0fa603ee8175436ee9b784d48927e8db8102d83bf24f2c125c9b700252212a82b7a6d020aa0309e0ba085f2027e86da4139c9ac81a2d04004497217410c8c899602f206b550c3c0c3e031001d500ee0079507cb03e980fba1b0103bf26c7836561b3f0252212a816ec1b43433281990103c84ce026603db9182e8a6e023e81b310cd0069a02d81a13834c056f4279605b0344104004497a19f519fc8665033401a60199e081e49e581338099804c105af83db90f5085490ade855b1094a6882080084b2054f013750d128cce033302079099c04cc026083db92adc1ea20800892e420102158361e849804b706b201aae06c005cf23eb90b50101842c51338849724f951a7e86a04332833381a9c0d57033f012910b720b76057b016147d741001125c9ad20d718129116ec04ac0d750305d09981af2421484f95092292d71a7f0400440f219910ccc86650667019e80cf066e61b2c8d9743328333819de0d3f067b1a908200219f50cfc8cfe4332833380cd0067a033c01a80199e13e5040f220dccdcc17412382191a0cd0363a125c849804b70259c359485aa0d6326a44baac249d28be2e7a0cca06ce184f05bc46bb23338b71c1001125c85d0436821b450da48da64332833380cd006690332033bc0cfa0688068f01a581a7e06bd0362836b81b6c06760341034380d24069906a781b5419ee068c035681ae40db406c304e721399211204c404cb066dc33d61a7b0cd00690d3518877e4d48225b8173c8b571f5d092e425224f94095866e60800892e42e821919193e927b45bb816e012dc096705cf2697509228837023ca2079133c4766125c848d0cff22d3c34721a5e476301db01dbe049c09d2861ed099a099e03ae23af914dc0549023e81304143c0630051fa1c350e1c8dc603720397c0e2844023486840042e821919193e91e7093da2ddc0cac05b8065701540153c05110b33069250ba40bce026ea21580b0a64360ba085da4a6e017d017ce0585305b040044972173912dc04a449f282079106e041a12bf1a2a080105d0432321878187c062003aa03b780ee0079507cb03e980fba05d509e58689c7d74233908cc841a2b4b092e42d4056f4344484982ce5102d4d0991a78200a24bd0982043c043f010550dc486e546e301b981bbc0de708930496820021005125c84ac028c03db9098206300a4a83df90878087e04db01055103c86e24266037180f50870d02a48a3f8200224b90ba08b9e45cfa25b8274a19f0476f02e98205a8b7602dc85ae07d74174124f6987b45e702c383b441001125c85d04323210281cec0e8e03a501d401d4c0ea70201820380934049d064fa4e940ca805da42f0813340bc80bce04cf017981cfc93bf43a1216e00a9204790cdc81ce108fa0a6e0ce302c383a641745169e0630051fa4fbc0e1a870e42f0237180dc80638072f81cb49c5412450a4812160c8c8c960647819780cc0055202a882a7c0b9c8b9e45a78661c334019a7439c22d5c3a64174109d4199702ed217d009b819753337040044972235811ae04910ead092e42522650d095851aa0800892e42e821748179c05e6026ea18f0101e0856021481291203005b90256012442d6c1001125c85d04246865e40bb484dd45e701798101c080f042b040600c78643e0ba085d202fa01370cb3c1001125c85a805ab016150c50041d040f22bd911ac046c058b044600a30134a32a684004497210281d1c075007538100c093407444288814d40982074c42d402d5811de06280a4a814603a141001125c84ea0ca2216a016ac0585431401074103c8af6446b011b00b140b1628bd07680200224b9103c84a44267016e418ae60b60800892e42e82191931d8853c02ac063fc321086d043692369930f686650334019a40ba80664033e834fc1b5c068c035681ae40db406c304e721399211205e404cf82f380bcc081e426c826d810ac10180c86a19780cc00552031e01739173c84a442dc85ad8bc524efd154c85b80bd095f98497219190c3a861c465f856742b4816e3484498f18200224b90ba08646456f02b7c0f9c17e2030ea1871197e159d0ad205b8d199c0db7064fa32b82350173a080085d0432325f45192e064c064786165319e901a460b01b410da286d246d321994199c066803348359c0d1806a504e721581098804ee08f3a2b780ae02c7a080085d04c5ba15b815bc0adf074b01f081f3c07a54bf1019190c388cbe0be9824b919fc06a40361015810b9c854205b702dd8c4dc24b90ba086464c38861ec0c388cbe0c4c027391a2c868c4332819a00cfa06c5035201b080bb4856042e7239dc0f120f1703c881e050a84095e05b701291096404c12ad904004497217410988121e02ed217390d8a86c646c721b2116ec06650667019a019ac0d16034e81a880d0a0cfe0335013990ac084a44a07020790850042912df040042e821b410da48665033401b140d1805da426209ce849721741181e061d436821b450da48da64332833380cd0066906af81a781ace068c035282c3c139c856045e702678163c84ad0a9104004497217410c8c97e80c07a1750243c182c436821b450da48da64332833380cd00669033201ad023ce069e06b701a300d5a06b9036d01a94139c84e642b02267c179c099e02f3020790a90885604af0255c20300b9f42e724f040cba063c0b5b092e42e8219190c3a861c42f2032f8139c85ce468ba1a31199c066806bb01a900ac0895e02cd05bc86fb81c10135c13e6125e849646ef2377d1b8c06e40379037b88b9c1001125c85d0432325dfd2bc284c40262826380810066504e72337c19de067d0342034d81a2e868c4667019a01b2e0ce6035201b480ac0861d430e2305d0cb80cbe06130277c0a8c052604670129108ba048412df040042e822b7815be0ba70bf0a5f4c369418752fb609ce4347233581abc5d9e2fa8056044ef0305d1b2e8cce035617678352219a00d5a5d9e080085d0432325dd42f368649032505e810cd00ccf067701a300d5a06b506b781ae41b1c06d8036d0273909cc84c30bdc22b7815be5d9e080085d0432321769181c099f05e7026780bcc061d440f23699136c08560334840600d4a0560432c02a3c261088ee09e084cbc2d6c19190d4806d202b0232bc30ec17410c8c977d0bca21e200f2005d42ef105d0490f042242efe978a4332834580da009ce42f2061d82e8219190d8a0db6064fa4ec9288686a442f2019a00d18273a0ba090d82bc305d0432321f000f9c0ba7064fa57850cca36da080085d0432325d882eaa8ade056f81f000f9c1766064fa36d90cca0d57080c07cc8304816e80c3a93c0276d040042e8219190988078803c8027391a2c868c4332819a01b6c06d22e6905d04323248782112173d02ed2303c0c3a9443036821b450da486650667019a01abe0db606b381a30161e0c9f44e7216e8179c16360c8c86c546c7219940cd006a2036801b70276412800c3b05d0432322ebc0bb0061e061f030fc0c40064d032701d501f2c0fa603ee82e980baa0648064b05a782e1e102d433ea19f90cca0cce068b01a740d440d66036805b8c139c84e6430e21581298857862d6885580ace856902dc68cce068f81a480d320d9708d3a16e416ec092e47d72170c0b9c84ac0257014601edc96e54b7625b4809cc8d164346219940cd006ce036901871184e84c102a7149684e7213c10d1884ea4334027dc0da418722dc40c17233d0d9e2d6d0400468701a641b2e0518060b8537009a4861d420101b410da48665033401aa40d5a552e080084cc04cb83db90c60047d0b6185ad9199c0666040f226d81efc949042449614820021b391b3c86650667035381aae0666057b0161510ac207a161c841d15ed0d17036895948a8b057852c2e06650677834d80d7a092e4a498170c1efc85ce424482578291885604351a5850292a0cce07b721a64b1bc24b90964049807d72589d0b50166342c4859c8098204014497a1745191c86160a9e01ea10878087e050f010550dc486e546e301b980e080e27072b8379c0e0407310254a43e8152e045602b6a55ad16fc13e04653a2ed8155c0c1f04eb89ef82ac02a780aa00f7e424485850292a0f6e4b33233381b3c06d12ba50400433b01a64ac5424b92cb2959d054f025b81efc85ce4244858502c6456d22bc286650332034d80d9c160807bf212240c7416140a4a83db92c6a8cce034c81a781b2e16370a418305c0ac0861d4aa501b49092c866806ef21a301b8c04e6470b01c40135e051214af099702a18a2f82002345c0da256b20b7885c806bb21af1266c0cce0334818751a2e06cd080d8c178200216682bf216070af2a19940d52161705cfa16f11aec8cce068b81ab009cc95b30b0d06c14361a51eca40c15b0158e141f4379237991bce8dc6037201b980e580711070b95ea8aec892e8260854f02b640b9f436021b052b6086650667019900d52069e0afba289c2a4424b92b3a578a0800953c0ad901ea1173e86c24ad8219a00a84155f0346020792948139a0c740a564321218c028942fbc2f0424b90d8015e144b70b9e868b01a881b2c06d004e7215810c3a89de182f15d44ae9812d0184e13360c390a9e149d04d80a4d0c270c3904014895092f82e8a37790de28dc6037481c901cbe0e5e087d01911227406390bc1067d4883867e826c018042734317c2f04144852b411c408fa05181edd10fa0322a31780c5a141e0bc10c27186f14951edd085615ff153c0ac287a883622567419ac06a60ac109ce427321871099c0c27426c881e826c948e8214081e835ea35fd0cca0669068b01b401b3e56520d8086c24361a19940cd00669036701a301b4c04e6430e213f4613c19f50cfc8665066701b000d7c469e171c12e6145e8518441b88ef83328664825b05ce85b70537d0800956d02b021a890d4886a54332819a00cd20664036701a301b4c09ce427321871184e84d9040f213381edc85492ad90542021e01005125e887e020aa1b890dca8dc6037301bd81bce04a9447b14ab8200210082aa28cce034c81a780a90940e04e7214650d1c841c066b03578aa6410011a2e06ac04e7210741f5c8aff0b0b04004200a24bd08e2047c047b014650952940e06f3a20790dcc042303728415860b040690da086d14369236990cca0cce0334019a41abe0d67034601a94161e056042a10150c1edc951a45b70503c0c60047d03d022739132c04ee051fa2c791c3e8ae70374838fc2d1c2c7d09dc09ce022087a08a8581ea1203486d046d3219940cd2067d0352840b50a8c158209d85426086c4e0a125c94e00a77817390d8086c1436121b110cca0cce0334033580cfa0d5f06870359c0d1806a60816a2c3c0ac084ad02a20163929b809ce29bf0b760816a19f50cca0d16034e81a881acc06d002b021871088207a044e72531027345374281e1e8228d82c3a2962536a0800841d09a50400449721a181a2c069d0351035980da009ce4273215810c3894c40816a2dd8095a05440269210740b1c8b0f4a5786b08200219f919fc8cff4667019a00cd20d9e066781ac8184e8b0f026c82079083a041a0a0722dd82c743338333419940d7a170e199c06be0b870400420c04d0822b04b1868ba1a31199c0668034f01a909f8c26bc09b209b603d723df9142e0489031d02a9c0a58932d2845040042732106027243df908fa0630292105264527226d8241c12240c744fd6281c207a288012a6125c948302b022578205a867d4332836580da051f60d4686a54667019a41b2e0da6060b861d84af0560836121b0d0d8886680334833580d180da60353027390c3a89de0ac10d5703600160d0b142e7e0852207a090a12460e1c9226092d115208010576103d0daf18cd134f0ba1087e021e0415831a213609f94454c67bc146013cc134a09248494452f84858200a4ac010fe043d082b08e704730c568296829bc0f0a88e6145d0a5f289b06ad0b070400449721741098a098e03c401e4009488a9e0240852589d92459088a41b98384418e80aa809170a59072449a4a3718198e4dba125e856402aa8155026d612a60de412a6136c0482149f0b6f23af04014388050890a588a27047f8123009228415420b047983720373c0e22070c28410e16038801448295448bc497c32391cbc0e6626a714190ba3044c119d06e2437424e7522228dc60374833180c6c072c0727133e8a0513938266013382a4414b80a8615820ba286e24372a1ba11b8c06e6037481cb00e620e4e087d04fc00c88939d4322a18d899ec4e4d0dd092b04374839389f844e4024b44c903964179851744e50330c15202b0440582e8c32390e48872646e301b980e580731087d04f34653c1cc49c5426d809b22a9a156e0530062b13bf8200a32390c2c043c043f01104082a86e24372a4ac11b8c06e6039481cb00e620605487d0329d18bc0c6e0c8513c0163f053a0efd0dde4378a37180dd20e5f072f110a84cb937c89208466837306ec82cc8b3e88b106d1832321b410da286650667036d81b7c0659193f06260bb5040042e822b780ae01636125c8646453b814f02b0410010b1a8836163f0c4f02a285188200224b90888088e163f09b7026d0aa68318064282a28a2e8513051e82d0a191525321c7a191c86e24372a37180dcc072c03988329d21f44db20a4a18d208028440021f041586ef21bc51b8c06e9072f8397821f4190a125c845004ab10f782002273909c88426021c881e89270273924ce099e0a91124e139d054309e3089f09e505d143792379d0dea8dc6037301ba40e58072607331361829c92bd83310ca7831681cb0322c18b4322c32390de486f546e301ba40e580e66099f8640837201be825cc178121f44cf20d80135a173f12530927121e86e3072082e8219191b2c06d0061ba17889a6418e02f04329d21f406360c890dc61cbf0bfe02fe05da8372071a86570c1788b2244b8920c32390e48872646e301b980e580731087d0329d18dc19120c5a329e0c8a8c5e0bc106380c890aae194f05bd196d085609cb06ba036013308368a3699199c066906bb01b0c0b78173a0c6a18f20e20871146e301b901c4e0730220110cf182f06d049842199493dc3718388430980aa227fe125c864642dc016e4193e84a446131290832321b412610866502dd036d864fc46f05cf432f85cf4303c96e419190a100abf05cf232f8184e8c9f46cf233386dbc1b411b4c86650334819f40d8611bc173f12fc05cf22e7d16ec05ba25e905d0436021b0d0cca066903628369825d0176a125c85d04323249190cca06d00974017691b1c8668067f01b7092142ff8181e186a16ec491a0b74060905cfa455430d411887abc15b0239e8641494d06f285ff061d855f846f125ac1872122e295a0cca19ea224a19f6222c2e7a080085d0436821b490cca0668033201b140d5a081e42ed210d40bf80afe0b0d0646468f0349c1b6c04e9064fa309827f42c3d0cca357e0dca86e8437301ba4954c1b90390c1005087a087f03e281f581f5e074d020aa1b890dca86e846e301b980dd2072c039883938951c42350b5806c5488b0b9f82e8a3239222290fa031c031b80c8a85e043160ca786e3072c8372072d82208ef68497219190b740b7624a50b9f46570c9f85ef066182a909ff8200217410bf80bfe02ed21b150d908665066b019c40cd404654233220b810ce207a0c12327e151c13c6125c8b9f425604948497219190cfa0db608e804a483322333d0cd486650334033580da006dc036411b088df0ccf82d5047ec173e85b809230b9e82e8219190a6411e74332834580d4406d004e7213990c3a861c42f2017c80c1409de02ed215811b1c8cbf245905aa247b04a4464fa1a0119ac1b7622341002094890061b1d0612061301769181c327e0a421446125c8646433e836d823f01292080088660437081e885e91cf8497219190cc88ccf4332819a00d800cfe036e047ec173e8b9e48fc84a4833291ca825f025fc254c32fc2b0419a00db8327e0b700cbe193f04a44473849483720ddf8200216a809288927423a8120040f41cb0321c1b010cca06c508b2120f83340cf7836021b0d0cca06690362836d81b4c46c2124e84b4173d047d092d05d0436121b0d0cd00669034603698900c174119cc86744334033580d180da70273227390c3a861c42f9017902ed416a80b722e7e0b7005c2193f067423d70400449721b151b1c86c84332819a019ac0671067f019a808cc88ce444b811348ad410010ba086640362836d8236086d2433401a30139c84e6426601334103c84dc0bb51164236105aa173f08af050f027b913de8549135d05c509730b77193f092f44bf01300254c13e10acc27ba0da0061d430e218200c1405d0432321848184c05da464fa36390cd01b720b742e7e125c897604bb84a4833ea33f90d0086650334033580da00d8e036e817410c8c861d430e218200c1405da43088c9f84b705c382e185ce8200246690cca066408cb220790c100436030ea27390da486680d19040048c105d08332834584e7410010ba086640362820790bb48436026e02bf809cc8d17434621a39199c0668066b0353c0da40d5e080d1030868b01b40139c84e4430ea1871086c05f2030411308347233586af4215880c4150c132e11720ac104b1095306a24352219940cd006c5034604590272445583694435c35141994199c0d1e0349013a8278417410bfa44a2199c359e0d8086c14332833381abe0d6705878b1f8252222d840f44458362c1528258c19a036d436990cd21b0e0cd01b0a09c88426139d0a9713df06c3173d0665069385008200a37791bbe86f146e301b900dd206e2038703978082a8642447b82b3c28f41005202824be0cc8207a09b4430e191c90fa0322a19110c580c6f194f040042e8226dc136c05da440f21b2119ac19aa0dcc073121f5047a047b901285ff85da887a0d17848704a9833286d08200212f00ac086a24352219940cd006640346013990868086f103d0c16087a901a833286c0866706948352a18750cd2369a0dc486e546e301b980e580731087d0644887d06458362a1b190cca0cce036001af80b862e7a086a0438103d10fa0adb0da642b0219a4352c12a508c04326191c8cc706630ca782680a2e887986be886889e686670692866706c68497a37591bae8dc6037201bc80e0a04a9454b84f5820aa17810dd086e91c9d0dc60e490a9709f3045602ab04a98201045282e82430d0c2405f4030e2160d0da486680d5b05da433286c58278213c5182c114a09e2861d434923338368c2f1831f412a513ae86f446e7870382fa85e08497a1bc81c1c04a942ab050383720e0f83090187109fc86d043328d2786e30e0e86e306f286ab836580da00b0e484a015d015dc0c170c3504004362a1b210cca0cd606ab819a8161c8aef103d040042e822c390b0c90a302f8820790af0176a0ba0866443352199419ac0d57036801b200b0c861c430ea17c4178e176a212818720da018720ba08b0e42c322bb80be2176a1bac8dc60dc505d045fb817f82ed41180254c24b90c8c85b205b305ce8497217410c8c861c430ea41d5178e05da4308817c40b0c85a8057b216280b9c8b660b8705d042c2a17c457fc10010ba084410807214282048104b040f219910ccc8ccf433521994199c0668066b01a181a2c0d57036801aa819fc06c80814a40b4165c0601030e2187520a285d205e382bfc80c417410bb485f20272a13990a60134a080085d04220840392048081e43322333d0cd486650334033581a9c0d570368033f80d9010294597018040c38861d480d01820205a05da42f8840610b0c85a815ed092e4323219340c9c1292125c87d503e204a482e8a17a826b410010ba08ade056f81f000f989005480c219946abc265c4e741658182c1876165c06010b0b0604030185e0822a822b8082a84a94372a1b986f3c1001125c879a079b83cf8103c84a44667a19a067f41001125c8664033e820790f9c1292

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17088 21183 == neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17088 21183 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩, ⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩, ⟨(sz.scPropC 6 0 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 0 (by decide)), (sz.scIncC 9 1 (by decide))⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scPropC 10 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 11 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩, ⟨(sz.scPropC 11 1 (by decide)), ⟨(sz.scIncC 12 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 1 (by decide)), (sz.scPropC 13 2 (by decide))⟩, ⟨(sz.scPropC 14 1 (by decide)), ⟨(sz.scPropC 14 2 (by decide)), (sz.scPropC 15 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 2 (by decide)), (sz.scIncC 16 2 (by decide))⟩, ⟨(sz.scIncC 16 3 (by decide)), ⟨(sz.scPropC 17 2 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 18 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 78, 86, 97, 106, 113, 128, 137, 145, 193, 200, 207, 213, 215, 234, 249] := by
    by_contra hno
    have : (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b56 b64 b68 b72 b96 b100 b103 b106 b107 b117 b124
