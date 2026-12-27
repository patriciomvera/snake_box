import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 114908697059469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 114910844559503)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 18143619751945))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029)))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236565)) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454287) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 87046200935750735069642768)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (leaf 56628540137479)) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005875298439)))))) (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 103915460010125)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 64325524299827)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 64324987412501))) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 64324987297813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (leaf 103915996995733)) (.fork (leaf 99517816152213) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)))) (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 97926090784102505085681668))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 48933166964805) (leaf 40136939708425)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130306960629957))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 52232238784527) (leaf 52232104534087))) (.fork (leaf 43435743043599) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 123709085556937))) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 119311307415701) (leaf 121510330671253)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232775720983) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (leaf 122609976533143)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 66526426882121) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983244) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 1826911)))) (.fork (.fork (leaf 69825364418639) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345490653)))) (.fork (.fork (leaf 141302345490641) (.fork (leaf 123709890961617) (leaf 141302345474257))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 57731273482279) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129722499121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 140204444672231))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 136905775308983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528440164409)) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8523833451)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768221) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 154751987681179281534091488) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417)))) (.fork (.fork (leaf 4276569) (leaf 4243805)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4538781) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4538783) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 4555261) (leaf 4407807)) (.fork (leaf 4489727) (.fork (leaf 4555263) (leaf 4424193)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 117661435084876) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x800d8484206013241e8e07aa07aba3d6897a557360930d83f4467824ec0eaa0eea078721e240f195eaeb06a87a203e603e681f4e07d447d7160d897a43e7a164f51baaffcd83043ac01e900f615d92b0588ec703b621746bc6d609d1dfc0f0f42e892f483c0d60910ff40511ae0b582047e321f940fd15eaeb004581c432295eac7fdd604c0ff807fe03f115f181fae8ba7034901446b34d5eb8b0208770af57580e47dbd7abac0392f480a22570143f723cdd0bab5a060bac4bd203f601fb80a235a921f8e0ffa65e9017447ed417d1af5457ee43020181418b60ede078b03f1c1ffe57c303cd32f481fb484460288d4a8abf3a3b580f0c0f5603f001f84af0e1fe2afac875a03bb03d180f4807ac43d81378daf860a1f028803c791e7484c802a2811148b8f349e0802d7cd441703bf81e3457c325e901e05a8f74b9aaf840ffb03f103f18af8607986be2a2c9e69754ce9088c3f5e122f5e6e0802d7b9420a83b1c0ee257ba65e914f603b355e94757410050be8d7b04577015e815ec07ce03f412f4a7ad55e70af5a8fceaf5757ab65e907ee8288d70183ac03b180ed40edb2bce4ce6abcda3b1c1dfc07a403f001f891f8e0fce0288d6db8593d38b8200b5d8d14ee57642b8a81005af188415025301db11dbc077229f722dbc97a41d9a09e2578543f081fe10ff40ff727a157628200a17d1aef4857a057b01f381f8c87e503f4130a9164f3d6aaed4d77147d781f601f6e56ce65e9014409e163e7eaed28c5b034912f489cb88b670288d2f8a5e95761a5e914e2c0fd807ee0288d6be8288cde38288d75fa5e90fd6a99d222387ebd378caeae5759462d81db80f155c4aad048622aead07faae0b04016ba9a20bab89c17d10ce2d7234302018c418cc0cfb076f03fe90d244bd202a008a751fb4ce7806d7a3e591a6e06ac08a915ce016de570f044701454ae62919f20710aea057595c9016de4e5c444715ca40802cd9346f5a1ba81c34072804f73005c80bc373d0dd00714195b1348c7b742d9e72e41994ae3a076c034912f480a8157420802869225e901500189c559e43b3210569cdc20b809480f16ae0f07e407ff15b483fe410050ae84f0c437501ba41c3407281906be8da5e914e2c3c0c3b580f0c07f847fb95be10ed4078503d501f800fc207f907fb12f4aaf741001adda840c03ba03d1c1ebc4bd203d2b4f600f1cd483ad030be76b72a17f01f9e56e725e90fdb859388a8e79c41001adb68408020503b1897a40765433281a48abef594a17ced6ce45fb01e200fc856d203ccb2f48a7b01fb297a407ec6b40a17567b855af91dee0f9b03e715a09ad84cbd207cfb51f00d240c4e02a0558d879332f481f3e85d6a65b56ba4593933900c4d5a02080084986b522205c08d0046903bf02018080c07806b4135aac1dcc85d62317d2e6827895a9d0d3006d6453b069e06a7951faacc55a7d15dc0fba6a3e01a4ab01d5a010c44568403ee141d9ad2a84f10349019940a81565e0f2a898f114ea1a480a8a0dae434d01ae8088a051522a4a40090bdc0e964c29837382d4a3d9ea8d6d509a717567facfb0692abef0692ac8904a603acd4268349159e5119e0785accd567643aa03baeb22419c5ace68cfaaccd566643b501ea80fc207f847fb92f481facd5f969e1d5f7aafb81e61111d525eacb6565143ba03d1c1eae8f5a25e901e95a7b006652afb878e8200210201d8c0ed7476d8199497a455f7267334f603ab5593d0efd5912ac96d6436b2221744787559111dee0f0e43c481e3097a453e7ac870665ac83066526720100117ced61a457702bbc0af20efe07cd81f800fc48fc707e701320ac368b272b1622d9863e00f27641b81515904558710b9405cc15d423c9d93761d72241b8bc7055c2c96902b9023390b683bf0044f275482da2adea70587dca5e91580cac188f1607fd23f69ac22088e2a5b879a85b791c5116ce10790dd1d5fdab0401e041fae8fd6abfd56060787d604ab0221292a37557deafe43bfc1f8c87e507dd357dea43d57de433441e29cec2238a92454a80f310ff72a4b0fd6848b81500abd8876a03d501f840ff087f907fb83f590ba3420617ced5d045fb83b681f5e07e407ff02fac0bf007fc43f63577d189d57462956abea1df2836dd1b748698069b834bc0d5055d158eda2e5c16de55a01fd705d1a06b55cc47a383d5da8dc1e96ab4207fe076b81f541f8c0fd7427895691453a86d646d7a1b650d300d37069d8353c0d580d3a08a9156b9086852e642e501454ab5e8a8702a103dfd9d1c1f26a9b554b6ab58d5a3975f0f7f454381454111c52e6687b153680b9553fea8fa85ca0447533a8278d59e85cf1106e9735565d1d7e0ec603b801d950991382e10eeb0b60be886716ac6a18180cf807ee426402dbc111c54db822f04c82a9814fa4a0ec85ca2a3eb54010c444e78036b236b91b5e86d8436ca1a600d340d37034e034ec1a9e06be0361036fc0d7406ac06bd834e822a4556e028a9553eab6415080ba23e3aaa620f8e47bd354cd8e3e04340f4603d9d715c84ea02af01ba813dc874c070ba40081b9c0576438b01c680a9c0a2f1a9228a4560808656023c819b1147e247e150e553107c7354cd0868553807b3b550d0dd406e9070d039dddd5c37ac0e981002240022d9808cc88ce4b52a373816ce353e0fd338ae427512ee873fa055ea70d4ca505cd87ea8447552d83e703e7d0ba34cb6aa1055092a3eb54010c440624036b236b91b5e86d8436ca1a600d340d37034e034ec1a9e06be0361036fc1b3c06e50356035ec1a741152238b03dfd9d1c07c962e2a1ba88cccc71203f822d9e8bac8a783f141464a1ec54ff48a921ab11a6e0daf2a7f08a76a3ed53f58e2c1f8aa8fa8622114ea36b90d3406ba2a76817440f92d4f103db33829e7bd3c890dd44712293387f0a2e2a1ba81bd647162a72b1c480fe08b67a13b07b66a6f942100fe085b62a1754bb85b302d9ca85c46560fe105d10ffd097e2a6ba13203ff5535509901fe2a5cc85ca2a68a13203ead533d09903c3aa99a84c80fa904c8076b81f880f3086922a5e81f2514f454be07bfb51f59c36855a1c54b3c903db543d9c54ce2a532c91716080285f4632c21baa6ff4245ca95654b1462d81fe4a9101ff2a9508762077d81f300fc48fc7a9250ff607ff952207fdc19c5a9408671467b01dc00f1807da2a4907feaa4ba33e81db6078907d703fe90bac4e5a4349547aaa49a1da80f0a0fa7a90105d4a5cd548c42eb1521ca91452e643f05484879781e52a36c12981d5c85d6a5cd0764077f81fa2a4143fdea4042c9e9c753d850bac1e520f0c53b00ff105caa7170540a8f15479a787088f1dcf0b67a75b05d59ec3069225e9045602f2c546a6a3881fbaa12c17d1a8d8860604470174697354fa00ba341da0ffc07d507e3134b90a2a088e299d35168a8b88dba469b81b8419b68caf79ef3cf76335d45085730e2a50dfcd0f6037503dfd1cee20ba1d098e2b83db41001544e8dbf434c035580d720d7f2697b51050a8407c9447d832d87596aa3d46e554344375038681cee44161d0981f2513dcb8ae047d832d809bc3bdd0f6d542803db2419d16cc542e232c5427837321bb11b9c0dda039e0e84cb52d1c4869fa1fc21dbd4fe6714a0fba07ed03f580f4c07650288941d9a82e8b6605b701fa520f01079a7c105ca2a09a1f58714a3e7a0a22393f03c003ee81f3e07a603f601d94a7f684c80349015000a2a35e34bcb040090e9886ea03748710c76e436f4083c14f803f4c5b2c0d2529aa08028414020a81db10edc077129f5a1728a7de8b27714b05d10ecd4bd203b32223a969d2f48a7361d9a1f7485d19ec352e66317a2dbc0990441b1dcaa2e5c783c1a48374653d5425203c580f02d3d60773a1758088d4b9aa71f4e2e0ce2d3bc69e5233e819f60ede07ed21754099052f8028ad347a9e3212980ecc85d5a73753c247fb83f590bab4206a77a532d281cb4cf1111c1fba0b954e2aa76a076607ed01fb81fac508169c7ca6aa9ce94e8ca75c87fa07fb83cbd0bad42060ba2532d29d321e69131e044605b794be2994540e5a5cc84461e6f04a6076f01dc81d5c85d6022352dea9c794e369ccc1dc8111d4b7aa65a53922840a1320111c52f8028ad3828338a33dc111d4b820b954e220bab4e2e094c0ede044752e6a9c3ae4fc0a814e1697a4f3e20dd51e9219b68b9b0657a29c82fa219c5a682d34543188319819f40cfb25e903f6916de532842a014d39141e34fd57ce0a7e4977e2c2e06dba1b711b748dbb434c01a681a6e069c03528356c0d6206b6035e036381b2e06e4035c01b680d6806c4027c14d401f2cb2b64713a1c511b9c06e8037a0373d1934e87d172f4d1a1edc906746dba1a600d6206b90367533f834b4dec855baea1a9a123fdc97a5420697a54cf29a5c8b27a6754bd2299694cda99d54205a5cc1fba1ff407fe03fc14b787ebd4ccd0ff40ff7a103411727dc34ca122a405401cc1d32a83eaa1f601f6f468e18de478a2381079a631f813c40a2a509d0de6041e4a5fe906746dba1b711b768698034d01a700d6206b9036701b581b360d5e06378ec388f14530042b2029f814f607c147cb319c52052badb1f0801ba89a4a8deb04cf02339113c4fb615746f421edcd2fa437514b9c7bd63e5a1bd606fe30790a77297a815143cd543bc150e054203e0a3e599cf01bcc083c8cd7522a40b971a7eaa7e4585d3f4a09d4410e0ce2d2de433e01dc81e3607fe45b78132208bd4650a5ae8a8f03b001df00fa8cf3b9bf152d343b883c689e703feea59e876e03c513d443fe41a480a2a05110200b49f50890044c044d0226c094a075503ac83b1c0ed8840e020894a0114ee0ae60573815b80ae0529d4232217d10de88dea46f5a1bd91b9c06e803750375c0e480e76070781c481c340728039c8e84c17cc8b3b459d34820160c0b4f0593214180c4319121d9ed29a02a28eae823221bd11bd686f646e701ba81bae0e27073b01d040e50073902f92e84c150e0542059d23ae90ebcd1a905b38143887ac0eb748a90156a7a4411911bd686eaa38b51a0290b03c381e1e0f5703ea81f88a34886ea06f581bf8a452468a03f8349b00f30c3db9a8505401c5494988a4c88622a4cd0b675de5525f292207c9a37d0f9187f5445491aacd0b90d59522c07f522e5c69f88624114ea1b591b5c8daf436c21b650d30069a069b81a701a760d4f0362836680dbc0dbf06d301ab00da20d3a2697a16e691cc17d19b26cf4e437321bb10b080dce06ed0385c1c9c073c9e970400447d832d89d1c091f42e1219b10b82ce02420d02d6c0b0005ac63974ef90c1e13d0c3db429dc15cc0a8702a101514a32c8f7f43e4a1e61a430a29d436b236bd0d300d37036101ab28f251c048df43faa0802d1ab44678235811ae046c077583bf8103c0412025001288a40646371e0d05f462eb21ba80e500e778c9f0b3f0264147d114ee0a7e02a001de11dcec42d4a6221be90dd006f0038c098d0457d47c816cf478e453a86d646d7a1a601a6e06c203561471d0a8a0a8702a103b9d0ef0877a48a91f8d8de6041e4374651b90773a4548977e0c8746dba1b711b748dbb434c01a681a6e069c035881af00dc80dbe06e381ad00d8851c74543815080ef0c6c60ef551c5437551bc82fa238680e500e771d0982ce9167689ee42c23a148378837ac8532233a092a94c4437ca1be91bec8dce037401ba80de406f006f5822bd08ccd191117d51a3279dba3182fa219c518fc068e030f0c7b8374d198877b81e841f3742060ea80ebf076bb30709e76332420992188a6fac1ca01cef41fea10207d58e050b6628c822dbc787c151683cc19940a22518c45b787d4a84602dbc0ff80ed703b603c381eae07d503f1016d80d2407f068bba29dc0a800a7e053d81e611efe87c9428ad08ba88db42768a1c100109309152284181ed9a2c20ada454f824f90bcc2660432c019a00ccc206f25d7ae7881034ba1c020d0a46856382adc0f92854222e2a13a813dc86ea070ba1d301b9c0716038d028bc6a48865628a5085ad1a2e066a0db828a4573c4e8720ce28cff0326033f90cd8866105cb8fea883c0d3f5977e0db7436e236ed0d30069a034e01af01afc06c4028a9447122a41d4042ac82adc0f92854222e2a1ba80dfc0715074302f9d18fc068910b5a2ae85dc88c9a03db212a017f684ea04a7a18581176f6869b1e1e621efed0fb03cc226380a880515287b1422ca10c07c95d09944200f6cd10b470bb190870dc17d113dea88f29dd055a288288a766ad436b90db0869a034e01a980d8006e506bd819609ed4b8ea0a2a0a87287b0e2a49e8b43ba0dfc8dfe43750375c1cee1a635d09abc686274c9e827881454150e50b403e4b17150dd406fe03810387c0e2a0721284e8a7e420f034fd46dba1b711b768698034d01a700d6206b6035c81ae00d8850ce03db22ae815b48c6f8f150a0f02af013e0a1900ada5cef2ee4824c219c50a9c05764344934b50d0804fa1cef013e4127cbaae425a022fc8872253e0d300d3706db836bc453ad3f6a1428ac7284fa1a601aac06b1035e01b580dc8229d0dd18d3f50db88dbb434d01a701b7c06c41d704dada84e21a601b6e34fd5779229d86ab01ad80dac229d1a7ea1b711b76869a034e01ae00d883ae0056d213e0156c39de20eb0b6f1ff745c566a781ba80dfc43db2b230e7666cc073ca69187b6855d1342c56d541d99e843f5a74264df7459da15c8757a85865887092f437cb3c5a20cc19c5a072854c054d825180cf40f9f683522d9816ce07d144474651827881a48a09207b2451313dbc1e4cc62e04c781514a094d05b05b793bc07bd61f120be8862205b790fc86522892f61e502ced879c86e64376237381bb40e17039e027bd511f366a8e261f46141e4f590793318b8131e054505b78145463c286ea06f3837ac119c8466669e0fffc49741a489f708b6605b7d034a7accf35827893f0c09904fe5456f815c415ce0aea034b01a541a4e100242f603a591d2e874c474d237380dd006ea06eb8385c0e220e7e037c01c500e4a0e6703a103a380dd20e7703881404483b21e56122e4fe81dcaaefa916dc1c4303f4ac18869fa907814fc8d4a81b6e86dc434c01a680d6206b6035c81ae09ff48c6f23c5478b824c23d9d09f04a431c572e77809f23c2e049f2c1811436bc30025a022e813ae04880663816482e4c18889cf047181f1d4fe203caa15166ccd3665150e054207bd23e399cf03b9545cb82db80fd2907916170d3f520f029f91a95036dd0db88dbb434c01a680d380d5b06c70365c0dc806da03620eb80156e4bbb15b50a770264014549b328696080121d310a8006ea03caa1ba642e53db99ee004f102a013e980fd284c8028a8c89c93cc1c431df50dbd0772a9002273c136650a843e3a0990051527cb218889cf00f8e42a11366520048e9643a6237380dd40e170374839de38c4ee5577d49d720e218f0043746107808a90efa99eee9002516a83a591ece8dce1a7ea1bd01b6e86dc46dda11990d30069a034e011600d6206b906ad01b540d883ae077af4d9964b482a1c08cc8f7a66d612ed07b3c13c49eb33cda9ed28ae604c793ce83cac32ea1ee537e00f2a854526cca11140a2a463f0a77b2da8200a17d10af40af603e701f841f8c84c874bd4f3827a113d449e1ab37905b793a090d253d421f5f3c369e8a05409e870b3b66c9a40bc7274182113dc862116750a9e056d33090de84454916cec99616cf348e0ce28baf02ec0132016de4e81678b8bdf8573015d075933c321f6c0ff69e1b05402797a1f380fc23aaf04470132261353ca11f6c0ff607b7a2898111c4f269bf14f0b04474f1f8573041cd0dfc86ea0374839dc7426e2b60ce2cf1445d7817607b3c4f151e5fb3a051cdca5b074270b6f653b4df84573015d020e686fe437502dbd8f0c13226fc42bad96ac19c5152e054c054d02a6c1f5e04a10677819e80f648a2619bc8132016de0692277801f110a233bca0be886e64376237381bb40e4e039e3210a74122cfe771431f80a8445c5427501ba81bd6071507430286d18f6bc2e1447b364d205e385e0be8ceb71d0fa2e5c778e8fa6437501bc41bd608ce444f0d3f516ce0db7436e21a600d3406b6035c01b181b3606d5027c13b0934b686e64376237381bb40e4e039e0e84d90842f9d115eb9de06378bca875d8841805dd016916442860c0b01229d675a288706d7c8a75188c0624036b236b91b5e86d8434c01a681a6e069c06af835bc0d7c06c2035901b000dca06ac06b7035ec09f04e8d274703dd9150e31e1437501bc41bd60e2603a00233960ee089e0457aebb1083026ba156f386e093086681d71a2b1c9d08aec2028b21468981ec0ea0a62ae760a6146510fa3088e05b7814548c728e6e439c237380dd406e69bef0498671d23138453a8c46033401b591b5c8daf436c21a600d340d37034e0353c0d8406b2036001ab01af6115227271395908f808f60b9e824f99cb0eb8e0be8860403f931052323c2b1c153e5d760800bae34563814c514ccaec204e7a10a0247415680930a29d433401b591b5c8daf436c21a600d340d37034e01b080d8006ac06bd82b69153c05160fc810a0824c28a750c4806d646d7a1b650d300d37069d8353c0d8406de06df81ab01a7411522711a23d8127c8ab7056d3386c154d380a08008491448fa106810348428222105c590930a29d436b236b91b5e8698034d034dc1a9e06c206df81b000d580ada454f88a6c49f417466fc48a751b5c86d8434d01a700d800d7b028b4e00864d81960336423ec196c42821c340e770d31a27b909b409b646a1088e77b1040166f785f48200a17d1111c1045437501ba41c340728073bba288200a18b016de088e081c21ba80dd20e1a03943e8d8200a17d11334099b03ad01dd81e8c0f5603d621eb80f6204f126e62188897a407a642e89368d0ae40ae619b709851216627ae9b4a4dc9453bcda3834912f480f4ccda766d43368d150e054203cf23cfd16ce352a083c06e8c9b5834fd46dba1b711b768698034d01a700d6206bc0372036f80d880ab71ddbb2218833a36ed0d3806c43d193ad49b370f1e42a2cda3a5e9017443d35367915d40695069392f49da541994099005159a1546371e9f06150c1107819b290dce06ed01be40dd8c86e0a2b34a2119c8466503facce9ef7c245c9a8e8b6602db01fc13798107914e986e8c088c098e1a7eaa7e4977e0db7436e236ed0d30069a034e01ae41b360d5e036213581151c051526b2135a0129ecd6c437ca9f611b9c0e966455092f4497212009ac30f3e1bfeae3446ed03a6d915424fc095029db6386322a9ed6814549ab24d5a620b3353d7034f7ac3e4c12610950093e66a801f25743e8ab61ee8231bdddec64ed0df28df746e70375c0dcc0e76070d8e84ddd5d34d00a8a088f186381454119c8466669e024bd125cbe18305106f946fba37381bae06e6073b01ca47426f7be87b686fe437501ba458011a3222a5329697a43f5e0ce28c7e0697233f9286a3a9e0ccb342a1e3c8445983704451e8309ea824c231bc190c8db746dda1a600d380d5606ad836380d9c06e4036204505158e0551049f217985c0a08b6025ca16c508f408f70b1d0a9f5de34c9b421a132809a0487cc07cd12f4899463e7a08008692267da10301e8e4bd2265187a585f3b33d50bf80fcf25e91328c7edc2f9d99de8bf603f212f4899461fb2111c4c2a2673933a999d03eee97a407e945b73483859fcce182002102a5fd41001102e4bd20f0104f1266ca1d880fb88445031303c9d0b98d28297a4076503c0011143886879543732373d0dd2854006e701ba00dd40e3f073701c100dfc074c1d63a2d9c99523b955df521444379834fd5a95036dd0db88dbb434c01a680d3806b6035c01b10995c8a0f229183e3918de4c3d4563a40f87b3aeb801f1cbbad24098f7a914ea1b590d300db7885d0b9719eb049285b78c781233eeb1e0f484bd266dd34fd45b3841e5dced32590f484bd203d322dbdd89410019920840c07a392f48882e1e9698504c2a264221f300fcc07dc434901898990a85cc0288c5c3a1650f27834912f480fd8076503c003f6c1f3c0511262d03d9d98e885401cbd3210d0f2a8622982104f126389309c3cad31a1453a86d6434c036dc98d207e945b3aec685b739c39dcaaf00477d48c875765036ed0d3806c4262f104643f4ceb80775a0f8e63de0f7a85078e7c598568540027882d9c87ac0c6f08a9130f50ab20ac726262bbf514ecee5569fabbea46dba1b710d30069a035b01ae0481e233447c72ee99133c04ea21690498577e88a74190e9bcf06dba2b690d300551054f0356c0d7806e4049f214581ef4aeae24098f8ea6058795857712f487dd42c9e61152f9974741005983e17d2453a911b0d85040142fa3105d0af40af6177995bd859fc65185f3b302d17ec0bf707ad81f901ffc0665034912f488e2a1fb216cd14f6153e0ada429022add037c10019806840c026483d1c1ebe31f525e907a5a5ee92fe515dc07a41c830c7d41f7687dc45b53203a5e907658200a17d197d0899b02670301c2db88e1a470da1ba81bae0df70497a239820442ec042b0cbd1a5f28e4690d251526080285f442bd02bd808204bd207dd2bbcdd2d417d10ce2860606070323c0c90064903b803f3817fc060288250b27975d040142fa2266c099c08260b6e2385d1c368dce06eb837bc1bf40e2706fb828696522a5eb045d8916836b21a601b6e069169fb0ac75d510adf08012349c8b08074c4e21b8af910a822ec0be48be645e74a46829f3043820022f9d0cca0692031312e0d099204ca04cb0265c09980eaf03ac81dd01dd607a003d083d1c0f540f5747ad03d781ebe04c825c901e390b980511971d0917028892e350b9405158b8705b4240a1163514ee0a7b053f03cf91e7685150222b11fa5b6219140ce80edf03b883c5c1e3407b007db03f3c1fec0fff07fdb2dc01e6c898f1c9fa172896b6ab9e0a8005cc1af881321dcad2d6518b6076e03c503d6c1f5e07e403fc83ff80ff8cb60220a8799848b8263c727e85ca1572b20dc85871072882a4a6c2537129c196a484a425350f0f8338b2bfd175e05d802ec819f80ed40ed607ab01f840ff087fa07fb8263c727e85ca05cb01fd10b684b0a07efa14540a2205f44de6041e40a8a29f91a7eb089c1b6e86dc46dda1a600d34069c022281ac40d7206d606db0366c1abc06c42589229ec14fc066903e423df9090808ea1b9ea99190df28df74331037381bae06e6073b0386c0c10b8b889234b0d1e7aaf741158e056675c70c6f1dee11e288a0c2db817be8e6e439c237380dd406e606fb0bc7055c2857266714a6a07fd01ff81dae076c03d601f541f8c393f44c701728172c0fea463f013c40a2a044502a2897c4618e40db542a81be50df48df646fba37380dd006ea06eb81bb81bf40e07070f01c040e5c0e1b02da12b550a20269c653f87b6820032a040f6c9079193292a79167e2f9c08ab236dd0d3006a5035e0365c0d9c06d606db01678957a8571056d8a7d0129e848295694ab904a7a23980bc49c52080084b4049f8120895444ab0422c0d4f15cdc2d7e08028be742fa22319097c88a705e3820bd16bca8ad02c502fed10ce860971610559055f01f2514f6f18218fc07f04833a36dd0db88dbb434c01a680d3806b1035c81b380dac06b806cd835780b700466446721160113c0aba050b2137813d48c6f04cf0ef708f14140a18fc183c42dc329e0118c88bb2388a253d0ae2a7d2080288a7022b01154105e84f904a7a1581836c1e611e5f29aa1f4e4a6a0fa90785078732199099006716523a2a3c152e054c054d02a6c1d7e0761077b83be81e8c07ce03ec03edc09420946033d03c998e2e4a52450fca499c52a2e581f4c8445252522b9c0b680511875b0545949105b4878743a660ab05119467067142ef02ef8a1cc2b7c0ae20695080123a591d2e874c5df4037380dd006ea070b81c441cfc07140374b887a4f181d581dcc0f37075701e480f340f1e077381e508e2e3b9545cb08d310b6849e803cb241e4379804f1028a928088e888a771d1f2be7069faa9f906dba1b711b768698034d01a700d4a06b1035c81af00dac06e406cd835780d880ab722598f741388686e943753bdb8200a2b7c0ae20ae7080124de01d2c8e9743a6237380dd006ea070b838d80dd20e770e218f2cd61600a7e0417a1e4109b408ef052b21951e5a42db8644e05150e218dc1ddf84100593624962446b0235c08d80f16078d82078082404a0025111c5c93668b6e07832d3f51b6e869802a28dcf5088a0515037201be50df48df646e701ba00dd406f2038d03a580de00deb0801126f00ef4b04086170ab777b70671437ca37d920e28dce037502f381d2c8dc20a8a0445885504014224011301134075503b003b780ee405b4238b8e295172c076964cea2ba820048e9646e701bd0088a231a0a2a496a45b703b3d20f21bcc1a7eaa7e45f380db7436e236ed0d30069a034e01a940d6206b6035c81af00dac0db6035c0366c1abc06c4211381514088a08c646f5a1ba81bec32914497a121011d4075e475d229ec896604f8020022f9d153c0c6f1a410b3281034b140150e0bfb8232a19c50de886f646e70375c1d2c0739742549292497010050be8c937457b015f0181e07e502080209c17fe0c061c9fa172883c48545063f01454088a486d243788d28208a86ea06fb01c201c2c0e1a073d8bae54bd6892e462d037fd090809ef46ed013c113768e9b185006c9915b416d0714a85ca0200a17d10a8a43c344cd81eb885fc17d10c0c0c0e238b8111608bc17d10ce28b6623f7124610c0c0c0e0647819200c920bfe03010e2950b94044502a281456209523e491ec8ae70801217b817b60e96474ba3a6d772a8dce037403768172c06f903980399c1bfe48fc4200a17d10af40af602be02ffc83c48b7a6093c5d2a167a1ea5088a97ae0be886040302c867a479a1e881f35219e080285f4646f226681336060006038e2950b940b9603d4a15140a2a044504f52bae51c3686ea06eb81bf81bee97ae080285f46433a15e815ec057c03bf0209c17fe0c061c9fa172883c48b6e03ef241e437981ba314fc8d3f51b6e86dc434c01a680d6c06d606db01ae00a8a05150222921b490de489b4507922bd1bf48dfb437f237380dd006ea037c81c285d72892e424204f0863f097ad0df286fa46fba37380dd00dd70384839980e620e1b039f0316813dc84f0424201721171c8bd6852d0f66427c122040f7888ea0497a1be50df48df646e701ba00dd40dfa0703839981d2c07312291816f916f487c6464b02f5814f60cd7432b05c682002126117ce8a9e06378d20859940501440d2c50017f68450049f2a870886687c64375013a975cc38fd90d61c861cdc873846e701ba81bf40df64bd747178787076503caa3f680f0207a607dd01fb81f3e076604c7c857853d829f834800f8e62b28f7a828a920f890908ae7080123a590e988e9b46e701ba81bb406f90374837fc5e38ec520a8a484442e5011158f9cf3e1dcac29fc14f60a7e07c7320c07bd42d98906885ca241b815145d1caf22758f10025dcc2bc883a641514088a3b730801479f8338b2061175e05d803d501f800ff20ff6240e83f590c4c481e0797a263c714a844502e50964a2b2c1731c52d17150dd4073805b7813202f8d1c580d2447ee0264481382e543c186738100117cec800426502658132e04cc03ba03d780f4a86262402215000b98d7fa0f1c844517cba17298c7c2f9d8fe0862623fb217f00c8c392f42e50173087863cda8fdab1f00793a11145d1c85ca8b870fdb03ee47eda1e10765a3a201e008f7884340e21a11140dcc8dcf4374a1e551b9c06e80375015000e000e3f073701c100e2806fe070f81d308f7e04fa21eb013e422a438aa07b3a5215453a86d6436cad2d90d300d3b06a7836dc1a740491581b81fa95d8c07e945b702e6d913c172877d4c440758f05f463bf22db80fd284fa21eb031bc8f3c0f674275015788f4886ea0374838681c6e38ae62a6a27a9186e38ca5a93237380a4870ee0dfc0e1f038a81c8429b4cdae8a9e1e56190c8db7436e236ed0d30069a034e034bc0d6206b9036701b581b360d5e114e8ef708f14478b22a7079582a011c0820021261158e05511348224f9195c068a045b04801614c842c0b63475207b3ac9948edaa29d436b236b90d30069a06db81b948a8c0c8643f5231bc0fd28b9b77e11bcf0643a49f01b6e86dc434c01a680d6206b906ad01b548ec089178a9f079542a0045488ea639ff5ce181fa577ae8458045b01199579e84a83ae105ca6bf505f4427501578465e85540c5221ba81c340e371c573153513d48c3702923526831311054714a85ca05cb110bc8786234c62920eb1d670406ea1df8041e45f381ba303cb2d3f5379829f906dba1b711b768698034d01a700d4a06b1035c81af00dac0db6035c0366c0db40d5e036244c3871fa1c851b9c06ea0373039d81c341c43775705ca714b05d1882f45498acf46470fe50b6b8ca305b6425b0401445d022ec105ec689129f0e9643a623a6d1b9c06ea06ed01be40dd20dff178e2e42a34507f082a281508150e079843e4a3dfd172ecd768dce0798428a91bb47b5a28551d5f239390e528dce06eb837e81beeda720dcc8dce037c8f6b4125cbe18125f0b671a7ea6e8c20f2352a0de6036dd0db88dba46dda1a600d340d37034e01ac40d7206bc036b01b901ab406b8036a836f81b8e06b403620ee740a2a46c342a102a1c0f928f7f59a38eb80156ebac60be8b1e14375037ac0dfc0466446721160113c46ad437321bb11b9c0dda070b839380e783a1304f7a2ce916768615511d04014c1e01ed975c007c96347a39d91b9c0e17072711a6c166c8b1f0417a108413d4bbd70dd2badb8200a2be80b0a082f422e0217c129e89ea42540267820320c6f294d3a131dd5acce996542b980ae91a168ccb1a1e0bc40476526b051523412c7850dd406fe715331e14375037ac8cb0c6534376237381bb40e17072701cf00be8ba13059da2ce913dc8b067429092e4497a239c08e43e1811aebdd388a922e5c1aac869806dfaa278f4607b682b902b988cb486e64376237381bb40e4e039e0e84c0b042cee651486ea06f581bf808028466595629d482332d4f94ea51931129d18de16768b3a4583288ea325215d1952d192064beca5e15d4ca961ff484c8028ab4d48543826ec4f5c37381bae06e6649306e652ce024b9125ebdd545753e1885efa2bac5ef518b51dfe07ce044710fa175688aeb0addb2d584478ee684478f268338b18090a980a9b077d03d18128c067a02640cde40a2a34f945738c7850dd40de706f581cd80e7029d442332229c8c1c8dce072702eec0b040bdf459b2d3bc7d9a22fa080286e6073b11811105eba1303952217c1bb4070e13dd06e6073b321a8200a17d18bb4899a04cd81dd8103e060005dd81608111c45f2457582b980ae822b865ab32894375037b81c340671428a827a915ce0545054382f991cdc8e6f46e701ba01cac0e5b073f82cf86d9ea5af4adf01a1408f04952111c45d7426434c1826432978338a1ce00e983bec21890695080122f6c1d2c8dce037c81cc01d0e092f42de223a832ac349c0d2ac98e0dd2320d7755040045f3a2c9c0d12457c426481328132c0997026603abc0ee80f4703d503d5d1eb405b402fa2b8c00f38c58f03c7215003a569d3f0e5a815c415ce06950801315e4674a0f3e474b23a5d0e988e9a4275037380dd006ea06eb915351c2e0711073f01c500dd238ae43880c188186cf0c2122e458c02a29a53853b829ec14fc0f3e479da15788b081a4062410671437321ba51b9c06ea071f81d30200461ce727e85b40924456985b70e1686de8456f080103cf914f6318b42a28c74c3c74dbd02004456a03c7215018e9c2a19043c100146922f9e111e05d65d1d05f44374837d81c340e37073b853598aaebbab4483013b0186e112448e2049482fa21ba41c340e770a6b2eead0c1084ec205d044505d32e8e82fa23868715c902e5d730622031302e9a2a2432bc15750f72088a453d45b3114fd882e3f6e8a608511641104015d63aee5c0dd40df6070b038681cee38ae1948a24bd13dcbbab8789441703f601444453a86d6434c036dc5d8c07e945b70da5546d0a8ea0a23147a0abc05764ce48253d117710e2888243c3221781d580f240799079b01a480c4c10791dcaa2db80f2c84f1028a86e8c379829f917ce0d3f51b6e86dc46dda1a600d34069c035281ac40d7206bc036b036d80dc806b806cd81b681abc06c42261a1ba80dfc0705039081ce00e9844eb42b2019a44cbe868905e3b1eea26781e4589b68566227003c7d7ba0855e0230015d9887096de0d1231ee45e38cb750c68ec3a0930c4d0056d215380aec8abe02af0253d1e3e84a82232093e82acbba6a2621046c1e3ec442056d215380aec856118f722f1c0cb0997e0accef6e0dd20708070d038dc0e4c0732039a039dc0e8a1c43224f912c80f22c44642b30f74118df0cbe17ce85f4452b8eead891485661ee82eb6c13d4899e0308018210c2c0bfb431a02bec18368c970344bd28820021005159c0a7e033481e418922899e026d020bd084c0c6f02812227c40d42f9d796889ea43048137817f6b1420c350498622d111c0129e8dff46ed03a6c88e8093e6228019c51e3ebdd05eb121a240ce40d161712a33f919ae8c9a02aa8790824c2126488c80abb7ba1049842fa212a0177c093e623203c7d7ac484ea04af827a90c2107fa0ab808b6056d2142913f404fc02a9052994d208afb72f70498425a02f3c121c0abe049f3113c097c88bb078fa2ae8970c10050e0cadbc46ed019841d4c05c9453b24425318c8e240f22c11b1ee822b1dd71c189a21ac118808c0443821562253d17ac19c90477096785e782438855417c2826405cc772b04b4022c90ab1178ead2687863b9a0a22bb1a080288d604978ee78200a19c511ac08d703c0a24bd2f1694b35c3ca1be5172c0dce03c223a59d084ee62165413203ae4c7820df2c3e01bef04c872eb06e97755062682310fda45b587f2863f019948248411745b783f9d16cc07ee43130c4f1172c0fef606da97c40df286fa46fba37380dd00dd706fd0391c0e620e1b039f0316887ecc20d13df05bc42df22f584c30991a080286f946fba37381bae06e6070d81ca413dcc01760c9040142fa215e815ec07e103f281f79761e3eea1b9c0dd7073b0386e1ecc1790346413080988253e0be8a88f107e09ef86ab21ab10d300d3706db836bc453a321e08e8a0c608028b3b459d2211d2d3410050e54b28846ed021180e1c27be20aadb2287828626826506716167a2a3c152e054c054d02a6c1dee07a107d781f601f6c04a104a3019e885aa06920313011140a8a43a2216a01f4562788b9607d325b250e42a8834375011d149b42ba8714a8b9607d330e2914fe438b03e8a2db820f23bf60baf83dd977e208ea03d9224bd0df28df646e701ba80dcc0deb364310797a3b42fd459f841e437461bcc17ce0a7e469fa8db7436e236ed0d30069a034e01a940d6206b6035c81af00dac0db6035c0366c1abc06c421b32159014f60a7e03e223dd909083aa15bf4013a875b61eca0802c31f46e701b980de40e27038d039d80e822ae1437d237d91bee86e803750375c0de0073106f58386c868608ce42332227886948a0f045f2206e14cc1ec909f0306d0a74031bc1eec8a9e0a0304004200a2f9d17b60c6f219701f11865e07b258368e29d105ebc2e020c0286d1034b07a02c60a8706a76f2d2761d046e080285f45dd5a12100a728a6f432b030dc09d80cd74304220bd192c0c1f023a0b7e86ef81bd00df22ae14497224bd1b9e89070242011d011d406e803e223dd91bcc071403a102adc86128a0f045f10a64463412610f6484f8183021160153c42e6463782b6912d60501425504c183e8a2eec16dc30c145e390b810dcc8dcf46e701ba00de806f906f301199125c892f422c0241c11d408be47bb2283c33f60be7435b01b380dac04f815a4bda09570a37d90dd4115646f5836dd08cc8698022c0365c0d9ca74a0d2cda6e17764298532e239b960b61ce2854c04451dcc10b200c4c0545028aae8e85470c0e4636a051517f8b041978e30af51b9e86e94eb922f3a158c19c55e3886e64374a75c91b9c06ea023101c000dfc074c20910cfe837401ba808c00704084181bf80e71048e0bbc0bd6133222b6c25f417d10ce28c5b0318018c80f120f5a07ff817f80c020cee033c81996148c13e8457c2cfc177707560be08bcf05c38253d11cc2dea0d24062620fc01fc9627890790dd182e580fec84450200a31f80a8a30c712f89036d0df286fa46fb237dd1b9c06e803750375c1bf40e07038481c781ccc074606ed81c041c1e0e3a072381cc40e880721039c0386c0e7c0c5a2123a2ef873d8094f424102f3c849e05f2428a827bd13dcc20d212b212f0157c2a34210704f0825f3086c0aec88bf1a9e2136023b0156208028adf057502f6c097c88ce5a9e210844f7c100184168adf0575108a4119c846645efa116012f40bc704a7a53b522aca9f9047301148084c06dc42d8a16241034869a02ca0c50918de0b7e426a81b68192c306e0bd8421b844d0a7f7a3b040144f7a27b9841a0b7e432ab085909b40a7b0417a13b07cb4239808e8261804a7ad4f025f41005192c0655466ba13680cac082f4483821982e4c1005084816260be0851505e7827bd13dc894f4473107f80aec89674a76a81fc13ac2b1a0802855602aa08dd81376842416fd0bbb20f1b07bc825a8ae7057502db84be232b581b70b6e178e21b990dd28dce0375039681cdc06fe05aba2f7d08aa513a82661fda15dc0ec607a381f380fc207e507dfa1898172cee560ce2bb98467f2b3c43a6506c90c4441d1431341738200b07310898044e0313419482fa219c5838c8605067d033ee096c10050be8c1bb42bd02bd80f9c07e120de818987dd42dac2d9e166a0c4c41b520dbac97c7eb506181f3f05360f4cbad40447b2378338b06710bb00ed603d503d580fc007e103fd03fdc0fe885f0473721ce11b9c06ea037301ca0833c41871fad0b6b160032c68200b06450898044e03ac83b1c0ed2c18703b32160816d6434682f887a107a303e6c0f9c07d807db83e99830c0f9f45cb393f85b582f991cdc873846e701ba80dcc0e7603940b00190f410050be8c15920af905cc82d8857a057b0ec447dd417d10ce28c8f032481fb964588b6b7f87040142fa30535103e0826060381e9975a80582086221ba80e4c0b2674b505f44338a18c00c640fda45b5b4fb82fa22c9c82aa8605825b4151426483d1c1ebf0536828a8aee03d203f3816dc3930609801ba869388df602b90ebac497d04d816dc393045f32c89c0dd40e6e4737a37d80e640dce0374037e81cb60e7f6c89064507ff03fbd172ce2961db40edf5fbd0b6e178e2a0705f3417d10ce286040318018c816dcd9aa124c08e60a270b8e85b741178a4e05f08338a33ac0bbc31ee45e78253d155ea2e20ab43c4915b50b6e77e105cc720905f44338a1914191e064803248192819ec077003c603d7c0fb40fce07ff02ff80c040676033c103580fdcc0e5207c81454207086ea0313037d8727e85cc19488f378200a2b9c15d406261c9fa1730172c0f3747f7a24b94c8cb0c7037ca2f3c08cc88ce46e70399829da84300b9105151f0801898727e85cc05cb03cdd1fdec0da4573897c5570c40e10dd406e902a2aae185938f8901e6ebfc5423c90058816e8e4e4394237380dd406f206fd037ac0e7040c31f9da253d15d45e6e0802893f205da21786ee688c74575012c85f3453b4118e88ce451388bea046902c10a2a103851af01ba80e64f99e815084ba04bb817c90e728dd7037b0145423341005129e8dfa46fda1bf91b9c06e803750377c0de80e6e037c01ba40be48be66048a206c0864085e1bb9a2cd9118e85147f8904014244a20bd0b8a525e0d200adf02b882b9c15d40540203aa37380de807300233223396ee604ba203b0253d1bf686e806f301be01c6c04885a9308be84af3e678200a1b981bde0dfa0384838781c4e071a073301d0480a4094f425410194105e94ed7dc90401463f0217808623773429c037a91f2e86e80398831ec7c8a184603dc2156880a8322c1fcf0b671a952ed5820021261096804ba04bb811991bd48deb437401ba80e2407180398839fc1c344032421301218090a0fef47cba2e5c2f629f3806dfa1a601a5e0d56040d24548127c846e123f04014417b005d80480fef424522e5c6a4c053843dc213d00a2020ba02940f8682e3224380b32322c0200a31f818ec05be58440211809f209ea583004f09f7004018200a18887fe48571057382ba88012893f025d0fcec08ccbeec1fabb4879fff239390e508dce037501b980de40dfa06f5860f0c09cddcc45f410057dd83f570417a1b997c30177106e7038381c2e0e2f1fae89ef8200aff71127e3fdd059d210c87fcc8dce037a039b817cc84b27fbd0def0a76812250b8a05f2439ca375c0dec0515119d3ddb0e513fda428abf3b8200a2ced167484321fe6a37381cdc05f244bb81714129e848948e40dfb8200a1b981bf407240417a253d7d980422221905157f8505a8115f34bc0e633f9843732373d0dd28dce037401ba80de80e4e0398039b81c6c0725073381bf820708466446721a4015be0ae7029c83e5d7f5084b204af0b7b8c520253d0f70845c04bd01440171e0bdf47f7a2c98172e0b36459d216a00c443a1f1fcf0401463f0fb710d200adf0573815007e5c3f3b1fac820bd7dd83f6207f3afde10de88dce06fd0381c1c4e071a03a08d4f0129e8539063d812f97c8a0bcf07cba3fbd172ee87e0802846644672d4f108b80430045d03738129e87b846ef838bc1bf685100457a1ba04c820e6707c32172041748b971fdf04015fae0119908600582166d052913770dea437401cc5916410051036fd4a08028622059da108808488d3a7e8a86f446f5237380dd00724073301cc40b0a05be42de2f89d17ae2e3e080288ce4211010800b7c873046e701c901ccc3e3f29db040147272393d0e508dce037401ba80e620deb0233223396a7884227cdd0401449f812a07e328e4e4394237380dd406f206fd039981cd40deb039c060f008cc88ce445f210c0096405c87c3304015f72820bd7dd83f07023322339086008ba044f01154166c87b847f3a2be80a200c6f033914a6837a237a90dec8dce03740375c0e340e66073501cc40e72053907cbaf99d177c08db047702f7d1f0cbecd02e403fbd172e08fb0f9c0cd7515ae247e08028622059d210c010cc046648e109ee8229023391bd486e80398bede859da10904f7c1614177c16f2207086ea06f7038681c6e0726039401cc80e683e870349015007d1e3e9b1f42bec3858f85ea837a21bd91b9c0dd706fd01ce4129e85f245e7be428200ac8b01fcebeae0233223397d7685857cdd04014417ad4f110be045c045d037380a7409ea44a7a5e251bbe0a07115f0401463f01bd10dec8dce06eb837e81c4e0741039c8253d18f605f245e7825e812f60fef5f210fa11a7e41005172e0fef45c7a1721163e0bcf0417a16140b7ca35e0210105f8200a188816768b3a44f7227bd10cc0424105f0a7702b73e8391af3e679f22882f9f36a37e91b9c06f40233223397bde8622034901508150e0f9747c32e81d08028b9707f7a1721163e05990417a10802df4f8d51b9c0e2703a08f8dc7ccc8bbe470d0401463f0253d18f63e3f437b2375c0e7205f245e382f3c12f40fef5f21020bd7c8a322c07f3af91d0c440b3a42c501508172e229d47cba36b911f60cb6034d036985c341a48172ed3f20a2007b844eb0a1e8200a206c164c525e0802846644672d4f112f4045c021102e3d92848d787c66253e0de80e6e206b04015f15a1ce51bae06f60233223390840d4f20be48bcf1f1382a1c23c410051036084764a1091702a28f7a90d200adf05750f81d7c20092f5f0c0c31cc14417a85efc1b990dd28dce037501bd00dfc04665dbb08ce837ca37d91b9c06ea06f581199119cb773025d14ed849721be51bec8df746e701ba81bae06e606fd01c681bd60729195a814e430780466446723f9d1f2e87b845b3814407bde86227bd70401459da2ce90844ca9a7738e87e7bd0051547b93dd51eee024bd7bb2092f428a860a146bc06f644a7a375c12ee7ff21bec86ea028a903886fd237380de80515305106e64844b28e8200a1b981bf4b05669fa8b670dd188efc1b6e86dc46dd236ed37982f9c14e98a7e40d30069a069b81a700d4a0d5b035881ad80d780d8e06cb81b580dc806b806cd81b680d5006b40362013e00a2a3d9d5ed63d9f82a2879882a28e8f9150e07905910a19600d18a6905720a2a7c14746bca18f6287a59942fee743ee8f6144c3dae7aa20ada42a70f43879f83d9544c7013203cc419c57b1485d802ec83cbd0fe8aea103e4212104c8c8656775d3d6b5e8181ed91fd4a8551eb701f250abc0484049721be51b9c0dfa070381c687aea068c534822f1c09501977129f0be742fa21958195c0a7645fda277951ace87d7a3e8b2717350798478fa3cb9772abbd8027881e5579662ea102fa21e450abc04ea02bb2ee991c7e86ea06e701ba41c3438ad44f5218407194207b43311c3e84bf0f3f07a388b271b8a22e587a3a3d1e1e8f81e611e3ea34c5e598f3680f22855e0275019c80d123d28066ba19580d142a1e431a02bec1836899e04f52385d1c348dce037501c580e340e960390814e16dd6857642aa8a2f824c22f9d199c26904254812a812ac2d89431a39ed9e81bccc9e6d3cf58bafbbe79e812f4590ff08fd65e5fa2dbd85fcf40c1fae87b65e878d3f01fd4a8557a1b0b9a4657a81e82788e84c79b407c942750121013dc892e470da375c6fbcee618f9c1e611e3e8f2f03caa2dbc45aacade0b9434fc1b8a0f3dd174c8a8a1fae85ce1fd507f847b5a3cbd0f9084ea02af0f3ad0b9405d01a7e07f49e6a22c9c6a4e8b9603fa212106522baa1437ca37dd1b9c0dd7037301c581c360a2f5c6509ea9d0fa17287972bcd143fc2f2d41facbcbf45b7b28b9dce22c9c172c3ccc5e59b1f3863f03fa90f6cb0c712f88ab850df28df646e701ba81bf4072e02dc183c8338a2ebc0bb007f847eb22dbc5efc1e611e5e3bd803caa2e59750c4491b1ac100515be0571057382ba820048d27034a8ee6077f00e96474ba1d311d348e9b46e701ba00dd40dd706ed01bd00df20700070b81c441cfc0714073381d080dd20e770388037fc78588bdb02f6017300f240f3603cc841e4172c234c45b70c1880f2ca12117ce06f3069faa9f906dba1b711b768698034d01a700d4a06b1035b01ae40d7806d6037201ae01b360d5e03620f16d78c20f1f5c53ac584785c04f90287222fc117608ba04a7a20bd08ec259e18deec3a17ceb221432c0b8e51934b94e080285f45e1b82b69787abc4903c8aeead75b609ea4308018210c380c370e1f2172509b4090f105f04985e22024f9153e06585c730498424c822d8142c89c604e384801348413e01e3eb8a75e170f0c05d3e1e46158e3c341d7187919dd5af0b878600aba1e3f31610275111d82fa231f9d8cc10050be8b6f402332233908b005cc03c901e5977e68f3603cc8455920f21bcc14fc836dd0db88dbb434c01a680d3806b1035c81b581b360d5e036202ae8142c84de04f5227b918de3b0e03080108425c206084417a9a410c2c042622e30b661dfe22ba8200485b476e505b4028a82d9c73861fa6773005cc1dcd05b4083c8bbe8643c614c65b43c7e73f0455a0ce2a2aa1b430d2710be48bbf2b2705cc05cb87ea85b722d586378e77c32242f9d1ace86b4434c034dc0dac0dba0a558bfb82ad0a6688a93b0e83448c7b9178e830216deef2e09308be746378eed419ae8aba097082859127c861802f30eb758534ef1d0dd4074c08012c0c8200a17d10dd20728073b8e84c16748b3b42c201615908cec3877720cd746578b9a86670eeb88a0c2b690d04ba0a09308cce1cc68eeb815b4855c1d71093e82a8a690863782a788e04bb884f7c38681cee1a635d09aee2837f01c840e70074c02bb26724129e8bcf0344b1ee95ec39df94e982e69196c0ab7503d0ae7720506e9588ebae89d56a1a4015be0571057382ba820048d27034a83a591d2e874c474d23a6d1b9c06e803750375c1bb406f9070b81c500e8406e9073b81c401bfe3b7045b30ed547696edd612bc8d7e3886323e1c9f8dbd016ce1fa676d687b007e78e4fc72ea3f6e080084985dad211a008d2046a049d83ba80efc0788040301018093409371663ae4fc63c01e0276ac8f5b03f20e4fdcf741445da9c1005769e17d2080285f45d8b8ed310af40af61c9fba5e9da4ae4fc66dcc98e38863b43448b8e4fc76288b6f65b93b401c9f8ec603cac15002f2c11580d1186f306a263b3548a00b0a848a6a45c49c93b180dd189aa80cdc8f7a5d9681fa516dcdbd20be88c7e18370321d743e0db7436e23e390d30069a035c8366c0daa399707b3ac6b0715a84ea027c8286d186c31ee16dec8fa0f440f9a1c9fb9f283d30c1603cac8ae1d63c1f79111e0b6b64df0400424c22f9d0acc05681d7d8206908b40a1642720216817f685b144b5824f912ac045002d2230689f6c100109308be7444f84fb509aa083f05fda169112ac04c144b5825a80b628619142d0c6f0a010bbb1713276c85f341b992f2a922546e7025dd47a42adc56d4114075a412ba0ab40ada42a8aed582002215c27441001080284de027602859105e845a5cdb07a645b58f4f824c212640958095702370da58233c4fb60a801158123f06ea0374babf839081ce0218885f24338ac77121d48d1e3449320d63c33a13659504014374838680e500e7717be820bd7426351409ed040142fa215e815ec0b361f750a261ecd0a2670bb393f1d3f23ba80f440f5b03d801e9916de3aa25bd5a245d995c13c5d4fc24b9297629be0800b36e028a81a484c2886ea070d05b710a8a0542054383c791e7e879e5009acd7515ae056519ce2e8710850084f1d028ea140cdc9d3119b70dbf46e321a601a760d7f03550e8192ca4126174c8893b03bf03c5c0f008b6f1d3a03b99088ccb6e0d223a71453bb941828a822387282a614437501ba41c340728073b8804d7426099e1d118b3a8200a17d172ae3a4342bd02bd85de60fba428a82238adec1118166c95bd47272393d0e50872942b9014501b9c06e803750375c1bf40e960378037ac0e7010c446fb817c9125e84b02d5d39ff453b815c8741e8b6f746505420f233a3445b386e8c4d543a3603c8a15043c842a180a881ee61f1e8a860f2d088e0200a17d14c2886ea0374838680e500e771d0982ced1674ba23421201855908c1005743409eb4433082f85b386e8c0cb08e1e080088362e6305f45d0982ced167489eb42c30188430449a242fa42f990be485de2b270f9e0349015140a840a8703caa3e391ef4851166bb051c123f06d646d721a600d341d84036025949cbd01445cfcc6a49154e09af022a347f8332b9dc86dba36e90d300d37036b01ad0b78ce5d47cf43d9d0fd28a27720d39750fd90c170b4925f11570a1be51b9c0dfa07038253d0ac008bb05e7b8ab820022138085216c65e18bc6618de05514815397507cf01fb00d2404f1028a8e6fc72e4b9c2119283d9d738607e95a7ea2d9c1b6e86dc583706e8c0d30069a033721ae41b3606d5732f0bbb693d04340e21ae621a5842d9816dc1bcc03f4ac1b837460c874337236dd0db88dba535581a600d340d37035b01ae40d4806b806cd81b540d50398b03caa4548732e04f8024c2e6806a243999092504005230810010930973144278247d08e084ac2e3504004a42ae634732017314427010a080d41001106e04190b49068111f191c0848b8111453e8aad20dd286ea18ee243a90ac268aa1b6e8dba434c034dc1a5e06d6035a0af60b78c1a2996ec15a415ac05641cb88e5d116dee5060a800515181f87959cb58e5a572060795429f019447bd42dbc0a2abc826a428b66028a8e40c0f2a8a7a029f03e391ef4b9280e218e56819bc874952cb909e832b032fc503c1faa17ce86460647019d01f9e0fdb45b78e50514ee057202888e5190868329a07f322d9c18de8d060d240cd65c83acdd8150e1f0a0a2a088e63c70be745938e4110c8a064603b883c680f600fb607e783fd81ffe0ffb426401455c97c2db9944ce42514ee392a42a002e9879b4e4600a80e4720dcc86e94376237380dd40dda074781d300e78106a03382af5466fc3cd9088a29f41c81abc3880123a590e988e9b46e701ba81bb40540053f01be40dd20dff079b21f09088ac86e0a220692424505451e6d0b6e1913b2ce8673b8f9828ab8fb880123a590e988e9b46e701ba81bb4c512122e044560ff38a5076b83c380fa8051103490e2dd122e04f11b17a10010b6812481b8a21590159c0a7e1c6581fc169fa8db7436e21a600d3406b6035c81ac00d7006c606cd81b5471a407b6586d81659085231425833a18d11ef41001141e04f80d79231bc106c23a161c90b3f718b0401426d026bc105e88ba6a47040045f3a45591b6e86dc434c01a681b2e06d6035c0167848be8b17716b06105dc5079842a03714821482fed60ce8836020c900584ed8608837501ba41c340e77714f0482097d14da70bb04c504c3094f84f72c1e84f7c132070f28b6605b70bf786278383803ef03f9c0f040f4f03e881fc81fbe07d007678e2010d20100242f703a590e988e9b46e701ba81bb406f90374837fc0a22e21a60c4c5866e288540053d81e591f1e9c436439069202888dc5114ee054003cb214557f34e0d8707036341a9381f781fce078207a781f440fe40fdf03e803b3c70c48a7703490dc5115ae054505438d89d1ef6b71e707b04f1028a8e1710d2c3112616d055e2ca506921c2ca10d1b64ce1041f1eb852453f0e0ec2004051170790f7b42888d8a520048e9643a623a6d70768dce0375037680a8006f4037c837fc0f2cb08629ad0a7b1c1d840080a22d8a62280ce7266f698c230a607b44288371483aa0d49c783410050be88b3f1bb8a29dc0ad20ad605670ce747016841604170235811ae046c078b03c6c0a2a380d02a0029f814f60ee743bc21de96e7a86f9437d237dd1b9c06e806eb81c681cec0718070d8e0402ee818220be889b60a6289ef822281500773c19c56fb08a9702a602a680ec20ef707a301f380fb00fb704a30dff50868da5e0a800a7e053d83c991eec87c4428a8dfa0174c04014814a1ba81bce0deb0d9081199117c885f1bb9829bd2976ca460be886e646e7a1bb11b9c06e806ed0385c1c5e0e36039e0df640c1089da183c09ee9b6605f49beb21e25bea4df090f18040045f3a16d06c5e91564924036dd0d300d97036b0167848be8429058b8493517f68419041b23c39bd2a2ba81a4e06951bdc21d900fc20540053f029edbbec10050ce2b7a9067f21d310dd406e91bd7211301134d45e6f5484450e21a150078f4dbb1b7a43b580a800f2f4222b3388338ade59175e05d8076b03d580fc205f14737237380dcc379802a00f2f978e0145599c410056ef689171bc3a1130113405150222811951bd68a7e037503ae91bec0ba62feb0a7e053d8ddf4088a377e477501e880a2a05b449c30ba6582f07bc503687c682a003b980f240eae02da0ddd10868d8c60a2a93860802885e220d339d0200adcec6e7088cf046b0251c0948077c078b03c6c6ec686900288b71483490dd246eb2375b0773adc510a200ad76e6f05450222b755821a0dd501dce854505dd978b821b045010d328d36469d25e590d340d37069d8144015aedd1e6e7c85116d3b0d4706cf01b300db2059e024c22f9d0b6830026e4505116c5f05450222849483aa81d800a22dc560a22dc620800849845f3a16d060043485434c035181b2e06ce036b0167817f6b0145456a2c5c09700b2f445ba1b2908545b7a17f6b0145456a12e045bc34bd1a748698069d836fc0db28a5a6e26878507d381a486c50d8be6e048a8f077b01e881f340fae03ed0dc256c3a04450f25370645750dbd08014d8740f24b62602a2ac179b63a1a4015ce0aea069381a546dcc84341b7c23bddb144dbb06ddab6f443bf36ca874b23a6d291c8dce06ed01bd01bfed2526dd0d8a20f5cc98e0ce28f3703cd0cfe83c481e30801419c56c5e8eea077b81df80f12078c067f23a590e988e9b46e701ba81bb406f4037c81ba41bfe36d2578e36d08a472c21867623b9a18fc0b565a4f85aa84db069a44f7c16d126f41115a3dc10c42784da4d0868369d1b5d23bdc1e8c07ce028a81a482f2c1140079321515b3b4dac90efc05b4028a841e42280079442a2a4e182fa2dabd0c0ada7a080285f45b4f22668133607b103000301c651286ea070d039ec18fc05150b6e227ad0a8c316a0a2ada226c4ad8b65e38989e0a2a054602bb27119a7d41a45b17c18d48e0423392922d2720d2436801b408da346d18b3b10f2936256c65368a59d88f1e828a8d1ec6d0c0bbb17cd0e6e439ca37381bae06f66a8133b11e4d09171b3922e9817760be6439d237681c8c051502a2b055982aa38fd0e42b0bc0e4505f44338ad94d0c0806050318018c8174c0bbb05f3239b91cde8738439ca37380dd006ea06eb81b981bf40e5b06fb01bd85e3805aa45abac161161e045502b90d4f023342e9817760be64737239bd0e708dce037401ba80dcc0dfa072d81cc41cfe0df61b200d8d85e38054560b1040142fa215e815ee057c05ff816a916ac85bc422b111583d8b32b903d89ef97ef22da876742e980eac0ee602da0492180ccce746c4c362845d30ee682da263082da24099a93879685d307929b0423af81dec07a003e601f580fb20f9e434902f9d0b68360d0cfd21a601a5e06d61b0782fed5fe891e203652d4e88fd42c5c30ae2cbe08740436021c04501420c34be08008be75afda13281dd607a103d503d681ebc0f5f6bfb069263a70692028a9d2b86738d7d91dbe2fde42da076585f3ad78d0bf80f1707eda1a48511a919006dfa371923e08698069d834bc1aac06aa08a901245606ed11a6a7007dc03c003e7c1fac0fda03f701e980f020fba0349014546ba607e945cd8d3f03f5410010802867145cd82eec0fd4b5481aba8d64469608f6748ac05d8041740f7a45438d6896b4a353c46e70385c1cdc05f144bd0253d1bf686e806f3038d81cd608be42f52a7f4084c085f042f034682e6289ea453b01068202c8f8e430b023ec22c28c9e08aa0554047711b6823321bd10dec8dce06eb837e81c0e0e6a074b01c880e7205f15ac98253d53fa535e12f609772a53040151948614c425a85f1437502f1c0dd20e770417a6c85117406f446e70389c6af00f8e447d85ec5196c0dbf434c01b400da405b90b83055e02770d2a9a91c1005086834b0443d020bd0dcc8dcf4374a37380dd006ea037a01c001cb40e6e073f01c500e8406fe070f8395c0be2b55a17e50253d09f2097a695f0401463f024fc08aa0465442d820bd1b9e86e95a48a1ba00dd40b0e07358395c46c60b3e17e52289845382c3c088215c1446721bd11b9c0e56167d046644672229c08aa23520803060917f7069c030517979a96a10d8087035311a95810016a4a206a0d22352e05cd8f079090aa279a9581a499d8c16d18f7c15b022a496d869fb0b6a627904ea6a4905b420f3055e0a710e1e0713b36b828a815185dfe906a473ba1cf10dd40dda0822a1bb0e21c2ba82004b05708cb08661675115263b7040045b386e8c190e9bcc1837019b90db88dba48a901a681a6e0d9b036a81aa00924846e020e020f80b48868117750b67190f0b67547734bd43c505464ff30bbb05f3239b90e708dce037501b981cec072818f0321e9a7121b990dd286ec46e701ba81bb40e4e072d0395c0e78179f059f21e28200a31f8105e9b21445d01bd11bd68dce03750389c0e820728028725e6863dc17d10ce286050318018c81e2c0fda50f1217440b040bbb072d2396d1b9c06e80373037a81c9e31e065550401446b023681e36d2ee1cb6907d17cd0bbb02e88160816f491c5218906d646d7a1a601a6e0d4f035611e38a428f678232a1154129e85e802b0306082fa219c508ac241e431c818e80c108cfe468f031e850f42da98e84115863bcc89c38860be648eaa39b90e728dce06eb837e80dec04664467211708b2c1b990dd28dce0375039680dfc0e5704a7a1780167c56fa105e902f0de90d4f06c7b00699139c43820021405107427fe4d2c86ea070d039dd8d64ce08674e346342b4815001e4e079a079b83cbc1e3c078e03cc83cd83886b39a0374a1e590dd4328945cd83cb90b680b1609240b2f85f3ad1150bf80bfa032283b7c1e2e07b007fb03ffc511a8f364e21a36fd1b8c91f04374a1a601a7606ea0697835580d54074c08a90124520043037160622e6c7f74100109308be74338ace94681c8aef02bc015e40ec40efb03d201f801f8e0fce020202fb81e4e8b2e4e21a363d0d9086ca437321ba50d30069a034e037380dd40d5603520366c1b7c06a90371039b80dfc074c08a9012490cdc900202382326d0950095704ad033fc0d00094f467f22d1c0bd01a5c1f7733fd03cd03cdc1e5e0f1e03cc8710d673406e943cb21ba865128b9b0797216d0162c2ad3165f05f44338acf9067aa8605062d818c00c620632063301e243886b39a037321ba50fe48dce037502eec1cb40b57422a814445d6c14851edd067145d7817600ed4078507ab0710d0dcc8dce073702f7d173607f459d82a27981b849185f3acec90c5c0c5e07ad83ff817d60ce60e21a1b990dd28dce0375039b80e981002160622e6c1fd6b3b803f8a2da80c8086dc46dd21a681a6e0dbe037091c385dd817c5178e05b4058b0b7c4320414440b68bd121b7e8dc648f821a601a760d2f06ab01aa8606e462214fc3398673d04c903d503d681ebe078e58e9ace18e21c14459c8c16d17ef4cdd8648e754a16d42fde62790be742fe02fe81dbe0f171446acdd879b4100117ceb3854264813280f540f5a07af81e3938869d2b588e86e98673816d055bc87fe0b9405cc11a621e681e6e0f2f078f2f00828a8cde19b6c22387cfc2d9c111ccb7e1b7e8dc64d3421a601a76097f069781aa910d422383d34cda90990cd7a09f2286a25aa335f43b203bfc0f9c07e107e321f940fd0228845b507de99a082d9c3f8472c109308dbf4370a37190d300d37069d835580d780d7f06c381aa822a40ab7032c02b69153e093e447b0247d5d8414c60930864c02a8018d81a0e8bb74c7f333f45b387f29994a245c6650333819903332839523768387419c5175e05d803c303d580a8ac3060b680ba605b383c181e9e0fe7196787e98200acb782fa4cc9d16ce3b3e664a8b671e0d332345b38ece99900cc7d16ce3f7e16ce1f46663a8b671fcf228b598a8cc5c0b6807955988a01383c122da83c042c9c65c0a0134f9d0cbe43b141e1c1983819b919b6a08f428f01a600d8488821b7e86e04370a1a600d340d3706ab035680daa0d8706dd045480c828c6f44ad04004326019b91b7e86e246e321a600d380d3b0697835580d4006aa08a908869106c08774427810a0123e88de028e0712816ce05421f1f0b670f2d05b40fd3099b29790aba4d6132da63eb0515659f0ae70801253c1125ca35d1d2d0671437f01ce020e68baf02ec0bde82a2b28c995d288543642b28f46af040142fa22ced58082cea0ce28baf02ed02f990b040e6e4737a37380dd00e76072d85e7d0f146c853ff2a35e22270a27464b055e2f6f0401437ca37d91b9c06ea06fd037ac119c8466422a8229c803c2cd9080297af0233210c0417c19c565348baf02ec0ca7464be8bdf4573b28b857582b9865162f7a652e8ae61934107382fa2c99964f08ae703148315d5fd4263c0a8a24ba0bc02f9a0be489772f2b323e5e4f31e20e7107286491074c64d3040142fa239390e52872a46e70375c1bb406e6073b037dc0e1c082f4497210c44d1227ba6464b227080123a590e988dce0375039381ceec85e166c8e4e4394237380dd40e960801320c86fd2c8e837f4c89d927c1ab1649441e20ce28f4607ab01ec531ec19c5175e05d807ab01fe81fee0fdf42f822dac1cdc873846e701ba80dcc0e7664970b26166d323e19062afe40dd407286435112f453b0df764370e77643506d646d7a1b650d300d37069d8353c0d580d3a60870aea080123a590e988dce0375039398efc2eec0b040be6459da56ec39c42dac57f2320c591381ba80e50c85e177605820b790671434a0349867f41ba5244a86ea037f01d30583043121b748d370370aa1082c105e7d2d7c2a1932441511717417d1641a26890200a17d116768b3a458302c1c581e182216768b3a42c2288e98ef0401837f01ce00e982f1d2189051518f903c9d088a0ba60200ac7d40fb8b1f657842bfc45c6806ea0497224bd1bd6261513122831831331f385b78bb055194bc9d7cbcc7ac0fb885cc03132ade8338a1ce00e985f1a164e0b6f114f0b0310dd406e903940c7818efc41150dd4072863bf2be308032f7d34c7087f0222082f976190ea95ec0279913ce84004248a124910ae041e1035040045f3a1328e95c100117ceb1c945778ab4c2cc418d80d02168a08008be758a3a13240994099604cb813300eb20774077581e800f420f4703d503d5d1eb40f5f0403814558d2437e90dfc8dff46e701ba81bb40e8f073b83a6d7f1417d1135e112404f7a27a90c1084ea060f2e7582640c67914ee0ae70349015158c541a4862ba31934e21a11140dd2878e4375015000e9810023a57051118c7ac62436261e726316854003c729cbcd26c694c3a561e3a08028adf02b881a5420048d27074b23a5d0e988e9a474da614d1b9c06e803750375c1bb40bdb03800385c0e220e7e038a01d080dd2071006ff8c18862c204f9119e2c181153c08ba045d822fc1e76882f44a7a23bc4b3c10050be8b088185a882f834b0c4480a220c6f0d7921911159c0568054f015440db88dba42e90c0e40d340d37171a01a900d50047002490c0883c74c4f01e1c0511604706f906ffb05885f3a2c5d2024100117ce8d2f036b303282788c445151e0760077b01df00f440f9a07d383eb80fb404c8028a81444625606920c2bafec821a019940d2423c003c92151462388a7e053d81ee91f0e8ba617cba40a52d9a400a62288698036701b585594869c0365036ed86a41ab80d8481d26072710e080084985872a233c08d00469023501d541dd40ef703bf01e140f12078c0403010180934093718742245c0d2204c8028a814445860843412f3a18d00c888db746dd21a601a6e06d603708150019b68caf114b03c1d3c10c05e1dcc898f02a2b0169864b05c82002165908523067420c820d80b48901911f193ed820022bec0afc170c5833a1390109c285a08008be7482602fed162e05964321215f80b40306744272f3b9831a15a51f0c1bd11bd68dce0375037e81becb90a174c0bdf473721ce10e728dce03750375c0dcc0df6037b182a82e92ef484eb022e85d2489ee461b0a1e82fa229f84712879042760243c13d48a7644db01988304412610c808db7434c035581ab68e8a1a4e1002474b23a5d0e988e9b46e701ba00dd40dda037a01be41cce0e8e175ca37fc125c84ea02410331c129e85c6422a017b046741360114c283a080288ce42332117010bc094f44af0494834b02eb85c68281b182930228200abb142fa430dc29c417d118fc09af0282a31d960c486110386241f1320c18d12c2c22e813ac0907050d224b94b38389e080088764b97081a84eb082f8288a409863f0a7b863b431f81434850e44eb8c7b8288b03486e701ba80dccc15a174cb90a286a1bd21becab860ce28a9702a605768338a2ebc0bb00ed607ab01f840ff40ff702f8239b90e708dce037501b9838869fee0922b03e09252653080304ea59df04455d1d0400424c2237811be461a4cc024fa0dd296cd603f0400424c223e88bfc41e40d22c0c217f68b1a1035040045f3a49200b308b2f457d815f810348b1a05fda1b590d300db72b1d12485fd904014d200bfc57f2c1b990dd88dce06ed03a3c0e78bf8a165e8b17492d0b9b598f044505d32cc785f3ac0085fe0869806a78363c600c9140434ca34e90d340d3b06cf01b657f6c100109248598441f11dd85f3abff50d300db706dfacc28697845005fe886c94365234dc0d380dba03712cc382002166148822cbe175c9f6217ce86ce036b0bcec5fdc100117ce85984597a2bec0afcbf82088a922653e8092e4bf0894f82e9041a978541630162e416e0800849842040102408140448022481128112c0897024f01d500eb00ebf076301da81dae8edb03b8014457e04115808ca88bb059f0253d0aac05e004b3a2f9916ec2d5a09902f4d03490be785f4c85ca17d981d950bac0b9e03ab21da10a80a8ee5ebe2fae03ab217402f721da25f4e900242f70614c1d6c85400dd1af8082e9263097bf22c9c5f40854503ab217317afcbe205f361d5a144c2e1c1d6d19fb1aff051503328be58200429f4577f0e9643a623a6d51f00dce0375037680ed086f906ff82e58374626480bd88ebb828a8bdfd0a8005cc0dd18be001d6caf2645ab114d22e705cc4a352f7c0ecb2f700be905f457b6a2b9c15d41002474b21d311b9c06ea07270698d23fc2c43462b8185459dc145423fc2614437501ca01cee2f5d17af8bcad34c6ac43448b81500136cbcea14ee21ff3bf905f457a7a15140eac8b97179ca1da10c1206351797018211d9c979a457d26c39621a182579cc10d00d242f4257a3a1730088a1d5a088a075642a00b0a85e829392111c1d9617ce92480643a2cbd1b748c2f29fd0b1716bf228b0eb905f44643a93911b6e8616034c018210d9c058405afa1628adec475d0b040b1f2b7b2f270ead055215f6231b8ce5ca7d151342db823fc8ece57708c87837501ba578e4af942ea02bfd20712c180be50401421e01100417c2f9d1b6e911c4200236dd1b748698069b834bc0d6809e644f3a1388b73c18d409a243be19beaf060ce106e90d2027fb82fa219c50ca00c9e0304232ec67f475c8e21c5c883886bbd20dac869806db8c8686dba36e90d300d37036b01ad14f1c9ff0822c2dbc7dd4bb2036b412610dac8dae46d7a1a600d340d370361036dc0d7406ac056d24af4643415941a2c9a42579627ba17ce8db7436e21a600d3406ce036b0366c16be8b1705fda18d0847412610a201067483c09a411b6e893e434501a6011ec08b62dbb0ad70de61152834c036dc18de321a13ac09d7578f1a330ce30a360a2d235e29e10c7e037f01c541d0c094f463d8158050dc31f81c340e7b2ba106fe038a8253d0ac008bb0a1d1152172d0ba0856d417984cc088f6032e012e508b2b31a09308a9f049f217984cc0ae2d432e2e6c824c2ba3574f412610cb02387466ba997d4cc22e395720a24f914740a37056d212a8801c17d11c340e77107e09ea94fa2e4d824c245485cb40ada42a8824f90bcc2660447b0b8b50cb8b9ca09308be7432c0335d4cc2093e454f814581936acd64ce6a2fa808f8273e1c5c0719028c05289736012e52e328459139f058c020c081a82002454811ec0ada425ca11641034acc6426b0237c146e048e421c020dc0b1c0c1b45af218d02cf42f9d57b009e651b9a100113cc94a757d70bfb44e38100114cc861a421608fe828a8af0d20048e9643a623a6d1b9c06ea06ed01be41bfe2e26125f0400424c2b3c90a60885704b78170047f49984080085161679214c110ae23fa1bf486fe46e701ba9714c419d23e2b8024c8824be17ce86d605fda19714194385c1d1e0e774f9f236d4c9d0400424c2295c5b7a2dd7570c21128112e2e1a0ed1106748f8919382f20a7e42d84b7e0190e8db7434c035580d9c06d603720126117ceadfc455d0b80017f6ae05049f212a00a2ab77a582624ba17ce85e61330222d8185e16c608008be744cb0265cbf64b7c10f388a2714fa2dde820022f9d0af0057907df21790190e906216bd1bcc16f622aec0bcca87a0930893e425402f9d48088c8746dba1a601a8c06ce06db0b76c1ed48a2715e1a9f60599824ba196e05e4020022c6d6e1c100117ce8f2e43c701d581e4e05e416e00321d1b6e869806a301b380dac0db6037202fed196e0b1b1330818690b628856116f0aba1272232dd32fc2dfd6d9419c51c0e870446e701ba01c7e0e6e074b815d921be17c25b12adae56c222f3d68f4126117ce878e03ab03c9c53a61ba3083c8321d1b6e86dc46dd236ed0d30069a069b81a701aac06b1036701b581b6c06e406df01ad00d880bfb48c1a32b819aea661049f212a409580ada455d0345d6934b50c5b08078e07938b5d12c2c19c5090828f80a59a24b919fc86f946fb237380dd40e07039081ce059d0acf356aa05f085f3a19c50f1c075607938a74c37460c8746dba1b710d30069a06ab01af00dac0db60372035f81b7c206f05fdab5450dd40705039081ce00e982ce85679a17c90be08cfe455f0343c08c215da09308e1a06570998419ae893e428a82e69162e061a464da1378153e26970a410be745e382f3c5a3c078e03ab03c9c53a61ba3083c8321d1b6e86dc46dd21a600d340d37035881b380dac0db606df01ad017f6918346570a87919ae8aba02002326d1734a9e3058b8ad250c34885609cd05f44338a121050aa28f80497233f90df286fa46fb237380dd006ea06fd01c680e300e47039883a780e70094f4ce48a7d115bc0c87567e836e91a6e06e1167f029d959dc8dba0cac336e0be88c8746dd234dc0da82cf543310b3b83044993559dcb38a2926b3a2156e14c60dd406e93481055e14df05de02f822f3c129e88e614f8a8af8338a1bf80e70074c04a7a53702f84100511d42c0c42ef0329c17348b7e434422959164e042402d2858985f3a1960156e053146bfa1a601b6e0dbf03222182866bc1204221c96960c6a04d4054f138a8288acc08358835fc139e297e17ce866e4305064085f3a17d1590e0ee643488b22115be0aea08012979d1d2c8e9743a623a6917d4060902a0037380dd006ea06eb847880ce41ba5070b81c501cee07100304213c40be8912444cf078241dde89af15e3213e4186c0629061d018d4143607804322247e924088eee46dba8078234a0698114921ac40ad004e840892c7c58fb2c7f4348040090e98a8f8037503c1d4b9ea8ee58f80692028aa5e78304813c458522c4d43490b1bc589cac4642a0029f81dcc8eef428aa584821a0321d1b748d37035401b24585a0ee64447869010f0086e64374a1661165e8dce037502be815f606f90398039b80dfc078245dd817c1162c0f0745e78253d11cc0b7a42e2049685b78780961a8b0310dd42c4303c021a48588a05154af525cf02a00ee68200a17d10dd20e1a0394039dc0c10979a431482ce90b2006210417a109027b410d058609a404374a1ba960643b99585a86915857091e42b504908c2b06a882a02c0e85b30b095111c05b40f0105b403c0210050be8ac19437501ba40e500e770304218a458225e6a0a2a985257de19c60a2a29f45475094f4240082f837501204886c161416748590105f11e2121b11fa8338a1bf80e70074c0862217c90bbc0bbe57db0b1e058f818210b0c20be0802887e0443882f8375039dc0e90af860c108671473b239dd1b9c06ea073701bf80e9810c442f921780177e10c5129f0c6e0a0304e010350cea076d01e20295696d822a504014b9c821ec088420be0be8abd91309a19c116748b3b461f8309c30445bd42fa41001086a086f103505f44338a32f80cbc060843270cfe824c23e780f000765127d040142fa2276809d826320c1105f4426d026d94faca898577e8b66151810ea83490ae94577287a007cf2ae983e94100117ceabab426502658132e04cc075781dd00f4a87a845cb0694d0ad2693655c0aba80288ab8d83ee22e587df42e59570410050ce2a855147c097c455c286f946fb237380dd40dfa0703839980ea2073808752253d09040bcf0be8017c1097c85de15aa8cfe95b88253d1bf48dfb437f237fd1b9c06e80375037680df20e3f0737038f81cd606e9074d824bd55c20474081e8adcc0aec8671550622ab8d5f4a83c0d122b1a08028671425a08db50dd40705071d81ce00e98075208752ac1053f6854e056d8ad2150aa25f1024102f3c55c284be42f821be50bbc0dce067f2399856a0045c045f820bd08e8ad320be88660068fa18782e4c17d10c10858847370b170b632ae515738ad110d12710a0930ab2745cb01da01e0e0fde4637819111b6e86dc434c01a681aac06b6035c024f908a005014281213e15650055843df2177809a805f0455d02f1d35841465571c100109308be743c001d940fd287ea4637819111b6e86dc434c01a681aac06b6035c01b181b36093e4228014050a0484f855852aaa5176c05a4441f830682c0415610bbc05f0455d032bc178e997e080285f44338a2eec55522a04133929a110be0892e455703438179e06f9437d237dd1b9c06e806eb839781cec0e0f03988386c0b7405bc54fc2211c161c8e061fb68b961fdd07ec45cb0feb8338a98e03df44198200ca91c554aab6a08008be74577815e135fc100117ceaab4556922bbc0af0059642889248956421444547407d04637819111b76869c06af01b1103a419c5557688ea0497a1be51bec8dce0375037e81d2c094f5554a1778d5f41444080084985318224e8100c049a53a307ec03ee0aac04d583dea11d4092f437ca37381bf40e961553894f934221555339419c54c70a7ee0ce2856902b2029f814fe0a7b15378a9f80fb80780134423de91f1c86ea037f01c140e42074c04a7a1204157c057642aa833f94d0885e805dd812f90fd284580637819111b6e94da022e01a601ece94b9435c9505820022f9d54f28aef02bc26be8200212614c60893a03c402018080c049a14e8a96112f3c10050be8867143dd23e1d11d410220814a24bd0dd406f9437d21bf80e0a072103a6043a91b9c06e804a7a1b981cec0ddb024082af80aec8555067f29a110bd00bbb025f2a4d1117e045c04cf020bd13de91240a4a11d885f3a1918191c0cd64370a34dc1b742a3a07f321444ac7410a40834206a195e6e9216dc10ea51ee253c1222698be0c121822097c908353f90b6f130a253c147b886ea0374837d83050a35b037a25eac875c32bc66dc2dbc21d486ea0374837d80e50092f550d092e8643a47c53584196809ca186a0802847411b6820bd129e843206fd22cd91b9c0b774379065819af067142b08a7f4be34253d1bf48dfb46e701ba00e380e6e0735aa0284bb896491b6c19c511d40558467581778b6bc9858338c2af8663c99990bbc99ca33f61b3a0ce28d0e06878b7b94080608849f812a00d24a76e12be09660258a9eb82fa21838184c27be125e86fa46fb21ba00dd40701039c067244b3c100117cea1200baf82fed13cc89e74271211c8338aa72512be0aaf0497a1be51b9c6afe0b6c233a30ac1b520b3c16c20f100400424c21018126e07804777a29f92bd4a0b950ae295a14d92a6d811cc0bbe0497a5e2d0df286fa46e701ba01cbc0701072381cc40e8805ba46ff0b6f133c015d951a664ee0802849842fa219c51ff60ed7078703d5c0fa807e207f522e581fae88e60497a1be50df48df646e701ba00dd406e6038b039781cec0e9606ed81cc40e880e9e0390816e80aec855914ae01fc116ce29720417a10600b0a051105bd216f909640bc6064b0109519fc861402b082afc0caa87b643e4a146420f0124d453d832d8127c89c612f9a446066bc1444093085f44338aa579157e0906067f22f18515e107805bda1821127c8ca704ef828bc4c74865602f2a65f83e4a32d9348416080bc42dea08028b7f142a8a3e0524a8907149d015d90ab228904238824bd0df286fa46fb237dd1b9c06e803750375c0de407460380837ac1c3629074338a158419fca930547e82f184b3c1c85510686ea0238837d8497c22b84b3c12610a900a960d7907d09477a11c4125e86fa46fba1ba01bae0701039883a781c36a41a125c86f9437d237d91bee8dce037401ba81bae06f2038081cc41d3c0deb03908386c0aec855902fa219c511cc290c468d833f9178ca3ce0802a90642b08a215103604525041040142fa219c519fca8ef45e30259d515e0421293b040142108449013d48536198f0e96530823738120e06f9125d28af0304230dc0c4027ba080286715449024b90df286fa46fba37380dd00dd7037301c781ccc0e6a074b01c041c1e0e47039883a781c3607290417a33f951a428c507fd81f89463c2dbd34042f9d0c5c07fc53402a2e916cc0b270320236e91a6e06d4173528c347aba9a0116dea2ea0be8a8ac145d02398178c28af0304216440bd217260bc228b70473096784af01150515e2382465382df90d1085a90b13112c03290b7e858b8b5e859382c7c0b9288e605e302f1c1734896746d3a1b510d300d3706dd0a25d0abc289a03db2144144cc2dbd1b4419050c6a9ac2158c85f442f4aa228511e18220802890712f8882f84eb904d858f060885f3a1918191c335e0be8912c02ce230780c1c858e0ce28d1b51010401471fa412c390c10050ce2a866049721be51bec8dce037501b981ccc0deb039081cb80e70082f42bb234780b928430058f8a1a9177c17c218fc08c64233211542dc41005120e082f43732373d1b9c06e8037a01be41c7e0de60497a15d912bc05615041282d1419a84c873b239dd0e788dce0375037680df206fe03762627941c8a055508ea83c140fa81d82fa2a0f850800608473b237380df264ee0c9c280b19bd27e81310193b83a5237680df864ee4cb605764473024bd0df2a5b04fb904b04fb306e40d1904014417a98053f9c9fb53e3c11c4125e86fc46ed01d2808e2092f437ca37dd1b9c0dd7073b0386d3e7c22f84634327940ac179132fc43042fa4422437341b990dd88dce06ed0385c1d1e9fba0ce28cfe447303a594b3824be08028dd6070d820bd13b627ba4fd01087034425b580e9c8e9e474fa37380dd006ea06fd01d180df4264813f5092f8375038681cee9fae0aec8e3f4390a37380dd40e764fd906e64376237381bb40e17039e27cf847327d9870d01d213e7c24b94c30199208028e8f43a5237381bb406e603a301bf0105e892e44838241833241bf14f928dda0e95092f437ca37dd0df88dce06eb837681cec0e1b03a5017d120d4259b066fa27b90c4018220ce28d1b4c4b04004200a2f9d0be886714473024bd0df286fa46fb237dd1b9c06e803750375c0dcc0716073b03a580e020718039883a781bd60721070d81ca40aeca72542b482b3814f60a7e13bc81ff01ff60ed7078703d5c0fc407c947bfa2afc19fca7830b7409e15133c09b6026d01821105e861604ed0109817f689ee4926a18d40c52064447eba1b7148a6869a020ca3c284f52299c527c17d116cc269905b383f5d0fe085e204b3a538428ec81fe4d008b6605f3a29fc14f60a7e05df0259d113c276213b321918191c0cd64370a2db81a6e0fe646dd158e85f3a9cbc4eb68bf64dbf0498454b02db80fa08c6f032224fac280c100117cea7534577815e00af226c013620fbb8200a259d113c0b6e139d898c04e88082f45b7898d50fd28c6f0276027a9133c4fb6080285f4440d810844e7c149a1ef514e8428c2299c4f5410010be8880602030979d1dde87794304881fd0c10862912c20780820022f9d0994099604cb813301d5e077403d00658cc1bc100117cea71a426502658132e04cc075781dd00f401a531eaf270803fe03fec0fc405111353a713822a89678338a1a2419fc8cff12c2a4788178c0967444f09b2c08aa1fc24d008b6602888100117cea6ff4577815e00af29b264df6a341463782db87f349b8109308548054b01f584dd6262d537902db83e846e8c0cdc8c96135e81ee914ac899e35e5067142f08178019fc87d0455f86e8c1f0e866e466da19691a3c9b710f102630130a07ec8338a9b650bc26afa12cea62d444f033fc4b0a91e2136589b39169c0688464b250883c1098c04c281fa60c6814a40c8926c007dda2ef812ce889e063781911168c91f70db90b6b03ee249202cb42f9d0be88c96064d01a2118ce0b7e4322244b01b6e8608434c0185888fc2f9d0dac06e408c38bfb8288a1ff864d258583372336d193498de0be88b66134009a641fae8b6703f8216082f340b3b4d4a269b8288269a82f10b7e8c1e07b685b5084ac3f8426784f5437ac1c4c0721046321411142e15da09308c8746dba1a601aac06e41330893e862b9476853d829f84c6a90291ef50671439c01d30218a17c20ce286f946fb241c51b9c06ea068f03a58d1941c851c8c86ea06ed037d80e748da64cd486ea06fb024b912ec097702bb25e8c2f841c840e70057644bd85f0933221ba91b6c19c50e42074c38530abb02f3068c8643a1a312d4e36de16dc2f9a08028e3f4390a37380dd406e606fd037d8125e892e423a020bd090008e6129f092e437ca37380e2c071a2453092f5321092e8497296745c7c5f7c08e4253e4c3240f6135e0aa70a51093e455b102b867f23a591b9c8a32125c94bb0a750555357d0be74657240492a50f8e8553826bc527c26dc417c21982c942c9d2a541ba80dd260a20ce28721039c01d300aec90ce0be1092f530c092e88350cdf842f01200129e895e118d05f4437ca1bf11b9c0dda073b01d292d9c120530141005120e98121a3c17aa08e824be16de41160e9025b646278cdf8200a3a590e988e9b46e701ba81bb406f90374837fc125e892e4417a120808e2253e08028e8f43a4a1d291b9c0dd706ed01b981cec0e1b037e020bd46d48846125f047e055b1719837321ba51b9c06ea037c81bf8125e892e4473012084a7c10011dd40785078721e240f1808060203096440f0085d112c30971520048e9643a6237380dd406f912e3a24b94b9e24e452e59ba4853d829f80ef290291ddf065a032c81de509083c1e1dcc85404b0b0be74643a36dd1b748698069b81b580dc20bfb4657096e01dcc854019b70b6f482d19c9129f05f4473b81d200c108cdf460f0cde86e70e7685dd8160817cc8e6e4737a37380dd00e56072d91b08219082f82fa238681cee074812cd841a80c108cbe19bf0e6646e706f982fa28da920d406140ce10c5604db0375d2c9c29e852fc386c4f7c43182f849391480e8540053f84920190e8dba469b834fc162e0876165f0a771203a4e492be818d40c8891fa46dd221d91a6e34fe15f6078245b7234a85f3a901c0d1206720dd2893910c1211e20dd18336d0cdc8caf032c03258403c060a064d01830190e8f0743bca47e91dde8dbb45cd81a701abc06c412ada7ec10ad081aa0ce28c7e0773213042052a34a456d21ba816dc054e03a001d301d3e04fa067f218f00bbc1a220ce2a51a454b8153015340ebf07a301f381f5e07d807db815d90d240e3f4390a37380dd4071a073b038684a6225251272218d44812914e0be88540053d829f84a420f2643e223dd90c1094d644ed02418537c17d10c2c06085203a150014f60a7e079321f111eec949029ad0400424c22f9d49c28449022502258112e0eda076d81dc0080404050349093f917d424315283a4078dd1866e85670150014fe0a7e043b234f90d3406b0035c24fb85f3a93c049f49012135c27fa486c11fa48f122bec0a800a7e076722db80eaca34a0eb9241f0322236dd1b748698069b81b381a7e06e112718336d0d1416c248082f9e0a800a7f10ed248943f201a4849a88b170924041e4190e8b2f46dba1a600d9c0db648510be7524b292d42f881140125e819111b6e8dba434c034dc0dac06c905fda165948128afb053d829f80fbc87c643de22db9036c4920190ea45f42cb236dd0b40069806cb859e820022f9d0b2a058c083c8321d10348db7436e2106408340836034c01a681aac06d60372035681b3606d5036d02fed0c6a0c1b5204a333c192e056a02b202b3847b41a3208008be74924041e4190e85984597a36dd0b180698040d21b5815fc2fee08008be7522aa316c0c5c0c5e062f83d6c1ffc06424349036dd0db88dba434c01a681a6e0d2f035c0366c0d92246d02cc22cbd0b18081a441d820fc280410012280245f43cca165408520ba6040d2905908320b6e05a307f1820c820d8280410010b2c8837477d0be749240321d165e86dc46dd230bd217c90a4486e040045f3a1a480c88949b48fd236dd0db88dba434c01a681a6e0d2f036b01ae00dc2244005fda2bf8b28c100117ce8b1a06178206919b6883b041f82b38281490c521a42f9d182c492617ce86350b740bfb892402c5c597c1a681a6e0dbe03708335940ea8f5247c2902608008b1702cb220dc1034884e0214016c50d14186a33f6905e119c86f446f5237380dd00e56072d97ac8b9d8be7881c253c10dd408e60374837d83ae08d8209308ab602ad024f909f004500a03069212032460c643c2f9d48040bfb4cfd86d688f1018d408008be74322245f01b6e86dc46dd25d7c0d30069a069b81ac40d6c06b9035c01b240dc20596466da19b90852060c040d2106427daa3e44900015448fe413e0fa84126112b62eea15ac0564056723d3820c820d8281440e1221424ba093085e6049f212b90bb88b5b168d06801937040045f3a8f0508320837041b0321d1b6e8dba434c034dc0dac06c902cb22c5c17f6863527db06b80a051857476d11404cfd8d2f82002321d1b6e8698069781b381034884e16bf0400453f029fc33f48698069781ad80d72081a421482138085005964643a28580db884f8034d01ac00d8c8e86097224fa473c058144d71af285f3a305818344e2a080285f44497a1be50df48df646e701ba00dd406e6073b0376c1c7407210417a18210aec9126084b0540053d8791853d8cdb82fa219c5191e064916f705f44304226ec892410050be88b7b45bd2309c46ec09674211016982c4c19c51a1c05540cab04e117f706d00369206b88622177867f42768304410050dd20df62fc5106a13df104e125f095e0259024bd17cc90c61bed0671467581784adfc60a0497412e84a7c2579044c37380de860a229e0892e44af860a10ce286f6486ea375c1a1e443e0dcc0dfa200f060844ed882f84f7a470846741730172c3cba11d453c615de05780b2d0be7463784e290c88860c088e0db785f3a1918191c0cda434911de820022f9d0994099707a7216d00d24062635e50400424c2140913fe844909f11a5702bb25b990e4488ba06eba08a8737240bd10ac454848fc37ecc1e441152b5c22aa037501ba41c340e5f0399039dc0ce2a2c61179033f90ac20576518408c311cde873943740375c1c7406f602ac212c446742f990be4896602f422c78ad281550129e90dd06fd25678119c8dce02dd0377c1cdc0be64200a17d1177608af440f810800844042102df21950a4ec10050ce2a2e00b6e0885417cc8d0f10b3a17840aec8dfa46e70377c0de804664467214302ee422be177e0be6473721ce51b9c0dd706fd01bd808cc88ce445d91658200a17d118fc0adf0693840091d2e985343740266c099c0c07038a01d08b1648a844a7c8afd2db822150d2da2f990de8905c42cf0671467f215840aec8556086e85b70d2dc1ba81c345b720ce28cfe42b082f380aec85f242ab039b921ba0dce0233237e8c5143a591d368dce06ed01bd01cdc0dff206b05d11fb705d10f2b0dfa42ac2373838e417443ee48a505f3c17443f54196011ec066c448fa28ec298c2f9d3aa4862406230bfb8fd80ee6824c22b69156e0abb05171c30870b96dc908f08415142431dc5abc10050be8857a057b15c38338a76283c3821fb510784008357ca1ff45b3816d04480869806ab0823d0dc086e14371237190d340d37034e034ec1ab406d506c3836e80d4006aa0320a892c44b08758076301d951d9ca12d45df81ba80dd21b21437b2375c0e7205d117cd216248a901261153c0ada455b82aec145c093e42ee02378095c84fe0a410400424c211a008d2046a0403010181dcc9fb04248288b8f6c410010930869e06a7835bc0d840dbf066da2a78445a22214234011a4100c04060773279990920899f10ef0400424c21124112c0758076301d951d9c89fe5096a26780dd4698e42c49d52468b036bd15b48d37035611528200247c109229a68446f967c873721ce51b9c0dd706fd01bd8c1e43a590e988e9b46e701ba81bb406f40374837fc08cc88ce445d8253d08aa21fd45b3867ec3746823e1e9e07de30790be7478fa3ad81ddc0f66079d087812004a1b1474b23a6919340dce06eb839680e580b3e10c381905190e8c6702da02d9c1ece87b442c102eec2d5486ec43628c96064d087310d300db70643a16d016ce0f6743da217440b040bbb0822a47552b7a86ea058f921385f3a19c50dac0bfb48c181a24190e8cfe42da02d9c1d2c8f6743da237380ba20bbb07370be690c7239b91cde8dce0374039581cb60e9e059f086a00cdc8dbf4370a1a601a6e0d5606c38454842d6750217ce8c9a02ef0865c17f686d646d7a1a601a6e06c206df81ab019b69152068b071410a9c2b6a230611844643a319c0b680b6707b3a1ed10b0416aa17cea185464d0177817cc85d110940f6786dba460c88e412610cdc8dbf4370a1a601a6e0d5603720361c1b74115210b58321d15b485b405b382a7c1ece87b4449f22efc0bcc0be6434622e78195e3daa09308ac7055b82aed07fc19c50bc20d0f0d2b894f85579d1c83ca03c781e3ea12a03caa85650d30208f505ea14886db836fc190e866e464b0174416ce104543cb21ba81776058208eaa397c0e6405bc508d95bd85f3a17d10ce286d605fda18582306118443448321d18ce0b6703cb284b50dd406e9073b86c850c1086f446f522c181b9c06e8072b03a581cb646ca1bd618a4422a88ce85f3a848c22ae8698036b02fed2306455a1934066e48b186e18baf826984f3c283c22b0846a09a4206a163e16ea080285f44278884450af40af6076301df82b881e5208008498507da1020089408960201010140eac948548c9a1a61049419300cdc86e1469b836e818dc1906145c093e446f0522826c86088ec507870415220f248ab282fc41b80db7434c208f82fa282e81e3c0795505f88370411e869806db81744190e904545b381ba80f2c8728073b8698d0b04179a03042184059dc126117ce8dbf4370a1a601a6e0d56035c81b580dc80d8706dd02fed190e8641455d032b80d188b5a02f302a7823e48a16449f22b6913ee09c702549004832c068c864d019b90dc28d3706dd117290580336d411e8698036102a7815740cae056d245848a9436fd0dc28698069b835581b0e11523d190400424c22f9d08d40806020303b9927669fb042b407b61411c860c104921a600dac208f45fda1b892306069c08ab01a8043bc1a781b6e115610ef06d63aa50400424c211a008d4148a0dec119a096017f1119d040045f3a1328132c0997026603abc0ee868ea080289ef44f72108480bc17d118fc0608462d239d91b9c39ea14fc336e09308549049b0127009825d4e0930854a145d0794422296c782dc85c285f3a32bc0d140f0750152811109bc20280200a2f9d0be886b106c70365c0d9c06d6027422fed0874060902c701e0117360b6f0822a75c80dd40dde0394039dc0c108b1e0a4b820bd121e0867422c052a42d8c2f9d40568698035c81b58142c8bfb4305045bd182e13ed436e236e90d340d3703510366c0daa06c90d3121145177405b402cb216b8827c809c5f3c2f9d4048869806db81b782778190617ce86b6036b013e017f6860a26f50be746a7a1aa10d548698069b834ec0dac0dba06e3076b066dc2f9d3c2c9fe743b103bec0bf21ffe42b402b5c22a48d56435621a601a6e0dbf06bd0336d0cb01dab451706c80a3ac7fec0a841f160e7217ca3fd404f13fe71b2146f52444d0dd005e0022a9a21854383ddd3fd0855a032c0336d0dc28d3706c39d408288014483c6e72c217ce9f4b0337236fd0dc086e14371237190d30069a069b81a701a760d2f06a3035580d6206bc036701b580dc80d5a035c035f80daa06da06c3836e80d4006aa0fe0a3b680f1005f80a55a45480a2005123c6f1fa40fd607ec0145c1fbb0ed99fb9828801448f13410013f621e2f4f132612911be13fd4214081a8f851f1982002126108d00469123f05680fd3a79980ef285411ddf0a2e08a921484f80c100109308be74fa787dbd09c2061904e3813943f181f9842b41e4f8200212613f1c081a4fbfa1068123e8a5b047b046dc56d477f1156e750208008ad7056787e0d08041dfc4290a14b03c5a12460800881a4fbfa19c8fbdc126123e08491423711a08200212610834091f447b024f9116e1dad42ee22d9c0c8085a116bf0be745fda7da50a200512056b9e378200213c43eac11520f1ba271825f6855a09fea20dc15b4841a060da247d13f40a5e08b9a419d16b41a3208008498422502258080a1173139f06350a010400424c211a008d4782a08008498428887ac13e5684680234811a80f101f350777a15040ef29f38048fa159839a47ce616ce1e0a1afe423e0d548d3b06e31cb08f0e014810ad0091f46a7a1aa90d300d3b036b03718ea9410013dac1f244a55a7aed1b748428293f04004f7f87c043e141f1948a921ab12e888d370214021bcb64410013e288428042b85b7c4f3c7c410d300d670bb0102d8200234bc0d62081a4274a21bca134100117ce861808c88138819b6881a4371221bcb9d43aed0a821d720800849845f3a32683c201e1c0816a10a010de1d8a051707b603dc68618030c8464419b6881a46dfa1b8508940897034c034dc0d9c0d870ea02345c2d94100109308be745fda36b90db2869a069d81ac81a74122c09d30568048d85208270013843d760400424c27b11089208960e5822f9d1b7e86e0434c01a680dac06b805fda1828280410010cb00cdb46dfa1b890d30069c0697835a8f59410011db414ab46dba36e90d300d37069781ad01034886f205b1e990efe078bd3c101ea948a9273486ab4196019b68dbf4370a1a601a6e0d56035e035fc1b0e0516055b8126115b48531447b11b785f3a32683c981e1c0f3207a083d168618066da1b853c4c8d3706c382ae8ea04100117ce8bfb46d721a680d6409ce4274210a09d8c100117ce856602b4079983cde869806df8336d0c300bfb46d7236bd0d340d37035901ab009d0840522a50400424c235580d621152422502258080a11f209cd04004f298498820021261156e0658066da36fd0dc086e1434c01a681a6e0d56035c0361c153c0ada4f28a11a008d414820800849848a921124112c27fa1db407880a55a15081b6e8dba46dda1f290d300d37034e035580d5006e103620454819b6852e052f02b69147c247e08008dbf46e321a601a7606b10355078784e7c1508150e1ee608008498440d221dd0894089702da0b5f8200236fd1b8c8698069d81ac40d5404e642140215c248c1af91afc8698034d01b580dc0754a080084984f03a11a80a841d3f0ef30d6746b521a600d3806d603711d528c251e08864d184a85438eef8200212613b52840a02250225c1db404020202876cd3bf60a870eb91db00ed882f9d0cb01d3f455b8336d1b7e86e04370a1b891b8c8698034d034dc0d380d3b06bf836380d9c06d60372035f80d8c0d8706dd01a800d9406aa0533223ec3ba48568056b81230148e8c9a05fda47710d1885ac190f0be74edd0770117d41d4045678291d12341dc50320248110b680b6715ff0be7463f8305816be85980b1d0be745fda47710d1885ac02888c8785f3a326814760bfb424924771162e21de0a843aee211237ea0a2413ca1ad4869c03711cb08eb584008657113483e2a15047bbc1508150e1d6c4673876840f7285164e6906bc824c275f822a41d90451b828d8153e066e449f236fd1b8c8698069d81af00d540a2e447b091f8ec621960156e1d7619b707c5051721af11af68698034e036fc0db0754a1a9e0dbf03372336d14760a5a123f0d56435621a601a6e0dbf06bd0336d0cb028ba0dc28d3706c38144456d45da5179e48960dec90dd46eb81778887c1444eb4411b8095c8419092504984e9e074fc0f8a07b94ea6a1a601aac06d608a9075490dc086e1434d034dc1afc0d87054f0148115b488de055d893e85f3a19b919b68c9a06570bfb85f3a1b081b7e066e466da32681a2c0cae05fda36bd1a6e06ac08a902a7856d42adc0cb01057339b14ab43e521f011b6e86dc434c01a6838948d7e054f8237829042f9d0f48079e479fa32680cb42fee08008be7426482658132e04cc075781dd01e8e080704070711109501d1b42a11d0482f086888e6a03ced177c05110e7e272d439f48aaf02ab019c50d120cfe474ba1d311d3486e803750375c0e2807420388013e43a040f3e4e691c4a82fa231f809d41c3e450da30ec63dc1e71153c72be0be886714e5a815d91c7e87204390a37380dd006ea038b01c681cec0e96074f03868145e0689067f271410d300d560e25045481e7c84ea0e1f229bd0cac0479066da37191a7606aa0248a10d013d49ab313dd055402889cd1834c1cb18e56872bc0f3884984338a1a24396a0576471fa1c811b9c06e8037301c681d2c0e9e067f2178438a0869806ab0712822a4093e479f22aec09d41a9338c11c9542af01a601e7c8dbf032c0cdb8bfc04548998415a0158e06890e49a72550d300db70320a321d18de0b6607a7217800ce29c990e28033f91d2c8dce07371c96874f21ba01cde1a5d17cd1b310bf6079c824c217d10ce28576471fa1c811c8c8dce0374037680dcc0e1e071381c681cec0e96074f01ce819fc85e10e2821a601aac0d5b0ce685fb0127c8f3e43ce213a838c086e1469b836e809f404f9050d2286d08b006414643a319c16cc068842f8a3298178e0608425ca30ec08f229da0802866e466da32580cac0caf0344229d90f508c67023c8243c22f4882f421a01368d3cc36dc1b7e066e464b01a2118ce190609308d5606bf85d1849f438fd205e710e0a2270ea212210060ce2872103a60693c2bb438b81c6e0a2f0a710e3f0aed1c2e4e1a21a60386a8ab7386319cd38630dbf066da19600a843cfa0a4088de127d1c0303ce2521508681b1a384f0cfe42b105768bfc05fb122a4069806db836fc0cdc8cdb464b06c7116cc133042a701a24210886580657835d90c828f3e43d4234dc18ce1c0902bb22af8129e91af07a722da8d31438fd1c8c8dce06ed037e80e74513e37969b1a421a06fd10a9c1bd6424c236fd23e086980256035583662093e4c4785768de9a6f950d3006a106b781b081b7e0cdb468b0223815b487a5426002da808a227fa09308d5608a906f590dc086e148f821a681a6e06b806c382b691576093e44ab89fe866da32bc17361ea2379811520dd282b690d88869c06dd8c878cfd8d56824c26ee10a9c0ac70ddda2d9833f4869806ab06cc40aec8e3f46e7037e8129e84b4236f1b2507a722d9cda4c6e80374c915246ab21a601b6e0dbf066da19601e7c8c8742af02d980aec9b250ad723d39111c68e236ba6e8a1a2c0cdb488d0c878d9a21a60db9417d10ce28c7e056d86d7421d486ea0717038dc36d811520db921a600d121b79079da2a9c0aaa0cfe474b23a5d1d348e9b46e701ba01bae0dda073701c500e84071006ff817c909f2094f44bd0143914348c3e18f704984dae2177817cc8e6e46e7037e8daa41b081b7e5f66093092580248a25b849f435590d300dbf066da19580cb00caf079f21ea109d40538453b228bd121c159e129f0b66369704984338a35580d120cfe474da37681bfe094f425a024f911bc052046bf21a681b0c06e02fb71af205b70f4e824c231bc153c0551032223ced1b6e8dba434c034dc1aac19cd0370824f91e7c8cdb425a032bc0abc094f4acf07a8834486cb80aec855902af0673479f419c51c7e8e4646e7037681d2c073a067f217785f344414129e8560087c97a58d61840188a92246c1aac98230a41079c483b97ec8d2e86b8917b41b1103ce22db81e9c8c6f0bf706448d788100516dc0f4e4d7aa37381bf40716038d039d8129e88bb0d79815d90e408721439121ba00dd40dd70378038680dec1abd446326a4834f28421115f0e3f02bb2153818de4e2a0ce28559056d815800ac2055e04a7a3cf91bf48dff46e7037680e9c0e9b0cea8cfe8200a6ac5314886ea0374838681c5c0e37073b86b390ac0094f46fd237380de804664467222e80a181772105f04014d5ea6ab50aaa054e09c5231bc1e9c9ac046e701bd008cc88ce445d14868338a3a580d1233fa0be88a2f05cd81ea1334c0f3e4275027a913dc85384308030dc30441e710ba207a54bf711568200a17d10aec9378071fa1c850e448dce03750375c0dcc0dfa073b038680dec094f42332233908b8082f421081080224809ef452b230783044448456d417d10ce28aa704d7869e50ac0056102af0253d1bf486fe46ffa37380dd40dda070b838bc1c5c0e77074d844900a300cfe430423298294417d10aec9378071fa1c851b9c06ea038b039d81c3409ea4892027bd09d40608428c03078294412611b7e91f0434c02378b964697c2fa434fc0d6804f210ef0e1a073b949a82e8980e85dd85f18200a11992f1808ba105f0560045d815d92f42119a349604450c4201444d2742ab867f41454306e8ba6338b093f0d1ca2ba820048e9643a6237380dd406f90374868f508028886021f082f8cada17b80a221949306f0515346f0b6a0f4b1a3103ce21440088a60de0e9814dc21891a2c022282e98343c051133f3194a02229a22837321ba51b9c06ea071f8431112cc15da30ac1ad2174c68820e02259e340a1a1d45b319608288819c533fe057644af82598155e05560497a1be51bec8dce0375037bc1c3c0e27074b01ce009f20cfe4ce4817c10d1c17b7122d0e3f4390a37380dd406e606fb195b82ac815781e7c99cd434c036dc643c24b90df286fa46fb237380dd006ea038b01c681d2c0e9e039081ce033d4855433bb067145178677515b609660557867240be08cfe43d423468334c05391e7d067142bb215640ac2055e067f23cf90bc219cd434c036dc1b7e064443372319c192c1a221afe06580a6106b8483006448338a2598155e15930be119760cca06680125c86f9437d237d91b9c06e80375037e80e2c071a03a3038e80e42073804a7a28bc0ac005764cd501ea1179e05f042ef013e82ac42dfc334c0f3e434497b6865b05ec51b7e869806bf82adc2984100508f2194a0beb8253d1bf486fe46e701ba80df206e90831892f8200a661d08f2194a0beb8253d1bf486fe46e701ba80df206e90811892f8338a24b90df28df646e701ba81bf40e07074b01c84129e856002bb2155419fc85e8045d84be853f029ec1e768f3e42750410d0abc1022037501bf81c3e071503908253d0aec84810894a1178a5cc1ba837f429f81e7685543193195e0c421956849f85cac29de04014497224bd32940471105f0401487521ba80dd20df60497224bd3294082f447383ced14fc6236120c61e60ce298c0449f864e90b94193b437ca37d91b9c06ea074b01c8421889002323508e6125f18540338a63fc1e768a7e0c95261fc174c092e437ca37d91b9c06ea074b01c84323443123230190b05d3010050ce2972b0497220bd0df28df64238837380dd4178b474b01c8412cc05e121bd04014338a17402ed2082f4238824bd2f1686f94838a17841b9c0bce2d99040145d305cac105e84710497a5e2d0df2896606e705df81bde245a08e405540c648636c31dc84790c7a015d90e4286ea06fb18a582ac815781e7c975c452fa1740c2d419c531428494437501be50df48702039081d301b9c06e802bb21c580ac2055e067f214600bc214e812cf06714c3f812510df28df646e701ba81cd40e96039081ce00aec8561067f217840be28be642e805ea853d83cf90abc05764390a1ba81bec102942eb18438c42061c4312498a4437501ba41bec18a84c3f222e80ba0046643d421bd131388dce053d837e81c0e0e96079f2253d0abc09062a5304014417a239c174c24be1bd606fe2bcb08bb129f04014374837d8105e88e709291875045d011990de88dce06fd0381c1d2c094f42b01529879da29f8174c62361c7e84b421d70401487521ba80dd20df60497224bd08e8187f105f1002474da37681bfe17eb129f090730ed10ea4375037d82052092e479f2241c14f607a8423c82418bea415d90aaa33fa080285ca087521ba80dd20df60394024b9125e90634200a12000864090704a7a1ea11bf48b9606e701e951cdc0b3645bb8be683d4235fd22305ec60d928d3706dd0c87880123a590e988e9b46e701ba81bb406f40374837fcc1e419b9148c86e0434d0d7e8200a10c410bc287a14fc0a7b079da3cf908e414d6448304948200a1199119c88ba045d94ea83ce25fbd16cc1822480123a590e988dce037501bd00df206e90c07824b9125e840142332233910bc0420105f06980d7d1810425a0603c3022094f4875237e91bf686ea06e701ba01bec06f406f3024b90802910b08cd08e629e1180d42eb016d03d2c12612ff0093e4254043a90dd40df60497224bd08f208db084221ae51aec8698069b81af80d821081079f240a4bfa4355d0d3406ba210908ea125f0f3b453f02a7c29041bd9292a2f9a190e8db7434c01ae48424100520048e9643a6237380dd406f9037482e98125c892f424010638200a24b9125e848020470a7e054f8336d1a2c2b6a0904048103d423cf92f628cb6088b85328338a25d80ac4092e437ca37d91b9c06ea074b01ce019fc85de0be10be74697a34e90d300d3b06c7836dc0db205964322230585fdc2c582494455a09d4286e0be88481029ca29bd0c40331a14f60cb619b708a705aba468846742cf85abc43a90dd40df60497225dc12ec05f242bb21ce91bb4391a0e448dd70ded05f4459da5e680c1c182212ee17ca0be88b36430e0b3b8371066e88c8913d837321ba51b9c06ea037c839b80dfc092f4b918be6845308ce8497a4428862419c51bf48dfb46e701ba01c7e0e6e071f015d90be48d1e158d06714238824bd0df28df646e701ba81d2c07210a6f90c484ed053884f7410844f541b990dd28dce037501bd00dfc08ce422a094f8338a1ba5244a86ea05e701bf80e9810c44a6e094f8ad904008200210e4b9941458298410052e56082f447385c21125e86f946e7037e8a4e412610a90069215b50e4e439421ca51b9c06ea06eb839d81d2c073803a496fa847b02ad852fc35590d588698069b8359c1b5e16ea13cf0be7461709cf831a911f888c89e782fa21bb12e448dda03150313c0e78182210dc206a0800881a443ba34bd0d301a7a1aac24fa0dcc86e946e701ba80df206fe0862224bd0960253e0dcc86e94912a37380dd40e8f03a60557c8624255c280c1af01afe051614bf040046d721b610db2869a034e034ec0d800d7b069d170b8b798400840d2145808f8297e21888be64375039b91cde8e2e06e701ba00a300dfa0380853a0129e88eb12cf05f442ea82f990be4955f4627818a8304434bc2964206a13cc840045f3a26fc20fc0bfb4a53881a85f3a311cb67441dc36b4134040d415d91c7e872246e70375c29da06f6119d0d6a4b30049186ad84b98200a17d11334099b13d511f11aad05ea0be10671437321ba51b9c06ea03a701d30998c56ec862418945fdc1ba83a643a5867f42eb80baa1e560a2a15da1a6c206a080285f44577015e815ec0c0f076301df81e8e0f9a03e703f190fc807e507e781fa00820082705ff830182b2407944b2821a580a2a5a9a0ce2894f44bd017a0118e8cfe45df88af834c06e482e916a3837a0385cb09c19c518fc10454ad701ba80e3207480b45015d90aa80555086e811992cf2166444bd017c91cdc8dce03a083a580ea2063e067f2197868fc2b6c157e16840a1e2327c0bbc42ca0ce2965f0467225780964167b45f32327ca3bc11e840d433790a6814a6117615b44338a37e91bf68dff46e701ba01bb40e3f037c038d81d36057642aa833f90cbc16650244813a853b42e7cacf4253d1bf686e806f308be834e06a98338a1bd10dec8dce06eb83a580e44073902bb22afc19fc85e102e90be682750a1a82c6081a8349015000a2a1628456f8349c20048e96474ba3a691d368dce03740375c1bb406f40727037980e2807420388037fc08cc88ce4b15858c8129e88bb07b321440ae2431f8127e0454027c822f909d40c7b14370622031302cdc7dd42f9d2c200f664288057110c4406260312031181f748bfb459ba36b90e50872a434d01ba81bb406ba06f581c3808cc89ee422c14ff8338a31f80abc04ea0af6a24fc0aa80576471fa1c850e448e464ad7237380dd40dd706ed038781c4e0e6a070d039ec0dec073a04f7227a9119c8c5a44d7812c8173c04f902f8a286d0d1c17aa2bc60576471fa1c891b9c0dd706fd01bd8129e88bb08cd15d9445d811990de88deb46e701ba81c3c0e27070d1129863f0253d2b9e8dfa4acf23738173c0e17073d031684f74253d1bf48dfb46e701ba01c2e06f8071b027a90912052414df15ba07dd21744adec233923442d5a0bd417c608aa2d5a208a8b364375072882e60567d0870043608a02464497dc289c29b4119a10de0435097da464440d438fd0e448e4646e70375c1bb40dfa037b01ce881ac24fc11760466437b243751bae548a290a3d9a0ce28dfa46ffa37381bb40e3f073703a6c0aec85f242aa82f3867f41454ac6c24bd125c847229b70c6f0c890c7e0a79053f1113c155a4242012041f7e894f46fd237fd1b9c0dda06ef81bd01c2e0e3f0727039e81d1e0e9b02332400808b006920ab7853c10bac0bae0ab50fba863f0249c166c0fba4ab483168aa3455900aec943c45370327c66f419c50aaa0a4e067f2197866f419c50ce08cdf43430346867f41a4829e28c7e046d854e51b9c0ddf037a01be41c2e0e7a0233224b908b005d605d7017401f748c5a07dfa189813de89af0457a16d0162c0511059f845591b6e869806cb81b3883fc37e81c0e071a074b0253d200404b4055f054a512f414b342eb02eb81f7485b4031315208338a1199097c86f642f40375c19fc872202aa8576824c211601176097a07b32144020f01156449f236dd0db88698034d01ae41ab41504437501c840e70057642f8a15380a4a0bb60257229bd0acc04de142d0c7e070d039ec18b409ee426f101a869b81b8466dc23390de88deb46e701ba81bf40df604a7a120411d4125208e40ba60497a4428822c26d8304410050dcc0dfa0417a11484a7c10051b9e07180417a10840840293e186e14ea194c06380d1105e102bb22afc67f4178467f412044a7c22ec0abc094f42aa05768200a17d118fc06e906fb038680e320e7b0417a136811ce09ef4892027a909288c5a429a830782954100511ac08d7024aa14541bec86ea06f588ce82a290bf837ca373838d410052044092e44f521be509b441ee20e224ba08008be7435c81b5817f68c5f08e0850a85f3a18b8320c16c916ce167a134e279e16ce0641436e21a681b3606d505dd05a484f3a34dc35a4449030442ef84a7c43c8322427bd22480c570c1105d102c28b3686eb8739860f8608855f0243825f41780889c13b0136c27aa08028e9643a6237380dd406f4037482339114e20be080084984a16a25f80acc14340a3aa102808940896076d047c90d300dbf23e7108a19fd06290c11115246ab2355d0d588698034d034dc1b1e0db706df836781b5e0cdb4337245bc08008be74320a18b80d120cae0833a1a28195e0bfb45b303ef915de057802bc83e6c0fc007e247e383f38165c07dc45cf144d82f922f3c4a7c19c518de0fbb42d9211600a2a088e023321bd10dec8dce06eb83a580e721002067f22efc5f3419c5157c0abf04a7a33f91bfe8dda1d370dce1d2d040045f3a2658132e0eaf08a9242306abc100117ce942644038203817de05fa27470be74a020503c282813fd462f82fac0bf0064149dda36dd1b748698069b81aa009228492423713b8820021008080a124608c213a382002126117ce862e09fea1128112c0402020284918232c4e8e08008be7457781010101e0bee02fc932c8200245600922849249f8211b8248c13bb48c88206910ae042c065711dc89e424f6427d447020a048641483006b882002126117ce8ac708d08461022f8093e4914012d8103489f6041f0487c17f6864148f886d6831a827e809308be749e2a1a601aac06b9036b01b90127c8bfb42ae012d812de0a16430c068c89dca4f10277406c222830be7468304ee10d3006de06df819b9147c060a193713b125f706982771117b024c235580d72093e42ae118082002205c8f541001101c080f06738100117ce8bfb48ac036b90922869a042b810a80d74406a08008be749c4a2bbc272412fb44cb0265c0eb20eeb03d081ea81eae8f5a07af84dad26e04e3e0800849842049327820022f9d25f6899604cb933089bc8644820022f9d2658899604cb83abc0eb20eeb03d081ea81eae8f5a07af84dad26e04cc20c8291980db90e2f438c237380dd00dfa074b01c8020e6466609308ac7025601249269c353e0930935d0337236fd1b8c8698069d835580d7206aa049f212450ab804b60a110498464b04d4c09248d4f434c035580d72093e42ae0509846d84cc10a9c0ac709a621a600d7214261b6e04984338a1a240c8285094633831bc0d748f4e434d046bc1aae1073049f212d0129e85e0022a8259d0e008e0646e7037681d2c0750080101a2067f42ae815b4850948b206c282002126124a41324420501128112c0eda22e70400424c22f9d25f68578097a22cb91b1e86c84364a1b291b2c8698034d034dc0d380d3b06ab01ac40d720dbe06c3836e80d5206e206b58124509248cdb433724bf8127c855c025b02b6922e2864144fd89e7846f0326d0d00190608008be7440d234bd227a869803171175820022f9d0af00579076383bf81f3607e003f123f1c1f9c07dc493da4a45192c12d4496d02ae825c0055115b50d8646c3a1a681a6e0dbe0354125683400174422e888db092a02d9c7ddc2ae8093092b2434c0353c1ace06c206db836fc09228ada4320a336d0d1406580657827ec13f409e7095e234dc0d580d760949893e824c235381acc08ff4274012d80a128d77469d8367c2d9412611aac06b1035c824f9254211c04320a45e91b7484b6047b034dc2034850a427421ad09324126125260ada46c3a34dc0d5006b403708124519b684b608b8a142913ee279e13f408b60a1504984337236fd0dc28dc648f821a601a6e0d3b06ab01ae41b0e0dba0355012452286093e42ae012d815b491590c83112e0dc31263083b812611aac06b1035c824f90ab8106746dd236ed1a6e069c035401ad00dc206c40248a336d15b484b608b8a142913ec279e09308aba0833a36e91b768d37034e01aa00d88049242560ada86a781b78092488de1937058205dd920b85b30491c2492124d492587e28200241e440d42dbc3ee441885afc1661225c1b2623ec47fa17ce8bea05f5817d817dc0bef08f504530227a04914249248b9080084984202848a109581230033721b851a6e0d8722870be7430511c08200212611034844a044b11738517853982002101408f447f20dcc86e946e701ba81cdc074c20d7121149038336d0c828db746dd21a601a6e06b1035c81ad013ce45c61cbe0732223d04004337248111b8c841e069d91f885bf2471d0e60905c20e706e1469b836e88b7c19b9183686e0434d06da82ae022d88b8c1d9516de3b5e09309161127d05984878864483550492834d0d9b82da0455921e21662229a45ba0d72142a0d3036de1b7e8dc6434c034ec1aac06aa23c70400424c2205808d0046903c403c5c8c4c454824942f9d182e0c1603372446832241b142c0c336d0c348dbf434c0db6826d042585dd82e6c080290c4437501ba4105e88a7046721bd10dec8dce06eb83a580e72430a0dd01be221888b7e437507328293053a864d866e88598deb842b0509855d019051b6e8dbb434c01a701aac06c408a90ada82a8893e84672259d1bd486e80e030cfe45df82cf82d5419c51bf48dff46e7037680e9c0e9b0801033f9177e1a220cb00cdb488b90a088678dea88bd8d56847b093e837506e9824c2355c0d60093e446f09ae88010576834d01ae04ffc45351b7e8698035c82ae82854453c697c2f9d0c8c0f170337245011b7e86981a5f11580921115209230cae0d19081a423d093e8320a36e91a6e06e1229b04b60a15081a447b811b849f434bd0d3045d622ea869806ab04548226412461b6e19062264124a157445ba0c6a1906142c865809d1113317cf0be7428521ae50d748698034d036dc1b7e0dae226b0455129f06980d730d3706dd115685f3a35590d588698069b836dc1b7e0daf226b09fa0a15115522990db702da0c878355234ec1b8c4536093084c004bf893e834c036fc195c336e17ce8d4f488e22f9d0d549132469d818281b8c19ba093084ac055d0ada8200210d80870206a17ce8d2f469d21a601a760db706df81b640cdc8bfb430506418354234dc1b7419061a6e36be1a6e0dba20cf05f443090309c344427a914348a0609f309ba026e055882fa227bd187427aa1b0e8d370dc306d617f705ba0b7904f914370bfb434c06d6887606e1834e0d6a834c0dbf86dfa1a606bfc19c518fc42220dec90dd46eb82efc0e722f9a0dd406fe129f04ba118f085e117d06ea1bed05f4461b830d868fc10b8233419c51bf48dff46e7037681c7e0e6e074d815d917cc85f245df90ce84bd843350aec8bbf072322f991bb41cea165e8dba469b86c984f3a19110d688d371b75105c129f0671437f01c840e70074c08622253d0be4897b02f4015d91a1e33fa21a415da0ce286f4437b237381bae0dfa074b01ce4129e8cfe42f405f282b08cfe85f3242345ab41ba072dc347867f419c50bd0097b067f215d91d2c8dce1c7f06ea0e7105e819fd073803a6040085f343379186e19c2080285f444cd01d680eec0f4607ab03c790a2a04450822a27a90dd4386a080285f445f3239b91cde873846e701ba00dd40e76039881d200ce08cde461b818210af4057c0b79055a053d05318200a17d11d1e874946e70375c0dcc0e76070d8182120d409da04f7221e8088220be0cb014c615f62d1a20fa396e0d3406ba0a130e9646e70e6e83428c7782fa218380c2219c21574142609040562097d055a053d8a5f82cf0b5f84df09e683740e6f8374071886e701b98417c41dc697c35590d300db720cf049843ea093e84c3813184a7c1be51bec8dce037503a580e7010020be505f4462b018a030441a44643c24b9125e8907023a082f86dba1a6036741a6836e42339129e86f446e70dfa85fda20690db28d3b1a75069806df8cdb8200a17d113b60c3a0417a21184f7c18d02d1412c05f3418a44f7418d0321437380dd406e606fb020bd120e24ba0e9810022071040146fb03868207a892f442309ea8200a1ba41bec082f4483092e86f581bf80e7008ce4233217c917cc897a0259094f86e706e6830809ea853f831384f3c15400a782b6a080286e906fb024b9125e89060473882f870ba386d1b9c0dd706fd037dc129e8481125d0aba142d0c6e02a905028276082f8200a17d109b409b60304239d91cee873c46e701ba81bb406f4037f01bb008cc894f422e082f831a850285170520828889fe8338a349c0d2a33fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18514 22609 == pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18514 22609 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b48 : f 48 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b63 : f 63 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 84, 90, 96, 110, 113, 121, 123, 127, 145, 155, 169, 193, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b48 b55 b56 b60 b61 b63 b72 b77 b84 b96 b103 b106
