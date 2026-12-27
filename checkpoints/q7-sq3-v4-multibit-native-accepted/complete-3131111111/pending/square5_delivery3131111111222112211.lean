import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12644987756547) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 22541666164743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 40134926082057) (leaf 1138699))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 1155085) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293049477) (leaf 119691183188135269272494218)) (.fork (leaf 1171471) (.fork (leaf 43433863536647) (leaf 81604190059559036492267526)))))) (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)) (.fork (leaf 87420906365063) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 96217938911367)) (.fork (leaf 113811198828687) (.fork (leaf 120295719893919480815894662) (leaf 114908697059469))))) (.fork (.fork (.fork (leaf 114910844559503) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29139004497941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 46732801187861)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832446984199) (leaf 84023517438318590189256710)))))) (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 118209782210711)))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (leaf 2080595979))) (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10671579283)))) (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 14698111115) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677861009)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 55528894308389)))) (.fork (.fork (leaf 55528894341157) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 99517145063557)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127005875364007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (.fork (leaf 26940786663461) (leaf 26940786647049)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (leaf 33538124849165)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)))) (.fork (.fork (leaf 130304812884133) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 129968307114532419996565670)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 64324987297813))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184537)) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 139101174472885)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377182341) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 56630151012359) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 127008023109831)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (leaf 40136939708425) (leaf 48933166964745)) (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 48933166948361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59928820162629)))))) (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 51132727140365)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 44535523156041)) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 1744981) (leaf 64327672045589)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 121510330785941)))))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 121510599237781)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495)))) (.fork (.fork (leaf 135804116164807) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699579599) (.fork (leaf 140202699579551) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772475619) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (leaf 147498100659037338362216648)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 147498100659037338361987240) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 149311710744885116767158446)) (.fork (leaf 132507192074449) (leaf 132507191877809))) (.fork (.fork (leaf 132507057856721) (leaf 141303419314385)) (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))) (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300533) (leaf 64328208916533)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528306077785)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (leaf 16980599003))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607261))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 141303419248833))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (leaf 4309291))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4243781) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292945) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4227421) (leaf 4243805))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4432411) (leaf 4465183)))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4440477) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4407731) (leaf 4440499)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 4473273) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4506055) (leaf 4538823)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4407759)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4522461))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4407783)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (leaf 4424173))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 1531915) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1990795)))) (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 9664421904)) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 12080021523) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (leaf 1990803))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 745507))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 113261241024556) (leaf 123156845821996))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 14698332214) (leaf 123157516910646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (.fork (leaf 548923) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))) (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x11aa50a40052108732c7d18be084a31ddb0d3d18d52852002908439963e8c5f042518eed886fc88f68cba4282614290de88cf884e8051f028fc8be08581234e919b6119d1970094604f4234881fe81cae075a078701f280fb207ee207b8770927f293dc8d08987961bf03ff80e600ebe078b81f380fba0ff722c20ee6a32e01cd01cdc073c039f03a381c5e40f70e6d465c232f119b00e680e6e039e01cf80e82074343a323a381c5e460d2319a2c5e1fccff1a31b519708cba465e2332108cd8c1a437e231bc633a303919708cbc04a3232da148a3035123c75b518d4787d15dc7fb5190986fc0acf03fd0395c0eb40f0e03e501f640fdc0fc662dcb19350c0b191a8c8c90104389235d80d900d9f2322895e82c4c5f0820021148104e22da1ffc0730075f03c5c0f9c07dd07f301fe530f2c633458bc6129eb682c79eb9c1e3186fc39be8c0e45f0451f8148420208cbf214121c491ffc0730075f03c5c0f1807ce07cf01f741fcc0fe707fb81ff00e8c8d760c3ca2b380d900d9f2309211502f40045e62b303cdd7bf912461dccbfc644ef01618094703de8c0e052202900120c850487458c0d45830fb545fd62bb8120c090424f7039a039b80e78073e8adf07fa07fb0395c0eb40f0e03e501f640fdc07436119b008d090204a38b7345af07f781fe00ff287fa07fb0395c0eb40f0e078781f281f2c07d903ed01fb80e86b1f42119b008d850484a302b281fa58b6c45b9446b016b10c6ac5ba436421b250d948d964e78035d81aee06bc035e81bf00dc80dce038401b482188095e42572124409240b77447b82e980a468c0e464f0505823c845d83b8227780b0d03de09d004f40278027980ee08f7f5ef50f6ea1be1123c8aee458322c0a13a00a3c42826142893dc49fcc5a161bf03f9e2c9c1cd01cdc073c039f01d100e8c8e8e0717815981cfec594039b2fe19fe34115228750df830f28ffe039803af81e2e078c03e703e780fba0ff722c203b9909e845631e6f3dfb7adb07de61bf0e7ea2be039bc0e7a074203a2c48da1bf01e301f3c07fc22b6457587ffb0df8747d124c0e680e6e039e01cf80e8207464747038be1fcc11508a1cc37e07ff81e300fbd124e8ac689d7022287b985db915780f7289e722acc493856b1155c0f8284f12246a404142021c4a8a9c8a3f02908404185048712527f235d83084f7768926851e051b90a090ac024fe62078f7758a54045202d1811188a7e8d76036408b782a60369c116e86c94365235dc0d780daf038201be80b508b2e059b1128c4c008866042b812c4097c84c044930be7845f241cd08420660433121991199e86610331819940cd0066c0345035980d720cde06b781aa45af245121e532227d117e3bc977e10b574308813f889d2ef5e0e680e6e073781cf00e7a073e073f01d040e84074403a281d191d1c0e8f0717832fc891a84e8028f0146409e804f502788279c8504a4f9473ba39d90ac024fe42b1815987a7a8bb71eeeaf5b008a513960c588442461f816649f0c22f916aec4c84839a10840cc0866243322333d0cc206630332819a01acc06b9066f019d41ade06a916bc8168c08e8134e044f811a90b50bca6427e82cb9e69411d00b46134e2261af2c437e416a1165c0b362251898017964040045aba18d50c8c8651040b01118116e86c84365236591aec06bc035e81b080e2c07080381021b917fc1b2b6182230dc189e05e6624cc49f8b57213f079e48cb6866f155b02de016d5855a131d0298c495852b029dc2d3a42ad2152a1448254d0df81fcf12360800882712bd0ebf61bf0735a20630df81ffc0730075f03c5c0f9c07dd07f303fdc88f40ee65eb6a2778094604d0207bb0a090b0c61e6889e84d008fc22b380ac8445e0aaf218d50d9086c94365236591aec0d77035e01af40e2406e406e701be80da405a302d422cd80c8c850e0291a87410bd42cdc0888045e436421b250d948d7606bb81af00e2406cc037d016a10b4444350c6b0635479ba13b82abc86c84364a1b291aec0d77035e01c480d980dce037d0c8a50ac024fe45670159030f28bb7221922cdc088805a842d1019190a08085611cf0635619f811d00b4604521122a16a14358042e0433010c8165c0b360291a3d790c8c89970328910544c00850003dca8a540f828495050704a08249a90736b5106346176895c4673a10635e11064182b0093f97ae461e60c6a8734073701cf00e7c074103a201d191d1c0e2f21fca115087e2c3d4426890a090c0406040e60155e839b2ff3513bc04a30268903dd8504858681c3045421eaa13442abc86c84364a1b291b2c8d7606bb81af00d7a06fc0382037380df407080369012b912bc9cf002d6281fc092405a845bbb0498174c303a0c6a8738427710f24870a86420aae21b210d948d76035e04120fe44158049fc856302b3039fd5d6443864265014680a3804ce04cf8180c0e74873942d1810010b58863561c6a19440c844387023a0114808ba86c84364a1b291aec0d77035e01b081b6c06f4037e01c5836568dbe037d030dc0c500c4f02d4221b91cee84d405bba2cb8083c4121424a816f086660afe6176812a515bc42ad026e0e76831ab0e1c0c8c8b3602d42f05837d455c838950de6143418d587048b367bef0b56437d21af00d94557a09a40568850531bd156ac282956a872c831aabac809dc058421a0a2378166e044421b3011790d9086ca46bb01af00e240dce037d0148d7f7e16a20a300635422f21b210d9286ca46bb035dc0d7806fc038901b301bcc06fa0473a16a1195e0646420022d5d0b58af160413098010aec8619030c039d916eebbc90a63a12280b92067d4a2b2198417bc953e866c955e431aa1b210d948d76035e01c480df405a3801b061127673c170291a27de198c16a115be2bfa08e8045202d190b8408ba86c84365235d80d780712037d016a13d8e0e774200218d50d9086c94365235d81aee06bc0361036d80de806fc038901c581b7c06e4037d01c20432604d40323216a10ca20b2e2180814158608865605ff01601083c21ba0b588c0e5a0c1b2b831a21400111c2600426610bb42d5c867d433f219840cc606b6034281ae85af2064145ef8b51169c08c1e745b06344839a108414fe066043322b5a40cc206650697035bc689a2aba0b5886354301011750d9086c94365235d81aee06bc036681b681b6c06fc038901c581afe0dbe037201be84326064642d426cad085c0c4f0f63830dc16ee8e77426a016f00b8605c402e290aec1cec888e09bb04d52156814158564073a44cb828382adc84957907043509d68111809928977082b067d467fa1984199c06b61e6121ad05af24d22095284a8428a814580a20429a0316235990cc20ce7214b1044831a226b80c2213e009c50d171e61213890c2204d603162359d0d6886630667033bc0d740d270239232590aa440be5d6496ca0ff887f842b4074582d6218d584b68b6f02dc016e4179e0644032281cb81cbe075c03af01e240f980fb703f801ff10ffc07f843a2a32fc09061067612f83cd9776c07725a18a16040b201c04027701f91176ef57e23f032bf03b9307703f2509150a443bb11dd92120c09043d3f439a039b80e78073e073f01d040e8c8e8e0747838bc7f9ab2bf073fa161813bcff6e834a42202119b088c844c8cbf211e108ed847439fa847439be7b84c2344200210348296135642c84225a11542329fadc227a111908997ae68cbf1ddb01e5482964228844b07765ddb07659c20b2ea8787c15d83c6415683c00f75c3cb416b10b740b767bb10400425181034642a41c020e6b07bc0e6807350737039bc0e78073d039f01d040e84074403a323a381d1e0e2f195f839fd83e441f35efe0100183fe8708435e01b280da217a212bd060960fb235d81b3e06f8191e21bf90d780e2783e907121ee602c5dd4b5077039b413a009e83f1a0e6d05ac431ab076d0c1a060e073301d840f1c07d007df81fd40ffa0fff5b05b077c0b143f3a14ec41dc058b8774822a40fd9f10acafc829607e1072783bfc0f8c075403f303e980eaa078008fc106983b6c1fe81fec0e5703ad03ad81e1c0f0f03e501f640fdc074348fc106983b8428fc2020bf6203892389d1aec06bc03620367c0dfc41b307878fd683a1c32fc1ffc0730075f03afc1e2e078c03e701f741fcc074648fc03b9913bd038a0800858120b0305c98336841003c623c7c1cde8cbf82e7418c07ff81f780e8cbe2148fc040411dcc87124713a16181aec06bc037601bfa019c10010b588cbf20bea2938149e0e4e075381f140fb0418020690fa7a0bf016183b6413d2091d05d81d1e32bf073fa16180e6c84f47b9d05ac431aae754829705360ff28ff6072b81d681e1c0f0f03e501f640fb407ee03a1a47e00ee0c16148082ecd481f83f1a0b0d008e4d1c415c1fad8f4783ccd0559197e415860aa0e7e9eeb9054839c43ffc0fbcf5c20800840d1eeb81e7482963dd71eee0796995f81e01f13c22f90c688a762097a27b813de04f8027c81df40f90413f1eeb8f2685878f51c6bd635ee0862018250c10843958fb817b40bec0428021703cfd5aae08660f51412b477f0f89c7bae1e52824e8e961f138f75c3a649a3a08fc18d50a98064e0beb0474046b3ddb9f4d841cd2afd04110e48072a2082abd9113cc04f01f128c7dc0800c10a470721c210e148d76035e01af80d9a06f403688363e07dc18250c1085ed02fb0219992b4f75c38ecf89c7bae079a03ba83cbc26ae3d7344ef3f1a84ef3f82821ca11f008f2213a486b05ac6076a16e00ff887f843a2a32fc0ad032bf1fe287e482002c85481c4881f075b23afd0e6a8cbf02b40cafc803e1d5615dd03820acc39fe080085ac6068a2938149e07da43ef239f90ad00483065f9034c7fb63e9e0b1405e4753d40c84787a1e311cde85680241832fc657e3f820f014044453b1007c1fde07f943a1af8d480ae40be047fbf2282b0015940fd2c06307bfa13c0815c08ff2050217580bc218751fd526da9084014914a9940ac173a3faa8a24a10800cc086644667a19840cca066806b3035bc0d523fc057fb08be47b725d9580f294494210019810cc486644667a19840cc606650334019b019be0679034201a441a5c0d66066f01a680d6406750341035bc0d522d04203e022bd088688df16328285c2ec89802117c8450445fabd49fd52ad7d0bb206a646a72353d5a9c86610331819940cd80cdf033c81a100d22069a033a81a081ade2d04022d2feedfc5c92f57d362b5f4a2481a991a9ead4e433081994112c0cdf033a9767851f814882020bf824389215940c0a0d7603f4a89101b3e0f7f5ef5092f57d36095e47b72ad7d2892ffee805a8a3f0291040410e248e2746bb01af00d880d9f037601bf880668cbf03a1a3f19159efd6a0ff2874643f2a61e40b143deb69854023601401d19090618797c434025073fa159995fc120c30f2f89e0ff2874347e322b3d9d8cff6c1ffe0ebf03c603e780fbc0fe707fb81d197ada848302680128c7f048560127f215907bf7002e0b50850e20993e351efe0ffe12020871246bb0367c12bca24403e0a94a97d363dea15afa51240f72ad4e448f811315e9cfc247f54aa6415afa17640d4c8d4e46a7ab5390cc206630332819b019be0679034201a440d3406750341035bc7f0e2d0403e0a116967fa07b95fdd8fe2cbb2c32fc7f840735073781cf41cfc074203a203a3c7f9abfcc451f0fe1849fcfe0a776c1ce209a204801fc12158049fc85637f7d3bb649f307fc43fc21d15090605687f050fef56bf050427d53f0915320fea5fd5418d113ee050015e9a98010a64082f02470110d0a8484290baea2f7c0a9c0641455ba195455b4c5b9798c175856be86a646a7ab5390cc2066502248337c0cea2d04022d2d0e01cecbf87073ba89102eca8d9f5fc5a35d80a300500028081ba40de8071615e9a4120082c76a60da286bc06e70285c291cb74845f4279809e00e765ef50e779fbb22f3c0f1407dc07fba1ff41fde87444269032fc7c4e3bb60f353f22428e828fc0a42101043892389d0e288d76035e01af40d880d9f06d701bf80dac3f621fb021f69197e1f7a1ffe8cbf1fed3f59465f83c3c0e86bf5a1ddb07998c1d111387ff01cc41d7e078c07cf03f9c0ff807465eb6a128c10ce0586021ca3f5d0850086602b08f75409623f431f25a1758889c16b1289284200330219890cc88ccf5f4d819840cc60665033401f050cd80cdf033c81a100d220d2e06b301a680d6406750341035bc0d52224455af8887d58a005c502e1025f83d34fc681ffe07de03fe01fe50e8cbd6d42683e219f6f8eed80f300f2703a681c781e6c0795087301e650f3a077603ce016180c543f0417caa5125199e866803548ad7d2d94fbcd2892866043322333d7d3606610332819a0626e8d6606b781aa45af22b5f062f2e4e062fc2c3c3056b5ee037c21be91aec06bc06e30fb89137e313752d92175856beb21f19f38b9ed5cf413d909aa2e644b6504a30268816187d2889e602780fb510fc007bc47b32f7a98ccc2d5d0c68846c1f6021828182c0c17030601d881e3c07f603ff01fe90f84ac901f60a108055c285d65aef2d1a640f32151f5ca1e181fbc87f207f70f8903a14fab91e2c0f1f077ba1de97d361449190d0fabd67faad7e62d8102a7d528e8f43e1a3dd97bd4c5be7d44073503a1a1d141ceebe9b0a24b2379f4e83dfd1edc88671ef507e99f1222c3daf7c1981199e86610334035980d522b5f3bad06355f45a13e813ec077e03e281f340fa412250e7b3e840737839f80e86874507478f730c1641001081a040042d62f9490bac05e11f2c0f9cd121c090f0787a2c3c305686fa435e01b444abcf9c51fdc6b2a7cda8eb643af01d8df12c16b10c6abe391f33a1ff8585e1fe255ac08670c3a86da910cc05ed02190701408f20c0f574101fe80fd287a342b0a54782002207808dc072c472f8399df12cf9310f0c0fde43f903fb857c261fa7c76f92a62d8bcc67c808f0f478b0ab4d1b3e86d146bb01af00e2406fa5f2705ac431aacfdd55ba8bd75ec905ac431aa18340c1c0ff64587b60b9f078ad7c7c523e2f0a248c65c205419810cc886610332835981ade9b9e6434af9b28932f6442783e249d3610c48587860ad08f893161ffc0730039883af81d7e0f1703c601f381f3c07dd07f303f9c1fee07465eb8247e01dcc8b0f7c0906a646a7a1aa50cc2066503340337c0cea0ccf168205125a4dcf7b80fca89de02c30219c1faebdfb1efaa17592d94279809e007b95ef507c183232d7a8389460ad0df48df6435e01af40da20d8e22270a760c840b4a1178c629e0b0c24bd55afa1a991a9e86a94330819940cd00cdf033a8333c2892b42a779c4f3e7722b4a60b5886355ceabdd383ceaeed87ad6f57a13bc3dcd64353dc00737839f80e8cbdc25ee6182b96b9a416837c21be91bec8d76035e01af40df806d1038484311932c1ce1776cf5ba0b4605aa437c21be91bec8d76035e01af40de806fc0368836387b243d9a1ecea11507adabbb604ef01dd80e3a079c03cd01d301e4c077503ca0219c75440f2e43cb216185fde944956d5227a8200210302802f5ce080085ac4527814a00f2abbb603b62114857f410010b58bd1f1ec5a293c0a50047915fd04004206016b110ce2be1021ca3ff80e600ebe078b81f380fba0ff707eba3b992f6a095744af217400bac0b7745e301f950b0c89ea7abc1d9a0b040bb742c30f375eb68f59deaf4eed879bc16090b0cf59d1ffe8e8f465f93579eb0228fc197e0ebf07cf03f9c237a1d1a09dcd39a7728d05a0ec80ee6476f83b580ed80774076b83b9c0ed4074803b881c680e920736438c832fc7a7a8568053b0d5cd0bac3d400c843d469af68d8e936c260ad5fea0aaf037c2e7206fb416052d94120809061cda7a6e0ee643ba01db5197e056670853d2703a323a3c1cfe8cbf02b301640714886fc46bb013b80d9006f802d52954c11ec117630f23d2207ff8cd19147e46f6197e11f619a2811e48a143fbc0ff287fa07fb0395c0e58075a075b03c380f940f9603ec81f680fdc0fde03a1a1dc109023d05451f840410e248d76036401624aae4eedd0ac00acf02b283f190fd288d605db81624790484e8028c828dc09e209e707bfa3db9779e858279db067d43308198079848a56782708be45aba11d008a43cd04839a10840cc0866243322333d0cc206630332819a01acc06b9066f019d41ade06a9044f811a95af23ca6427e816640c223bcb192d06355e5ea19440c843cc54b572d03117bc067d45ef81985e6141e8d2ce685f22d390634435301ad80c82bca816af3cb94330819f42adc52320c6a8660035301ad8795e8c8e032321c491aec06c825c90b57431a219057932bca75e09a2958249c4f3629ca52320c688660433121991199e86610331819940cd00d660346035bc0d52f21a081488be431a219810cc486644667af03d0cc206630332819a0117e0d66066f01a301ade06a9044f819055af205082831128220e73c18428c011d078a804520277010010c6a845d436421b251aec0d77037e01c481bcc0dee0323245a00a060501032681e8d1edc84cc1b45820580b58844602bb214a414bc0b774217021980b9207ac514a83dfd141c0495094104de520e6040a441b054385aba18d10c6a865103210f0512b008d76027701608085c086603d62f0b520e6853d0330219890cc88ccf43308198c0cca066806b301a680d4a0d6f035482cfc5af2064142aea17d80bf015ff42daa30dc183e18b2117c863452b88ce7408d4864142cc8f0880f4685000ad18f6e91be010a417be040a4a72a12580cfa93bc4330817e0c7e455c51b9c86bc0365155c8328975a8340219a00d2815540a870b574330219890cc88ccf43308198c0cca0668033e81a440d540d660346019d41ade06a90809ab5e4141e3bf3452b05a740b6a84a8461f818b1135c138a16ae854349a3951f85aba18d120e68a7f0330219910cc206650335019b00d1406a206b3035bc0854044216bc8ef5c0c82984e42cd0d0dd0c3c05be048b935b8308813f80c5884da44db230fc09c004a526e516e44839a1981455e76020bdc155d0c5910734330219990cc20cce0336019f40d14068902210133009f8048a1963a1361129c8c26098e89a699f4b37f822a013b4775e8480047f8743838c2120c3964c854117cbb8a420302038119e04680717a38dc0e48072603950395d0e5a072e039821cc81ccc04d2065f815a06a6285d61dcaa10887084393e161eee4e6a3e393e77200e4f4c841032853b0161870cc072252af8219871fceb601fde07f803fca1fe81fec075a078703c3c0f940f9603ec81f680fdc0fde03a1ac7d076e68acf02b283f190fd2842274590400431a218d575ee3b3c42110b49d1f8c866043322ecd40cc20665080801a100d1a067506b78cfdd5a082d790819217740df886fd46bb035dc0d8806ce0370810e50850086603d62265c102c0857025001e8d08e808f7023c8404d13fc0a2f4284828380c828f7f464702f7c0c8c945a03140cc187b74ebe81f8cbb3508080cfdd0bac3a9f7659040043892389d1aec06bc036201bb00dfc10322695040059fba40c90bba06fc437ea35d81aee06c4037281c0c1c1c06ce037081c1808728867043301eb1132e256a12b88b410760484d51d83011654abe044907bfa277c102c08570250023dc0a4689ce4e342349842b81e8d6912237c2a750f6e423a0496d202689bf043f8215c687a1e8e14ec0bb702c33aec82c08eb680b100fc65a7882edc7458321a1d7501fa508681eb215dc316c7141099712b5095c4451604595d71ac5b0825c22f95d82153a433ea19840cdc1422445f8c5b0228410880b103f1a0c6abaa142c8816500b2a059603ac01e100f0c07c807d701f600fe207f207f3a1fd81fdc0742465f815a009a4187e437c21be51aec0d77037a01bf01bcc3ab7421101f890b14ea8a161e3aa203f1216b10b0c34f105db8e8b074cc07e843db210d01eaea56a022d2116510fc044902ba22bf90c345a7a2064d34a0800840d7535058575330a8e437721af00df460ae08d8ea5e69e23a66697f268e752906095a1a060882002e96d0874043d074b81d401d4c075903ae81d781d7e876203b181cd5197e056802690d5cd161e3a7e42110e1083aac16b15fea3a6c081901d5574580eae42d0816a90df08df646bb01af40e2437a34384816d80b889a720df886fe46bb01af00df00e275f2734f11a2601165592cb8a04330810680cfa04a9425421459c13ce8e40e680e6e039e01cf80e82074403a281d191d1c0e8f065f8e92508440e7f42b3016286bd6e8ea748485d61d220e90d0accd3260b142eb21cff0b0f1d1ea159849fcba2c1cff35eb1d1d0d83073fc40c9a64ce8a930f2a4f7127f215a008440ffe075f03c5c0f9c07dd07fbba2c824484dd85db816192c4ce771146c051d051f8148420208cbf0389238991c4e8ffe07ff83af81e2e07ce03ee83f981fee07fc06bb035dc0d7806c4036f01bb00de406ce037081b700dfc3a0642c0816280fca842205dbba019d0001f9508440bb702c30962513dc10e5085c138842eb01001117c85ac423a010c810cc047907af210440824052d04cb82a3d0a700b7742500170c0aeab36302be01ee5139c07c1424a8283825042d2712b7810294ad42d040aa9046a82d6218d56f7039401c9e2160473a6860d0307360b9cd781f950fc804d21c64a64203056aff5037c237d910ce0d76035e81ba40de80712038b036380e1204395cdea23ddcdb41001102c082602088462008f80479230d0635459b0168c0c8c84790a0f21958ad44e6b10ff884d26bdf34c942d62175872c084ca028d014700a3c099e0266813480f4c8f5e475f01f380fba0ff71af5860ad5fea06f8437ca1be91aec0d77035e036d80e0a0712038b036f80e2a06ee1cbd8e60d173c0b7742e1814b015cc857c151f05ac429682a3d0a700a6f05bba86c044746cae0c6a8b3603232e5d42bfe8867436105ac461b82e780c500b7743e0a13500b8605c5024a82838136e07b9424502539085c067d4941019840814844c64b3040042d62642071482ff50c15a1be10df48df64433835d80d7806bd038281c480ddc0d8e021ca14b4082239454547ae3550a70057c05bba170c2bac16b10a5a38d84547a170c94a41e241e2e878e1c988eff82d6218d57190b8bc726b0b57431a254f9a1fce4c10ea8875c075f21349c2142c3c721c38cc1c950e32469921f960bac39274c84391b83f083e985a4e866043322333d0cc206650334035981ade06a97213103203ee83f985a4e866043322333d0cc206650334035981ade06a9720507cc03e721f1909a419087149390203f2a3f1c0fcc07e4026907759c34ce33c1ffc0ff703fe0e3a50a34051e026687758252687c1461b860ad0df08d76036681b800de805ac42d18229c2f5e89ce421902e7c25044a4d5af20c37062fa60ad5fea0c1e037c237d910ce0d76035e81c140e240d8e021cae3540800852d02088576831aa2cd80c8c8866047b886c0affc1348321032c5714907fc43f221349962c1349c5d4e2e10bac38c4426938c39c5f83ffc0ff807e542c534c982d6218d57174860d1c2c8fce9ab9acb143f24e0fd09a438b243aa21d700ec2e10a715c8fb707df8e1087d34e2a90c1407fe1c2107e69c478e2940f8c07e107e3b8a09c51b85b8819357383e801fd40ffa040a433021989199e86610331819a01acc067c035482d5d3bac12935c0222e5c126e89975d8338841c452e2210fa007fd710307c607e3b8819c4321f31c214e205179ee10a0fe007f51c2107e19c37a12580834092f1c3bad26408b2b44c1c23213314d3ce1a070e2b4991c21211656898e12a0fc838696839386507e701f906838b499184e0e1983dec1330534ee156161ed80a70a8867d467fa1984199c06b6035a09c71186e38591c2121629af7c16b10c6a860e02c5360b82662a4c8254a12a129ca04cc028a81458613838271c230e1090f8087b843d72df683d2c1ec11e9e87c35bed0f769ab9a40c90b1464221ffc0ebe03e701f741fcc0ff703f2ad2646fd43805420b0c2700f82b8220254a12a129ca04ca0266014581ebc87a65bed01ee568982c96422d21984135e48220cfa8cff43308333819ce06b6033901ad00b1a271c422cab1f4186e044903dca60ad0df086fa46bb01af00d9a06e00377014b4142e0a8f5983214e010cc12826fe80b574205219810cc4af9b0949abc210cc2066302d6819f41acc06b20310a12a10b804f8a16aea55e0254a12a10a2c040a433024cf90cc205c0241137cc1bec011656fca84e12f3b37e044cb81029199e906d5d830b574205219892526866305cbb5e082800277d6a8c2d5d19be8ce651e9895a80cc20668067b81ad80d6a093745cba71c85aba12580932041a184e03d795a9c045943e0a13340b6a86725a26033380f728cff04ef85bc40f4c85005aa30a7602110de85133c04cd026903ff81ffe0ebe078b81f380fba0ff703d323d790b0c0bb712b508df04ade1443620305ac49e716a585abadd11081204840242812180e94077c03c181e200f120f1743c681e38080605b21ab9a17580950867d467fa1a010cc20cce03340335c19ce0d0e068f81ab80d6c0672035a01a505a080586045f218d508b48459443f011246eb6b6aa12b6011380f02846a421803bd910fe0779538e2c89d215690a502800277c186e0c8e02fd0dd780a4686e546bb01c480e2c8dce0a0c0a1604c78eef96bc89c7118be8c37060f0dd1d14be0a6e42b0815190a520b0f17fa860ad0aec86f8459b035d80de810482f5f355f42b08219c3c0c2d5d6bd0b7154292014940ea407c403eb03ed81f7c0fbf020202d7c0b62355c42eb016180a88869143492349d0d2886610331833380cd00ce7067b81ad80cf40672035a01a005a08045a422cac89109642d79138e2317d6e2c04a8425521384132e24de135e247a16ae86345b83a1828182c0c17031e018f40c7c076003ff0d5cd0bac0586640f0b57431a2daf9179e05e802f5031f818fe0eb703fe816b80b600c6f031d0d5cd0bac0aee02c30db596dd436d84a2b8bfed0fd486724667010d019fe14e50f5b069143492349d0cc2066306670198019ce06b10358019c80d6816e016820b1f40c42349b030b062e82a2a1585b604dafc6d808aaf02b08af4d2922342f0259010290cc086644330819940cf2067d06af819d45a08045a5aba024780c2cbf3a10ce1faa287c337e117cb697443b021dc08cc08ce03ae01d840804357342eb0da910b060458466fa33990cc20668035b01ad5b54c15853d5c4294615aad7905330c99062fc2d5d0b0c2e71422c22abc19be8ce65856a19840cd00d1f035b01ad538f42edc117c86345b0b211a408c20464031c031dc0b0c36315b31368a826626788205219810cc486644667a19840cc606650334019a819be0691069701a881acc06a5033a81a580d5235e1054b016806cde852a052b044b514cc40da16ae8544536b029980854103c5b32a16f80c24059a0aad062e462fa2bbd79ac113414ce36414295029586c94364f4330819b019be067d06b30445d08b08a2e028a8110d18be89af09550d37069f81a900ad205a00af305610de58515d206c8691461f019841a6e0d3f2da90b5748ec2481423fe06914693a1984199c0672088ba28b80a2a0c5f4254a12a90b80d14e10ce0f8e42b08a99024eca24f0348a349d0d2886610667019a00d3206a4033901a00167e153a0205214c83ec20b574af1a1575093205ca156284a9845f218d16c0a8b2605938119418ec0586137fa1585272416192d94168c0b5486f846bb01bd008f22bfe0b0c258918b7a5b28c15a1be11bec8d76035e81ba40de806fc038281c240b5885a304538219810ce15a845cf071a0227e2dde20ce8709435e837d8c15c1bf11aec06f830570ffe07ff83af80f9c07dd07f303fddaefc1584a94c19f049bcd6a90b0c0bb71ade212906b0e8661066f819e40d220d2e1321a15846b9e883717feb588845f22d5d081486644667a19940cd00675034b01aa45a080a96022ca11696b128897192f099a86b1c406e6b6c841a041b8b5385aa02fbd63e5040a43302198419be067d02552265c1ebcb58952b60ceac08683f5e6b0285866b4f10cb2add358743308337c0cf2067d069702edc117c8b574254a13300a2a045a5ac4010290cc88665033a81a586b12a56c19d5811a964bc0a9602388237c123c8a5605bf055697952f98888bb1f2833001a985f18321a02052c5b98cd42edc0b0c34f10254219f519fe866106670198019ce0672022ca5105880c11d192f4d5706a628e36038e03a5c1cdc8483169483bfd09dc356642c081619ab14d58d23ee35600ec935611a188764822a01089aaec12a123e4151663eec89e16ae85240292814980e4a075203e201f580e7c8483169483e9909dc0bb71aa58d4c90b0cd5220b023548058b8ed7845f2108810ce054443ea21a450d248d2742b0819840cc60cce067381a641a5e067216820a02808b4846a446f811c4553c4d5876bc22f96a36840502118233c1c5e872d03990120c5a520e4f5a90813b86a4485866a3d13560e3305810277351e98fa8e3e98fb838f90998d04e16ae86345a7f23058182e063c031e818f80ec0076207472120c5a5207e65a82a16045aee04ee1a8382c5c773c11500844c81e69fe84540276810880b0c2d77640f34311dcf34c0039a01cf00e88071802770d3cc0e72b4210240182c858b8736825901331a754b4110cea866503320353c5a4e3218693334db42c0812002822d3964aa67a7269920e7f42c301cd94aa6557267f889764330810a419ce411269aeaeb2073fa1635a6b42c3da6ac1201a64c1200699227b71cff06f8437d237d91aec06bc035e81bf00ddc070964b7182b437c21be91aec06bc037e01bb80a92b2a00a950483683934a21a58a198419be0d66022cad2d50834040a4825af339809a12a50c24051618bf0660067381a980d6c2d791a4da19c119cc86630334019e80d6a271c462fa18497e6419f519fe866106670198019ce0672022d21101a0942d5d145c051516822c93119ce86754330819940cfa0d6606a7812a909528c5e42e0260185aba19f50cfc8cfe467fa19840cc606650667019800d02069503530355c0d6c066d0342834781a5e06b0035d01a381a6c06b402052b5e468b089fe0214828bd68a889161a29816d514ae345c42cc82f7c5a88ad46425ca31580a6c04b0426205cd831a219050c2c06540c5908be42352110c089422ba68a028be16ae8660035325f7831a24c6929d625da17be190616ae8634466fa33990cc20668035301ad80d6a2d790a9f09c7118be8641430e10cc8a63a122809f8067d4a43067e822b33fd869701ab00be02aba0c6a8b56482e85aa8a06013b8a07c14a80a8c869143492349d0cc2066306670198019ce0d2f03390d0490b302a9a0df08df646bb01af40e12cf9e682e8709435e837d8c16417c8a0ccd04430442edc4c3e84cc4e430bb74f6f258a117d08671694811e410cc04325d0508be4245013f0298e93c7433ea19f946f8256f03308198c08d486810342810a4baecb9ec205419f40d0804a644bb224bd6b4c3fbc0ff007f943fd0395c0eb40eb6078701f280fb207ee03a1a23fc11accf9623f004ee0f3306fc038933ad99d801e6523f0077044ef0cec514ec058619de2512508400660433121991199e86610331819940cd0066c066f819e40d0806910697035980d3406b2033a81a081ade06a915af877581efe84f004338b5700fd287a342b0ac6b98fb81e8d10ce07e955d62c5b956beae7416d3a289813fc51d6657e3f1a080084a3040b33a88304ac9243044160c64282f8c482b338f030421c210e1486bc035f01bb81b1e0474199c8ce559c041ad91ade86610332819f40cc80d4f17c6153a82002219c087287e944130cc1d9a24cdb91c1c87084385235d80d7806be037481bd00e0a06ee06c7811d06672337e03b82954c9fdc10010b588867023e010e50fd288260433011e438d0337142e90cc1c29d416010a90058166c30609599e8c7dc0f4684cc19a3a115009da086703f4a11d19afc1379659626fa1f8c8561661305ac431aa219808f8047919ab271a10cac05d16683334d46bb01bd00b00858102c403f19176e042250910400436201bb00872882602a4334483b824fed09d0954e1f8c856102c333098383235dc0dfa0e26215d05ac42e90c7dc666c84e8027684fec3b8411d066080fc64200216b10a980abe0433023dc08f207e9429d215840dd286ea46eb2375d1aec0d77035e81af80d8806de06e381b940de406f60381840b41b6e06fd071301b881b3c043952b202ddd104c041102f88cc150b3833085984a16042bb42edd077490143b8416202a54277c4e744604291c14b4080085ac42a6016200a70329d02a521bb10dda86ee46bb035dc0d7806fc06f3037b80d8c070805bba10e50c1285c602f8810440b3815da0800b2ca596a818250b1a052d09c581529087286ed43772104410ae0d77035e037980e0806fa12b2016a915ee15d608008708438521af00d7c06ee06c7810e5104c058a0a9509df09a9058d02a4a45003774122809f826da0ff09067424181c250d7a0df6547f040042d6218d50bc832a742dc82f5c16dc07f843a2a419d09060e0e43842ab751aec06bc027801b340da218230256a107410cc128a64e40f0f03a1a23fc64fa84f002c4329982d6214e00a5c2dde10ac052d021ca4e1c2a5410010b5888660219014b40a9486ec43772377d1aec06bc035f01b340de80705036301c201b4c04394433818210824047c023c871a0095a858042ea04a2956eaab580c10911546bb01bf022788da6435f0377c0b105116080085ac5933a2438121e0e6f4241812b50da286bc037d2a3f82400c91d92e4c8f0304c2d5d0c6886a6035b016d5183e1906117c887f202f058a305706094a22860883300345c2444102a117c84240212810981c7c87204391238fd09f80a0e5aaf0a2e16822901c62fc16b124a418d60df086fa46fb235d80d7806bd037e01bb80e12060954cf860882d6212b912bcaa4f05c78b77873fabe554b64ab5f4278027980d4c8d4f473ba39d90cc20665066f819d568542d59248016aa1dfe8775552f0eee83ca23e990f4084cc05dba99d837c237d91aec06bd0384aec2990a0ad7d7e7c2d5d175e05da0b6b084f080106a64354ac8310cc20668047f0337c199ebf5a117c8d4f56a721994112e47d25fdeac930317235990d6a866103340198019ce0ce6164b01ee913cc09df03ce25b803e14215c5ade10e609989ede0ff284d20e87062a18b70c7a00ff007f947fb01f681fbc07434269316c98f0a1484197e0fff03ef03f9c0ff8c5b2637684ca08732c6f463a231d318eb83ffc0fbc0fe7639f04d2073f01d081d1ec71e1f3c84d20e7b078c42690e6f98e383afc0e8c899e03d32a91c534e1420620308be426901338133e0735039d21ce54ad42a470a103017838c21348398c18d56334859603c301f601fce8fee032181d0930fc87e858c5a1be51bec8b0f06bb81af41bcc0e1706c701c2408680f5758cd81e614516256a07bf2bfec13be2ffd180707b684f313fa98b9a1f5510ce39fa117c852a176e21660165e2ed643090bced0cc20ce7035b0bcc02354c5cd0fe40fe747f701d0930fc87e8437caaf841aee079846f3010d01eae899712b5045c45ff62ffd02a2211690a52087e0587a69198b80c5b134481d161d1e88670fdb08be57ac0b57845f22d5d0c68b1284299014d0106c0837020c8b5380b6a8a5618992337d0ce48ce651e981984199c0668067381ac40d6c0cff035a8b5e44e388c5f4310a30980b8006540653812a054b6046a446f0c4dc4d1c314318570743989f232fc0e620ebf07cf254182002c4e4626c840e17f7873183a88bfbc7cf49539808495051d7e874d56570eae822ca116111fc2d044673a19840cd82f3b430903098221c2d5d0c68b0d3039883afc0f180f9e03fca1d1961b231000a100c40519ce8675433b233b90cc206650667019a00cf206840348835981a9e0683035c015110a8aa71c56bc829580ac20a9f02a80317d0b6ab09e61c9301620c70b57431a2337d0ce0867246732c2b40cc206630667019a00d0206a6035b019e80d0a0d27035a8b5e44e38854442a2a317d14ac0561054f815400b6a8fd7430e02c3c0b42064142d5218440c922f1a024705d743d3440410e248d760362011d020fc950661a28cbf6161268e1858a1d441f2cafd0586281ec96180a3d3185683ddd09e03c9e13be09e607bba3c9d5ffac2720c68b00e45170b4115ffa0ce7467723c9d0cc206680278035980d700f774a9f309a983e01d0d613208670fd30cdf4339233990cc20cce033401a980d6c0d27035a8b5e40a888c5f462f2295819ec06805f99044c11e984598a098c5e845f22d5d0ac22a6402a2a893c0d2286924693a95300cc2066306670339c0d4c06b60697819c85a08271c4a100116908b29013420d020bc11be0471179f8aae85aba18d160ca304545170b4115ffa0ce7433aa33b90cc20665033401a441acc0d4f035c015114e388c5f452b016d5187ec13616ae8634466fa19c10ce48ce651e9819840cc60cce033401a980d6c067a067f8349c0d6a2d7902a229c7118be8a5617e6016d50c38064143088c11d4a9c08d75f2b074d18082fd08a100116908b2841a02260235c5fa0b00e12a70c0415e383015180e022f916aeaecb02a221a450d248d27434a219840cc60cce03340339c0d2a06b6033d034bc0d680680023522a585af2271c462fa237c08e2055642df2fcc845f22958602686610673811a911bc95060e4689df0e43067d11e6a1330254c1e4913be1e4616ae8634564b2b1f55cf60661067721a441acc066802a2254f80d700a560320a9c710c3816d65a0893585f4d0836041b811650a2a2d04497184a98379237991aec0d77038901be57c9c2d5d0c68afd0460b0305c0c7a0b5e07472b24c5fc885d65a87062e46b32359d0d6886b543308198c199c06680673819e819fe0ce617ea8459888b840a9570a106858fa2f640b7b079c82362f9597e4af9c862fa145825542d5d0c68aef70b6b0b574533811342224ad4e16a8029580a5405b542b4830f821da15ea117c8b57578e0be98222e8cdf4339295a80cc20cce03348335c1a7e0d2702a2229580a5405b542b4812644dfc841c4477843185aba14545a088ce74330819f40d2204a942a2212649c6410290cc0a550525b91d682052bc9d14acbc220800884f5f2306354587934c97580bc385eb885d617c4ab7985aba1760176c16d6117c841605db8ad7d0d4c8d4e46a7ab5395cf606610331819940892044a041b020bc19be069a033a811a95a08045a42380b9c80e80856105878bd8d0df08df646bb01af40df807120384818212890ba0a57c260b216ac85aa459b016742090855d46bb2e70979a222f916aeaf2b42b0854a4449e254c0299064590d228d2743308333819ce06a6035b019c85a08271c422d2508008b2846a420d020bc11be04710d0c229580b6a861c02e518fa866f81a441acc0544462fa20d8145c11665e62bcae0cc8982f4dcf056128f52d790a102317d19cc86680d6b22e40e8105610a948a9ac93b42d5d0814866043312bc210cc2066302d681a440d200a6e0a8905610a94af13837ca35dc0d982ed7459b81408085851320ac21276520aa349d2ed050820b422ec442eb0bb6509462eb35de30b57431a219810cc88ccf4949a19840cca0668033c819f41acc0d6f03548b5e40b6a8c5f430e02e5c0c8284a9425421844b7a4219c5d629a2042d6218d50df086f946bb035dc1b4e06fc0389036bc5d8c85c20607a2ffc0bfc04b103232140c9bfc4f750c2406105dad23c804338738823a254185aba18d15d9605b5429a015110d2292684330818700d6c19060d4cad4e4330820d80d2215120b58aa5116ef2eb3114681bf175a42d5d0cc086644330819940cfa0d6606b7851f40954ad7902daa170062fc1c488efc6888384c2edc39c4a97439cc22f90c688592059302c9c08ca0c7603a0a219c1f9e856115320102916ae853217460893c322ca4e40348a349d1e5e866106670ab580d3206a603390416d0ab48ab6452b020bc0b6a845942e5122182eb02edc56be8f2f46a72ab580cc60608434d017d82ad4168c45188d76037481bd00e0a129138c906a646a7a19840cca0cdf033a8b41163ec1fb82dcead7e5c64b9be13bcadbe1c1cb5e2117cad8d172f0b97d09d02e6444f3095391ede0e9e03902de0845f21d300f34071d16f10791972dae5d82592e2c83c82b59c80e4453055ac086716ae010e50c10ae2c0214010b80bec07a343a701e901c7c07a244ef0161856be85610353235391a9e86a943308198c0cca0668066f81a680cea0ccf16820512456bc84594299011300aba8f3e42ce88084d10416b10c6a8bd7079b21ee113ccab76117cae1c4212010980e3a872d03902279855ba85ed02ec82eb856be9a150353241d025d4b8185bce874c43ad23a7913cc114c0433810e50eac89de02c30ad7d0850056115b7a1a990a80053e0330842801a5cafb216ae863442f4017a40bd40bd602d701e691ede89e608a60219c087287ea44ef016180850042e02b08b7b857a6853e16aa2414855bc14c8156e86994330819e40d082d71097508be56d581e455ba284e804ef81e4956be858603532353d0d5286610332819a019be067506678b4102892045950112d05845f2b5cc13bc05d915afa16180d4c8d4f4354a19840cca0668066f819e40d0806750341035bc199e2dba024705d750852962a0c68863542f682f7c0c128641470721c250ca20d76035e81c481b9e06464280957196b9ada78667a19a00d52ad7e13bc08be42ec82eb856be858603532353d0d52ad4e4330819940cd00684033a81a08199e040a422601128342a254e02352ab75085205ed2ebb08be431a21648164e0fdf03f803cbd0f6a89e6156ea453056be85ed021ca1a990850066106970155914fc1556245018d20bec182216ae863445b3018f16a1cad7d20dc512616ae85bd091d05ac431aa1b111b1e8d76035f2d5f845f210a480bc16b10c6a86c446c7a45541aec06be03c821bf00e24070a24a92add48a604890087284bd2ae309960834a421425cc19e80d0a048e09750a165a8f0d3756a6069c83532353d0cc20665066f819d45a081166203e148e0ac40a96154d0bdf192d0b57431a22d9c0c140c16060b818300c7a063e039903c780fa207e003fb01ff816bc063907ff21fe91d1c8cbf0241813480ad02d2603f321628247c60ae107e102a14ec2d210773a47e0176e1e7208a809de1681a15840fd88bb71657079c9688219d50cca066405db8b24c0f388459427805b643e142edc0f3884f004f301f090f7488be56820116908b2887f044b046a933608be85db81e7159262cdb03dd2279855ba85ed16708b39d19be86704673219840cc606680340819e80d0a06b50247018b5144e114c021ca10a058e8175d1e9d0459567001029089807c25010987f8a24a453008728428163a0b1e47a74b31c597294494330219890cc206630345035985904868c0316a13f00a2204da422a827180f8484f01010982c845f2337d0ce08ce643308198c0cd00ce7068b01ad40c5a8a27026d221fd53841165592c866106b30b2090c5a84b202888145859582bd351db82c3c819c1130222e1420163ea20d8105e041a03e1219d109e00663156b0343c0d3406a5030422cfc0bec055d04c701fb117fe3d7e0cc00ce7163e840a845f211f811fcb21619be8ce64330819a00cc00d17035a810290c5a844c028889c68517011a9480eaaae0cf2068a06b30123455ea18b6117c9420022d221fc2354198158e68661051383599555c23dcbb2419810cc886610332819e40d0806820247175d95ef8b19558c40f2e47978ad7d61f41fb80fd2ab5f589d2b5f16282b1751cac2c430e831dd6137384a4d57fa2c5756250729962181cd41cde073d073f01d081d1e96ca1fcc0fd74eeb09b9c2526abfd12a38b065588a8a56152e05418e64a1239563432fc0ad02c3d43fa81fb53bacb09e0800881715fc0b0bc586e1dd6585308be431a21648164c0b2703c283ebc3eb03f3e0b58863542dc016e40c8806454b652c2443eaa9b9c2526abfd583f26e70949aaff4583c878242172c19891204ff8085c2c1903f425b2845f22d5d4a8e1a1f1607222fc13fc1dc64baea4f890b80123a117c86344221811a908fc08af44770b0090a7805310c27218d8310c2d5d0a82855d452b017282dac18d12a7c06414e64a30989f1413c057e40f7707bf01ef01dee96ca57e08faf3bad1dd642c881e140f9296ca55ac2add4304217b40bec042e055721575165c059d02d4a1be122941bea08522b5f15ea216441cac075903c281f241f5e07ee43faa5b2953808be85aba18d156de2bac42f4817a818fc0c7f072f03fdd0ffa0fef43a221fa90f488cbf02b4013480ac22bbd15bb0a9783cd422f90852040a4330219890cc8866103318199419be069a033a811a908fc04594477011d42ae422f90c68ab9e431e818f81ffc8e8e47a72134855c28bb715352ad690852a9d256f4856002b081ca40fda07e947c703f3c0f44874047eba1348197e2b7915c68add854baa9aa16ae855102a8010290cc08662433224a4d0cc20663033281a441acc06b90348035bc0a88a6ef05cb0a6e95bc2412d5afc412c5662add60946ad7a56e02a6b05aba151954de4e3254ca3f3e117c8b57443b021dc1d6e076003ab211610ac20cdf433921984199c06a606938548921302d5e56b40f4e03d20a9983d142d5d0c68aacf42f4017b417be0bde15922122416ae86345599a305c0c180ffe43fd23a39197e05681570a17580c12aadd4384213c00d7807c2436881029095a86604331212500cc2066306b301a305556851109c52b2d15982a9947c742d5d0814aaf120df056002b081fb40fd28f8f03f403ab81fac0f8e56332a781584215800ac207ed03f4a3e3c0fd00eae07eb01fb01f9e074043c101f541fae8cbf15880ab750bac8b9209e007be420522d5d199e9d80433402eb88b942d5d0c68840a43302333d0cc206680345035980d522aed557a2279855e205b5460b01830555687ba451384d985abaabc00b6a8bae55c90ffe43fd232fd575c3a3854c81d0216aeaae442eb02eb80b6a8ffe42b42add95708a9901f9e732616ae8634460b0305d424c18250e10870a435e01af80da20d8f22271baa1c1d071842b407318200216b1121c090f09592aa70c2c02d5d0c68aac445eb0614409748512097109ff2ebb051618bd0b574205219810cc88ccf4330819940cd0066c066f81a100d540d660341035bc0d52175d45138a0b50a542aab152a816d5175c2a534dcf0b57431a23058182e18b6117c8b57553d2118408c408fe15408aa790b5ca9fe16aeaa9b45af2a7f845f22d5d08148660433121991199e86610331819940cd00cdf06b301ae454fc86b206b781aa408b485d902e0011c425269dd609f109bbc310c2d5d0b5a143e066f819e408b4887f091d2a7647cb83e7c54cc3e3a54a608be4205219910cca0675023a046a85aba10290a8a8b962527143e0d230f2e43a601e680f380561020522d5d199e9529433402eb80bb245ca176e04cc533d05590aa91420423f0112819be84784330867882ec818482e0c3f3d0ac2617e0b4205fc2d4b05ac42e802e98304422f9547c2a4702352508133e42d5d19ce86754330819940cfa066406a7a5f982c51041845f22d5d0c6888bf0214827f811fc0459422d2112410fe047102200a6fd53be867d433f233f90cc2066303328198019ce0681068701a981aae06b6034281a380814a022020b0a1bc0834082f14f4825d9097289160258216d5098405f804c7217240b9a85060284830dc0c828c8e1501a419d0f8087b847072277c1aeca7ae53f807bd47b3a277c53d68d7602d1a28c82c50168c0b5486f8437d237d91aec06bc035e81bf00e2407160d95a1bb80e1210320a228609836681b811b6c2d5d0c688bdf05ef019050b6a8bee02e6a19480ca828be16ae86344254a5ab80834040a4330219890cc8866651be019840cc60665066701a1019bc067c035001a081ade069d0228224dd09600569029a82e5c0972857845ef81678320ca6f00952841a4cf9067d433f233f90cc20663033281a541a3c0d2f069b02a580ac4055545ef022f9085208fe022d211c408800a57154f0b57466fa19c90cc20cce033001a9819fe97e60b14511614ec08be45abaa199155e298144078102010ec08770233023381d6e0760022c2337d0ce48ce64330833380cd006a6067f8349c0d6a04a94b78816d5172e9cd6117c8b575490214900a4a052602da01f100fac0fb607df0101016be05b102a221a450d248d264693a1a510cc206630332833380cd00ce7067b81a041a1c06ae035b019b40d0a0d2f035801a380ce406b40340012a5095494c714a4a259c096809660258215590986294d0235223f9405c18d108fc0a2f4647926b845f2a4f0524e8429025a811a908fc2931022ca17e808ea0896023b2928845f218d117be04b60320aa4c408d488fe022d211000c2c4f8a117c8634423f0142808b28a2f444b011d4194c04c6126f04b942ab22898144e282d422d22b5c62fc22f916aea87d147f21210090c077c03c18100c0b6404aa433ea19f919fe868043308198c199c066806738347c0d0a0672034a0a40008d4a56c0537015150a888a9f02a804b88214827f84b74a26c51f28634432003f7d390c22f90c68a8d744f783e5c08c20464133c0990d51c20544452b014a8153e0550145229ea80cc204a943300339c0d4c040a424c903c946f012a52de2a25a0cfa867e43308198c46e2868505ef105085aba18d14e4285e802d7031bc5192a8960254a19f50cc2066006738a1bc2054a2910cc20660067381029516086704339233990cc60cce033401a140d600cff069381ad4298e054542a2215400a5404b9430b0289c62fc22f92840046a4214827f811fc04b9422ca1a1508340663033f04a983360337c0d08069102a2a15110aa0052a141684b9845f22d5d0c6884f905eb2721845f22d5d0c6885cc041b8412c081485b5481b019810cc4866442f402f580cc2066303328337c0d080690033a829b94ad8046a4214a64485aba18d116ce0c16060b83a3950e8866106b3062e83300102950ce14e5021a0f5f845f220d8106e04a9467fa33380ce41420509910ce19ff0b57431a2a12116cc0b67060b0305c0c7a063e03b001fb10ac208be5425015150d228d27434a21984199c066803300339c0ce406801337840a8235223f822cc14c8292218ba16aea7cc14120a0a50cfa867e467fa1a010cc206630667019a00cc0066d0342819c80d28282a42b0897d90a8c84840243014a8505a096f42a9096e8513013f013fc9cda0f029f7616ae84a94a6385bc4090aa016117c8b574292014940a4c07c403eb01f510a8885610348a1a491a4e866103318333819ce06990697819c85014046a4214823f8154e847108b508be423f0116508ea08ee156d0b57431a29f750ac225fa4de5817a00bd205ea05eb031f818de27e4441b810290cc086644330819940cd80cdf034201a440d44067502a3214a84fce84291335904093ed212e513fc166a0a8a86914330819800d32040a420c0ab787c701fa81f9e987616ae863442e6020dc0814904b0330216d50cc205e802f501fa91a5c05610aab08be45aba203c08100876043b83adc0eac845842b08337d0ce48661066701a9819fe0d270254a5bc40a8a85cc0b6b08be5390a1090084c04680717a100408c004631391210884e609e820a6015160cfc8cff4331833380cda06850339012e5144c04fc4e6d0b5753a709e110d4c8d4e46a7a19840cc6066503360337c0cfa069106b3033780d200d6f0254a531c4e388b9713c2811610886852a02a2259d02a34138422842d5d0b6aa76413bc21a450d288661033401ad80d00271c45cb84a985aba9cd5172e0c3f05cb012a54c180544433ea19f919fe852a03308198c199c066e0336819c808a0044308b10b5746b32359d0d6886b543308198c199c06680337019b419fe0d270673012a5298e049802e6011400a8884584295044385aba43644e5805b54533030f80a888545429502a7c4e6a8d67435a21ad50cc60cce0334019b40d0a0cff0673012e5298e0a260221845a938e231790d6c8cb60330a6fc85ef024582de291d9097106a646a7a19840cca068406b3035bc215689ff05ef84b989ab8719931c099e04e349c0614dc8b96031a248a062f41a991a9e904b4330819940842067d03420357c1acc06820a6385bc4095294e5041b812c00a888545429502a7c0aa004b94513827fcdcd49ba50e8288671f9f044d0533857985aba19f41abe0d660a6385bc4095285b542e602e5c0a88862e4295061692a8242ad17bc09ff060f832d864b49b5d08449b8216ae86344949a481c0c828652030e26218587810014cf426d85318810304cf626824b65227c0e6d26d24c3b0b5742a2247fc14cc8dd24d02867d467fa1984199c06600673819c808148b0f045f22d5d4d1aa5fb0a10011a911bc08fe022ca116908920836043f021fc0a888529052b016d50b92268e0200216b10b4205aa437c21be51bec8df746bb035dc0d7a06be037a01bf00e240de6038481ba04d222694134ea293c0a502bfa4a82840042d6210f80ebc0ebf42baa2ddd0b86477e0f6493fe44ef8f77831aa16500b2c2b9e081810020b42268a0433873684338962c4c180e77473b2229809e204454ac313560e850b574b78812a50b6a84991305840a93130735839ea4d5876b42d5d0d2286944330819a00cc006a60340041cd2fcc12a508340459423f265e82219444845f299750cfa8cff4330833380cc00ce70339010294ad81117447f046a845f22d5d2de204a942daa126414cc0b970a3e810290a8886604332214a8153e0550033081994406e8684033a81a08112e04b00235227f825cc2d5d0844054642a2a295846e28661033e812a50b98083720e1056112fd21088161e040053188103131841034200498b50e8293561dbd262b1288a36b9313098a126ac3b7e26ac0ed64c4b13560e93135603b9011d011ac94ee0b6a861218bf07a352f707398266097e81d5c078203ea81fb40fd00f8f03f4a3f580e808fd7424181348197e25fd451ba2e492f2863485aba1981199e92934330819a00cfa06a90b78812a5172e16d60f46873942b407a682002213d2fac8a24b57496685abc5bc4095290680b6b1457081525ed03d1a1ce50f4485610a948961c26ae3b3a099825d652f1818d14b18a58b04ef81ed1286286364aff056112c4875844a22a5da12ed8963513be1da209e29762278e8bde2ad9258b09ab8f7f92e7896f50faa8e7e42b08758410cc1ea6080085ac4487812200f04856112c48962c3ac20765477ba1de1114c0a160291a13910dca8d760dc125ab12dc01d010e7485613ac325aa12d801fb40fd00f8f03f4a11d011ac95060ac225890eb083b3d26ae1eb210cc969a1d6c8eae52c484d5c3a4c1d0d0e80a589039b2962c1cee8a1604530148d1b9c86bc0365196582b0854a4081494574348a1a510cc20668035301a002de204a9424c85b592c5876983df29578b574510c235415842a522415493b211f81a4e840a4667011280ce4116616ae94c74a18a19f519fe93eb432d01984199c0c26035301ad00b6a861c18bd06754af20339d0cc2067d2a75047e044b8459866fa19c90cc20cce0330033fca9d416b10c6a854c212d05aa489c845c8ab7218d10cfa8cff4330833380d4c06b6035a05aa80c82861e24c104f104f3813d09b4c856c5abc1a982dac13c013cc1ec60c68a5470e85a32d80c90317e16ae863445ef02f7c39fa9ccf24d1253b43fe21d15197e05680269191191daa13a00a3c0a3f028c828dc49ea8560127b893f94a52a415127ca13c04a548568125e8e77925e87c19292093e509e80ee642b40736831a294450ad00ee642788279c0f8287b949d1a41cd08421d80480da18d8196c06110e98813f80b326b7e0c68873642788279c1cee8e7649d1a41cd0cc09d80499f219840c6c0cb60308874c409fc0a56099c9adf927d81d190ac61d020ad005641faf073842b40f3787f3215a03a0c168c117c8634520a09341164c0b2707f3231d80e828fcf42b08939d09e0931a1e5ea4e412028ede8211054a424ec86914693a1a510cc20cce03340335c0d3206ae033901a002a741f63042f82ad90ab8853117ed2434123ba1150490e24ab4278092f1497a074047eba68810df08d76023c81b340de806fc109d0431125a4158525dc92b473bc92d50cc0933e4ec021984183e6b4e43a618d2080086fa46fb21af00d7a06d106c724368200291143e0c3cb91e6e873842b0811e408640866124781e4913be228d02d621b341b6c06e0037481bd00e2407160ed4a269c191c2490461b8273d2f5e85d40941129343ab06344e72877b50d2297984330818d80cc0861e0844241503a0292000f6889df123c07be923c021981eac899711f181e893440901e1bed228b4591244b425189014480c876e4773215840c68862a123081da113be0769523325e610c6c061e24eb1457020526f2c0cc091d03bad04d50d1021be10df48df646bb01af00d7a06e9037a01c480e2c0dc60384813d9114e04320ed4a4a44191c17af461b92758200290ad09e804f0077321cd908f21a20437c21be91bec8d76035e01af40d9a06f4037e01b441b1c213a0862010e5082412b621b224261215090ad09e804f003b721da50ac285e6480a1d9a0946240503b7215850b0c90580e80a41a079721088481c07be44ef81ed1456212d3115f22c884f3013c00f68a3c70f7d0561343f056141dd086703a081d19479484a31202240691e981880089c04594949828b8477a5b8223a0339e0e6c89e7281b05ac421108f541cee89df0279039d9086c073a44cb82c3c0b5486f8437ca1be91bec8d7606bb81af00d7a0da7037e01c481b5e07010384812c423bea3e3039ca4dfc0bcc85ce2d4b08be427e0531d2862867d467f219680a12066103328339c0d1c046a447f0a2f9145810d839d433992ee08668032d018780d6a317a0cf2067d048f04a883a321ce1476e6882117ca2b1031001138289223bb10110116508d48a2e0673a474062f433992ee08668035a90a5837c28cc46fb489e845c8074103a321d01197e05a402b188ea93d3809de0e6d08be42a608db1099410e642670267c0e7487394f4e01cd90844117111be0102929ca867d433f233fd0cc2066306670339c0d0a06720235227f8085208fe022ca1169106c087e02a221515161e0529054f816a912ec86f94244835dc1afe06c10216841585aba1981199e86610334019f40d52147d0b7885b58323217f8d95c2d5d0cc006a6098f040a825009ce91b507a7039b423dc0b58863542a608c69466a0738421108d151aec0d7e036001b940df0070307070148d0b5485a9428081400085a057002b888d250bf805fe03232389d0d7806fe05bba249c20ac16b10c108c0f42e11a88831aa1c480e2c0436039d28a281ceea3394280819190bfc062836570523437421af81bee6882465805234372a373d1aec06bd037e01c480e1248820a0205001190a35d80e060e0e117aa17f80c108c0f42f09a88837e01c48218811df438421af00da25d960c6aa2ee039c28c111aec06fc03890431023be8e0f438421c251aee06bc035e81b900da20dcf06fb025790a46a1370b53063546bf0371c0dca06f807070148d0b5485a9464f814150ae00571117aa17f9178c18d50c8c91ce492e0e278607a12f40978105609460422114681001086c073a5145039dd102c08a7452b2282113da32fc0ad004d209fd8168c10ce076e47e788b441e5ca28c46bb01bf0227886d1435e01be8d104128c084422ca42868285c1eaca28a0f7d22ac1163821987ab41308451407be45878229c0b5486f84219035d914ac102914ce14e548ec219f519fe8a56033083338227086a4035a042942d04198123ac8661065b0184490448a340dd206f4038901c5808f20432043303d590890228a03df28a783c7010e6080084120587876a54326a135028081af01b7e26fa0b5886cd06db01b80134e04e4427322e9c250435d80df068820844156e433ea33fd0cc20cce03300339c0ce45b8209dc09de0873089ed0ad011530433876e84338fd7855781584425c0fe603a3289150cb20521080821c491c4c8e2746bb035dc0d7806c806cf81b380dd406f5037f0893544c0a23e04ef05570773416b1448c0ee6507703cdd443e85a302e28255d427688a7024f046202f5e8c37094983179322c97800d6922460773283b81e6e911c02572168d09dc2c5caae42c3d11e41c491c4e8d76035e0367c0dfc447213bc0b171dcd21a842d1a23782d62170c0b8419420c6aa1a711022143408f4050e050b81f0544460f37507703b9908ba86c84365235d80d780712037d076043234128c443e85e204eb221e8c3a9b99831aa88680c8c8c8e432507124713235d81aee06c806cf81b380dea070d022e83b9939ca220c0c3a9b6a8200216b10b6c05c503148255d2f5e883e0945063550e883b9941dc0f3743150277808f221e046bb035f81b5c0dc7037281be00a4685aa42d42327c0b5884320437884d836a685c202e20105515be04480282a5e110da88d77037501bd423102bfa0c6a86e9037a01c140e2415a850ea030dc0c8c92930647049a0c8b419450a9c861d0c6c84fa27f6845202d6218d508ba86c84364a1b291b2c8d7606bb81af00d7a06fc038281c480e2c0d7f037203738432606d203810148d0c8c8866043781118435c21b00d95a2e780c462f3a0b5885ce0c01213608820957822ea1b29087006bc3f9121a34873283b81dcc84383d3905a310c32323843242193435e01b280da206fe0aae03b9941dc09de079ba44702f5c1f06416a18d608f40a1703e0a27583b0021870773211750d9486bc037d1d818aaa17ac847b885e11aec06c806cf8371c0dca05234aae03b9941dc0f37509b095e886c9eac82d6218d50d9a06f4037e01c140e24071603232194442a60ee650ab83cdd09dc0452043303d79132e1c0a4949a30dc42886cae16ae8530086c842fd24be8a560667a4a4d0cd00c3e22e5155e46cb21af40da484f613bc2148445381f052f30179c4c8b214c83b00904b0a4896aa82d622198428415ff4bd7a1748300430dc0c50129303e0a5e60c8b412b9223804790219021983d5e128a193e04912f6d06354326019340b50852346fba1af8374432fc3f0aa10b4873213480e820b16107701cd9422605a31090a35d907cc18d50df80712108d8191941e25b560b58a1160633a55bc185c2dde0e2286be06cb955c8303042b10df88d76036401be008ba88f60b551fa3100f882640e708b16107701cd9420090ac437e235d8ac0480c441e620f946bb01b800df8071241b706c8037c01c3808bc85a842b90c679078830bc633c1c450d7c0d972abd08be4211013b42a5212764348a1a491a4e869443308198c199c06680673819e81a5e0672034007fc0235422f90b588b77505e01cd9084404ed0a94849d90d2286924693a1a510cc206630667019a019ce067a0697819c80d00046a501107fcd11fc0e77428681165127e06262ebd0635505305b180c8ca0b1470fa1af01b9c06fa0291a327c2d4416b10c6a8c664633a17440c9a0c970291a30391b9e86bd0e130635423d0143808ba864643652365d0d7806be037d01c440b50864c18cf0bc7058b016b10c6aa07743872387d0e208d76035e01af40df80dce037d01c200da4095e4257281fc0b50849205bba2e9809200c0e432716ef82d6218d508fa10484291a3278181c8ba62231063546332319d40be85a5023e881a040788d9f4368a35d80d78104846e701934291c18d50df886fe46bb01af00dca0e270291a1934323416b10c6aa04846bb0367c0dca06f803818383812bca03c42d4217200dfc864c035e0389c0c8c850e032b0148d09201a88181d0635437e01c48407886d1435e01be80b50864c032321438185e59fa0b58895e425722e9c0b902dde0cc486664331833380d40069d2da90635447b011f408ba86c843652365d1aec06bc035f041211b9c07110291a1934633c13a8b6dc1be122401bea0ad013fb0fde02198402e07664ff3213a8fd8422f93fd0869143492349d0d2886610331833380cd00660067381a041a1c06a6033d034bc0ce406800839811a93fe68514050f813b41d9e840a45aba125810bc094f4262a263912be85f8048b05b5845f254e81d9e88fe022ca116910fe0471046f8102908347eaa16ae9fe20b590b5742d621d993f8e1bcb0fea015050a6205b5458b0168c0b78190802d522ddd0df48625035e15a685aba16b114ac05b542e481638321010ac05bba30bc18ce91401c3f06fa0b5508be4348a349d0cc20cce03300339c0ce41449023525b6cfd842f1c22b4111546bb01bf0227886d1436921af00d7a0708038811c083c922c580b460c4e02d5241ecad342d5d095284a842660247914ac0b7e155d08be431a21648164c0b27023101d050ad013fb076f27d610d22869243308198c19ce06990353034bc3eba86c443632363d1aec06bc035f01bf00e240e1f038511c0845f218d13e908592059302c9c08c4074142b40134827f60ede44ef07d610d2286924693a1a510cc206630667019a00cc00ce7034c81a981a5e06720340051243eba91550797a10290a640ab6420c020bc0952851508b304394217010a0156c9040154f19164330219892a5286610331810881a5c069a0797a45300872842e021402ad90a782a9e117c8b574ec1876883cd61ee2039b2687c3c6e10e6039c27c28322c8660433121991199e95294949a19840cc6066503340108019be067903420359819bc0675034101aa408d49dd6047f039dd08a00a170457a21f810fe047102380237c1cec9a18452b016d5091c1cc9430e05d74196c1adf439ca3078123e050004df2148d1b7c8d770dcd08be4348a1a491a4e86610331833380cc00ce7034081a980cf40685033901ad02892046a4f61823f81cee845a450b821fc08e20470046f839d934308a56024705d740e7285000291a1b951b9c8d76035e01bf00da2487e3d8286914693a1984199c06a6035a0168c162e04520cb2a1b210d948d76035e01c481b9c06fa02d427b0c1cee8a170f63a132821c684ce08b8873a831aa752d0a468628282117984b5517aa82d627a5c21cc073842d18114832ca86c846cb235d80d7a06f4037e01b48218804ae44af244610b5885d405d397af8298046ed0c40054542950485021da040a4e5ca20b8196c057a462f215a51acc86611a6f05a3058b8114808ba91390b550400445f22d5d0946126a0205219810cc88ccf4949a19840cca0668061b81a101acc0675034101aa43bac046a473ba285c08a2196543642752d1aec04ce04cf81b340dc006f4039ca273913fc04290baea24580b6a85c90250220f80b465ebe0ad004d20ed1846f43c2c9e370f1d049a83796040a433021989252686610331830dc0cfa0d66034d01a940d641dd605770168c10cc0ecf44cb82d5d0ed28a170453879000b6a8621432d0317d0b80094e424a02c3c139c85aa492586e08298817e00c380541459f810b881f4219829ec3b3e3444363a117c9a1f0211054a424ec869143492349d0d2886610331833380cd0066e0673819e81a5e06720340011a92dc008fe022ca116908a0887f02388237c08340aae4254a12a114ac5bd2117c87664d0f8168c3bda869143492349d0cc2066306670198019ce0681033d01a141a5e06720a24811a92db608fe03c921169142e087f0238811c011be0791455722c3c14ac05aa4247037dd2eba06be03c821ba00a00148e117c9bcb0c8b219810cc486644a94a4a4d0cc2066303328108019be0d2e06b3033780d3406a5033a811a911fc1dd503c925aa8ec0422f916ae89bf0228022bd08e208df0557229580a7805b54217017280c380b3f207d08be45aba18d1322c8660433121991252686610331819940cf20684035c81ac80cea068206b78188508d4864142d6827f808520599065b032592eba8611091d06354323218a0365697af45fb853a82519d9a82770275813bc10e60ec7215a022a6076648a6010e53b228d76037e044f10da286bc037d187f888aa5ed40bc26daa1cee8738439b2114432ca86c846cb235d80d7a06fc0369121f82f6823dcebec2cd82d4418d10cc897a52527040042d6270303abe84ca0871a133809dc1d31039d273a424ea8c370ea0039dd3ac007364cb2a1b211aec06e0037481bd0139c85a30bd7a1750083c14ea2a52702a22e273f616ae86344e9101ce109dc1ce90e98849d5186e1d40073ba752c32ca1d19439b22f7839fa8691433086f2ce6641b210d948d76035e01b081b6c06e0038901c581b9c1d3b0a470634430f04e650c8295e520e70400431aa273909cc89a74280810740c8c9b2b45ff086e85aba18d10bdc0648065b0317d1acc86b44330833380cc006a60693841cc28fc16d639c284b20e780746513ac09de073ba1cd908a265960c689ce90cb281cd93a168648065b0317d0d6894914667014c808400d270a8b0b57431a273f50d2286924693a19840cc60cce035b01ab40d6806414e7885f08e7d214c80840151616ae86344a48810290cc8866506b7873250c8285be27c506c846cb235d80d7a06fc036904310bb3411480e6c88a7073ba5eb90c68863602f7177f839ca2f7c17bc1c454e3fa713039521cc00e4202d5d0c689965039b273250a6404200de6a15150d228661035301ad80b6a861c0c830b57431a210292096179d4332216d50cca061c2f4706c84365235d80d7806fc038404310607418d10a6010d903100150521da052a0205244f9113c059e02bd219050ad28d6f4332869c8301017f417fc04350e420724c1cee933e0205214c82f58073642d182c5c08ba86c846bb01ba40de8070c029d018a4bd7c18d5093804ae46cfa1b451aec06bc06db01b800e240dce0272219190a468501134f1c4d499f010290a640452388d1c78486221bf51aee06c30200220584374100138be8d76036101bd00e0a0479023e021b9083c041d025721b450d7807080e320c0e82d6218d50cac05d10c0305ac4e30018050ba25ebe373618d60b588d9f06e381b941c1c095e42572148d181c8ba602d6218d50924049105bba14150dfa8642214708a71cef04ec04eb027781cec8e774bcb87368bd607368e12870c11aec06fc0862018251c1e87084384a35dc0d7806bd037201b441b9e0df604af2148d0c6a84910df98505837c03838181e86094862217780dfa8d770383018050b4a68820b58847c0e0c843100c128708435e01b4412bc84ae4249012745bbc18d50df886fe46bb01af00dca06f807070389c0a4685a94607a327ca23415a009a4702622e249da37e888660e0207004304c453080e41c290d7c0d8f20391bc1080e216b10d8886c546bb035dc1b4e06fc06d7812c416ee88572b53086637e30c9f02d185a98dd8046f437629bc10df5235d80df061fe0b5886e9037a01bf016ee85bc05aba11e40864047c08c406f2c0b6a85310de706f581d9c876645ef813b893ac2778379a929305ef851240f20879e4a7b0545861b97af8949849a0c7ec1a990d528661033401a44199e040a4935014c831fa1d9a0b58863542e702e78181e8e0e4384a11f01aec06bd038901c581b9e0df60d95a4514291c6440304c11e40864047c0dd481825222a914a0e1106354862217780df886fd46bb035dc1c1c06ea037a81c18181e92910300a1958bd7c185862fc3e781fce07fc03fca2358371e18790c53a1f950b1a642214ec1b570dc1a18a80b589b5346bb01bd00df80b7745cf02e7ccacc16b10c541b5346bb01bd00df80712038b02ddd0b9c0b9e05cf8174036568957436821b451aee06bc0372037380df4052342808140cc1742d5d33e284840d7303ff80e600ebe03e703e780fba0fe607f383fdc0ff807f94d77a2b380ac81b4e1faf1010465f01c491aec05ac46cf81c0012ae85d00bcb05ac4d8b82ddd0b9205ce05cf02e7c0ba0095746cfa1b451aec06bc06db01b800de80712038b037382020086607af265640a469b2b42808140c134e07b943d32139409d8099603e0a2838d94418d50c8c90480cb10b57431a232380a0207b94246016d5267c0d4e46a7a10290cc60665042f012681a1e0d6f30d905ac437e21bf50dfc8dfe46bb035dc0d7806bd06cf81b940df00700036701b840e0c0e2e071381b7412ae901002e80179510cc0600031aa11e4086408f7023e012890a469af003232327c0a0205a844d3818c02734189032c416b131e80b77437e264211aec070002c7016342f2c17780bc81ace0d6926b5830f61886314f0634462fa35991ace8661033181ad80d740c960c831a100d6421584d12c32d89044395c1f8c9ac84433947b82b0015a01cae1ac81f8d0fde42b4190d85aba18d508d8046d023a02358344e0fef03fc01fe80eb407ca03ec81fb8307486fc437ea1bf91bfc8d7606bb81af00d7a06c403640367c1b5c0dc7037281c0c1c1c06ce037081c180daa0e27036e8255d20200494043381fa534dc85ad029886a1410cc043943d6210b811ee05f80291a215c35100c0f4300a19440c8418fa4282a198409aa0679091d063542a6032782fac1810086408f7023c821982f0805234d2b01289134e050547b721399191c04ec061b84a4c24d0040a42a2a10800ee0858908bb1a53430202d5d0c688432047b811e410cc178402512148d0f469a5604d3814151edc84e64647013b009180c3702daa1a9924de353e0c6a85010bcb0646845f22d5d23f00866021ca1dc10f5884280217010c813bc04a2442b826fc0f4689960d19214c8084005454348a349d0cc20cce067381a980ce4101342daa23f814ac045a423890ca85aba52442096040a42daa198114ac05c003308317d0a2261aa0ad00cbf34471a1944338fd68c889a19835e837d8161e16aa0a6010d90be821515187c129328931886218910ca4557214c8c2cc2d5d0b6a848e43532198433cc22f90848042604270395d0e5c0568065f8431110cc114c043381bf11c7e84394394235d811ee047c02b081b940df0052342d4a215c13ee0b2e071f21555132c1850097308be4ce8a1090084c084e072ba1cb80e6090c442f2015a0197e06fc4727a453010ce0d76021ca1ca10dca06f8047b811f00ac2052342d4a215c13ee0b2e071f2155530a012ea0b5898e0453b0653d0ac01979437e21bf91aec06bc06cf836b80dca0700036a8389c12ae9010024a0174027fc062a02f2a15a00aca060407f781fe00ff4075a078701f280fb207ee03f4a11d0331e85310217023dc2f0808660291a1e8d0f5889f704cb017e0333409764342219841aae18fa430e05cd845f210a408d48ce7433a219840cc60691034d01505153c2ade117c8b57447b85e1010cc052343d1a1eb113ee09960cbd025d90852046a4673a19d50cc206650348819901a9e657632c82d5e0b5898380c1d215a01f3c07fc05bba1738173c05d004aba367d0da28d76035e01c480e2c0dce037d04040cabc2c5c22ec1a110d0a86610331819800d4c06920205216d50a640a560a83047d023d17af831aa23dc08f80523432c01919193e0b0f0b5105ac4c9d210a0087286c443632363d1aec06bc035f01bf00e2406d1038081c28202009574315017400bca906716ef191403fc01fe50eb40f0e03ec860e922aa11f8037e21bf910cc0439443381dc11aec06bc03d621fa50dca0e2702b0823dc20200523442b827dc0f46899604bb21a110d0a86610331819800d2414490934840a8c80a1ff1197e10674384a1af41bec61fe1fce9838465f81bf1249661fa0df886fe46bb01af00df00e270808104182d6211b008da18f4310f14490a8b0561029881a640d480d5702aea1735187c2cfe0b58863542e702e780ba0095746cfa1b451aec06bc038901c581b9c06fa0808023dc08f8052342d4a1960a08422f916ae8634431aa61dd30f2187b0c53a1bf10dfc8d76035e01b100dca06f80713810e520200428021704ff830fc1041442b8219811ee047c0c51a148d0b5284f8050f0287c0a200511064f819190b1a0651077f83f1c1f4c07e103f301e8531120976434221a150cc20663035301ad81ace05b54320a307c62fc16b116ee90c405df07e5831aa15300df8904146bb0367c0dca070307070255d11ee047c024a0148d0b5289f7064f817d40b1a07e543d0a1ea9181e899604bb217d8843416b10b920b77437e21bf91aec06bc037c0389c20200b0f2083063542ca016542d4c1ff10bc81f920ad00ace0fcb07f942f20fc68200216b10c6a89560c20a2f5c3096860408aa902b8320a17e44c741a441a5c05414205215510cc485580331819f01a1e0936131d08be431a21648164e0eaf02aaa50f8697422f90c6889ef027c83a7c1e7e84ba4a1f0684834c219a0343434b80d44059a155d07f942a6061140b5886f4037e183486bb01c0c092017d20d905e8230328d76037a01bf00e2410100c1b01fe021881fe60fe410c41fcf05ac4c1182ddd173c0b9f023c811f0bd7c19946b7c609530540b0f02d185aa85a785ebd08f40523459b050585878168c2d4410010b58863542f601ff10ad00c0f438521af81b1e40ae0d8806c806d70371c0dca06f8038003838301887fc43fc232fc0ad0419e08d808d6024885f441fde07f943fd0395c0eb40f0e03e501f640fdc0f6e42f2043111f8c86fd437f237f909d80d77035e01af40dc206d5071381b74202009a7047b810010a4697b5021ca10b808f20866043385e100ac004e403d621fa50a0a8f7f441383238116c077042c305ea5084005320226012682ef6841c498f8cdf858797cf8bbe17b4820025eec082405ac421ca11e411ee047c0433815a0159c05234808232f81c4c85e546bb82e780dd406f52b510635428e811f00b508c9f024805058209040085aba43642376840a452b106f858785808bd4a14c82f389798430f1268831a210292f3a8664430f019941ade1906104e0b1708bd058102c30557877344a4c205415150a829449452b133e8b5b06348228921e820021808218885de037e21bf51aec0d7706cf81b381c5c081602488255d08f80866032c218a0251421bc10cc04b10248097f86670d278bb804cf828925dee0a6044c2117c95290b6d810290a64044c02a2a11650d22847e0330923f831a2337d19cc8661033401a980d6c06b52d5f0cce0ce516db2027049012bd049112bd0500048f8148d1b9c86bc0368895e822489ce84bb212e9132c12c2094616e207bfa14302e240bb70ba7213a013be04f10b5ca10883b842d5d0c6897264211041cd0ee0866043322333d0cc20665033401a441acc0d6f03548190509dc0cb6062fa3078183e061102daa3db90a62088e02a0a11790a5206c94365235dc0d780de606f7037380aec852344731168831a254a42dc8951e0a6a213540d2286924693a19840cc60cce035881ad80cf406b40320a2d5d09dc10d92df90b57431a22edc09dc16f30a9485b912a3c14d4426a81a450d248d27486c819840cc60cce035881ad80cf406b40320a32d818bc8c5f4310a307c172e04a942542133048f410880b121dc2099809160955054c070f2387d1aee06bc038201c200bea303a0d4c96d843308cdf87b72275cb5cc13a4176e5b4e117c84220b6d811a9112c507e11fc04594226040a8a48223f810fe116a0c46319a0ad215ea0c6896ba4210810290cc086644667a19840cca066806b3035bc0d525abe0b5886fc0927816b10df80716085602ddd2b640622022ea23d832c45ae031a455247b7454a429a886914693a1984199c06a6035b01ad02d541906099804aa4254a245898ec2d5d196c0c5e462fa30fc857c16b10a9806f0037881bf0152e0abf429c8b77852b131d8b4705a3410cc07ac44cb81254141c04a9433ea19840d020d0e04af810b8262c1f290ad0050e0b3b816b10df80716082402ddd0b548bf706fb219610d7a0b9e0384860882d621bf00e2c104805bba2fdc0c4419621aec06f802d105aa82b08a6e8afb016180ee084f107bfa215c0b5895fe0b14858f11aec0da706ff859511b5e8d7703628383c08728c0e42b2817d817fc0bf703f4a1eb116ee8997024a816f02c5412a6080085ac42602130509628bfe06072383d0e108d77035e037981c2e06ca026401118124c0414045ba2ddd186c0c4f02baa15f42eac16b10d880dae0707010e509828c0e42b2812240bec0bfe05fb81fa50f588b7744cb816f0095490cb279b05ac4b08a2e7816ee85c502e20170c09828daf436c21b651aee06bc035e81b241bce0def0b0a21110116e857e0aeb054c02ce011182bb410010b58854c046b04da50c0415ff46bb036b80de406f6070b013050b3805c5020a030d8104e15da0e2c554e0df886fe46bb01af01b5c06d5026022198258c188c2bae8d7606d7038380e1c15dd437ea1bf91aee06bc071701b5410ae04c04258a2ff8aa9c35bd0cca19920cc0069903570102917ec05320abb05ac4856030390c628bf706178b7786d381bf01bfe071608560215c2b9886bc036c01c202b6813020b588e1f0318a30bc16ee85c905fb830390cb08e0f42ce816981aee07e946d781584098084b14261010b8099013ab02eaa297ca1ec303917fc12c60b5886c846cba35d80d7c06fc038882ddd0c44319a124c25fe0b008432231106fe070f842b0633456011aec0da7037e01c4827f695810aca255710d948d97435e01af80e1007112afb040042a60114808ba86c94433021bc1aee04b106d7837981bdc0e1704bfa11180828059c0493030d82bb455fc2d641b20aaf417c8239e55e60c6a90ac06332195860742d5d2aa0086603d62265c29ca146d09550d762ae108f70a4706c82ab9062518cd0997024a84a985aba13f00998048a0a63a4f1d2634868042a9019a02ab6069402daa14c4817c111822f430fc2dac114822ec1a990d528661033401a44199e102f4299040a85a70658843f81130457419f50cfc8661033181a980d6c0d562a7314e403b8212042a30856002b282b3c0fd28fc64a8f054a4a9e432d80c22317e10cc07ac4a72840a85aba16b10c68863542f6817c817cc0b774323217240ca205b54320a245c14ac06140b830b5743302333d0cc20668034881aa40a8c8545452b014c42dac19f50d0086610334019800d2853522a2614e946bb01b102038516616ae86344a74a35d80d8804394214040700f4684fc026601228298e867d433f24c690cc20663024b034380d4c06b60342853d512ec8bdf05ef0190517de16d6132e45c60c6894e946bb01b100872842e021404c6912ec898e45ef81424320c1c4827f690100278936184cb91698a62a13f410fe08fe022d2337d0ce0867243308198c199c0660034401a981a2c0cff299f056002b282b3c0fd292761f8d040a45aba52340b6a8917025421361125e269a0998048a09550b574a32050f02920148b4a5f052342dac2d5d0c6889170255212a10a2a05100289024bc0830041a041b8116519be86704338a19c90cc2066303328333819ce0678034401ad819ac0d16069781a8c1a6c0d270809a11e1134c042a026ca18540b7c0b7f030a015100c82859a059f01588557450f86b3422f91a9e94812097147d043307ac8205219910cca0675023a101383308198c0d100d1604d304d88a3aa199408fc47d20a621516132e092e095305610fd3146c4205214c40cc0904e0a8b06a646a7a19840cca0cdf033a811650894404e122e41c216ae840a43302333d0cc20668034881aa49c6c13300914144b4255219f519fe866106670339c0ce4508609f8516228961e8e091425da0ac249aa16ae867d433f219840cc606a606ab016d5184c0a560b83088f11cf04cc024514408210040a831aa4b8817fc191a210416b208fc116a08fc04594225040a8255219f50cc2504a286a40be0cfa8cff4330833380cc00ce7033914228348a19840d3206ae20a30634427e01330091404aa433ea19f90cc20663034401ad81a2c09a60320a184426cc10292026844a023f045982d621821181e865842e10313c5bbc2d5d0c3c09c743162126086641878320c198020544fdc31ac327c323447e027f684f126d3063544f3850040b54859509fda4ff91b9c86bc03650223822f410010df493ef1bed0635427d027d8291c47e08dec10e508008411270d06c84365235d80d780712037d01c2020c016aa0d7806bd03650363883ec4fa431a41688323419f519fe8661066701ad80d680641432d0c5f887a05b58320a1a310cc635ba0c6893d109038317d0cb40641435b235bd0cc20665034f01a70990435992648359e0ac24e8e0b9c2dde16ae86a606ab816d5187e053126b304fc0266012280954867d433f219840cc606810342812c04b7c2d5d0cfa867e43308198c0d4c0d2f02daa29585574133009140bdf025523259227a19fa0b5885d009430b57452b029dc0b6a8d4e433181a681abc414627328cb603088317d1acc86b44330833380cc00d2724ed0b57431a249d50c3c0c3f0320a1ad91ade8661033281a441a9e0546452b05b5836321af00ddc052d0a95107a0d8d040042d624ded104c057542e30170c304c16b10be4060942e2897e8200230d89aac4dc8081484210299012a50838931f0cfb0b5743302333d0cc20668033e81aa4129c89170b6b136143fe21fe120ce8709423e01af41bec41aa26bc07f949ab874689aa23fd926ae3a3e136c8a270c5904980b9b10141a9f0b17023c92cf8413057589a681d0d08a40b1702d1816a925cc1bea08f24c520b54904d16ad04394413054a8308862c831a23098122e05c14255217b80a2c0641430f062c85aba333d25268668061f917285aba18d10d2206aa0935015050814853103322333d252686650334018781ade06a90320a16d50c22064a048b85c183308198c1a6e0d3e02b5056c83308669829a05b585aba24bc093041c20cfa867e43308198c0d02068520d908be45aba4b550b0212d007f781fe81cae075a078701f280fb207ee03cca3dfd1edc92de462b82edc0bb40baf02daa1a991a9c8d4f423a019840cc60665034501a841a1e06750341011a909fa0aee0587210b810cc044103d6226d9132e049505071278835e01b28088c22de23e619f60b5886084304a17f4856c10b810cc0446045ba1b290d7806c603840495821cc4b4525a03c3a184e052a246d12ce458b811f092542d5d0c688fef03fd0395c0eb407ca03ec81fb80f328f7f47b724a810bb40baf02daa1a991a9c8d4f43308198c0cca06840687819d40d040d6f023a0404d09fa042e0433821980fd287ac44cb81254141c04c544c72257d0bf2048a02148190517be25da251c11f607e32496d1aec06fc0223014b4116e907246cb21af46ef414e05bbc1981242449ca0b589188091b853a82170219c10cc07e943d621584132e04950507045c424d4040a4330219890cc886610331819940cfa0d0f034102539098a848a12bf126a081512680935010290c6886604332219840cca0d6606b79261832d06418210814c82a2c18d10d228d274330833380d6c06b40320a196862f415840a6010730a8b06bc0dfd06c40707010e5085c086602140215c8f8418210c128be602f90191917ee2dde17dc16d60d020d0e218d0d760df1040042d521be91bec86bc035e81b281b1c08b742088439859b10488673846a837d237d90d7806bd0377036382108152a0ba41822117c920f0917048bc08d48876021e056d82cc1227834f234f90cc20663035b0359c904c19688a1c309c088215ba0a4686e548a50dce824d09c785170c5e886211df8862111c822281244116c86c846cb235d80d7a06fc0369043104af4198123ac8661065b0359862f4339d19dc86610334035980d70120721570d6618bf0cb603080c5f86b321ad10cc20cce03300349c8fcc19f50d0086610334019800d2811d8081504f422cb0b171e1d0b1702c60fc6833a846a83308ce78340219a034a41e8d0f588f7f427e0133009140a0e024a825390cfa867e43308198c1a1c068504c72414c4bb416b10c6a86094304217f00bfc42ba238219fa08420a670a8906604332219840cca0d6606b790ab83308d6682e48b7782d6218d5218806094304217f016ee85f105c78191912bc871246bb0d9f833186858856018252182182211ac0452237305610298054188db845483fcc46d5197e4536080087f808a801b341b6c06e0037481bd00df807120808046950d8c86bc03650111845b4100108728867023e010c811ee086602088209808240857045b21b250d948d77035e036f80dc80de606f701c101b9c07080291a45a02302903202c4846190b588b9f0a7505ac42c022e7816ee85c30aed05ac431aa15300c128608464f019190bea850545fb819580b8c04dd42500273826a41aa42dac1a450d2886610334019800d00040a421081258254c18d50a980c9f0b39115303fc01fe522aa0439423c8456d1aec06fc086210fc887f840083892389d1aec06bc08a311158362245108a6411e421e68d76229f0d7621e50712080802c5c8a141b110d8c8d76035e01bf00da244f20dfc4312193e16a620d64042196c190608ba86ca435e10c582e10c0f844f10fe833186ba8862012b92054257a21421bea16ae89de0226843b9187c05b546a7241e435442778084010d90a8b0b57433121999199e86630667019a00d40069d0354815a40b6a8c3e0af10d76035e01bf00da205ac425722579127c049216ef04200226845983620367c205c257a16ae90d902a2210800814866043322333d0cc206650334035981ade06a9216905ac44ab01740082a85c416ef06c821df09d6031010ee8200210e508220412045b225791b2c86bd0da505ee192d0400436201b2008728411116d0af645aba1a8121c2866302ec82eb81a9c16d621c684d002690f3783a32134439c434fd0d4086610331835981adc10ab465b0c5e85aba18d10d228d274330833380d4c06b6035a042ad18dc42ce0c5c8cce0d690c260b6b06610cfb0aae42a0a34bd0cc61a4a12be13160df441060b5885de02f08b7782d62425031ac2d5d176e04ee02a0a1a451a4e8661066701a980d6c06b40855a32d818bc8c5f461f0307c2dac19190be22dde211016b216ae8634485281905182c0c170c5d065a030e8c5e86bb81c18300c1af036542d5d0d32869a43308198c0d220d4e02a0a2eb80bb216d6192e05c60beb108e05bba174417ee0632464b864682d6218d50b8c05f103192195832342efc0bb82dde131c904f0d0904394413040082a521525171c05d216ef0856087304394208845e835e06fa835e06ee8331833380d40069d02b48579833086848210840a881902c7c2a5410290b6a8ccf433406a98258096e86bb0712858f05aa84cb04c6824c840a82d6218d517ae05ec181f08be43e703f9823542d590c1286084327032b832341a450d248661033181a641a5e055a4553217d8822c198c34d42fd82aec24584b7c198468741984348c1688166c191a0d52840a43340ccf831aa1c480b4a191a0bda303e117c873c03a0846a823e05aa852b014c481e415750a9a157a117c8b57481b011a91fbe07f40b6b0b5747cb83e7c2dac16842d5416b10bc005dd16ef05610a87102b0801040043620104821cc10010b5886fc02090124808728b7746c7a2e980d7c070a0c110dcf435e8363810ae10e6117c87ce03ee83f980814846a43322199433ac22f90f9407ee08d50635480381fe00ff28ff607cb03f78196e065d0c8d0635432e01978197e0fff07cf03f9c0ff8191a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14012 18107 == neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 48 ||| pos 56 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 48 ||| pos 56 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14012 18107 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 8] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩, ⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [16, 32] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩, ⟨(m.upC 12 0 [8, 28] (by decide)), ⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [4, 44] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩, ⟨(m.upC 12 1 [4, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [17, 23, 3] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.upC 25 0 [24, 17, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [30, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 49, 1] (by decide)), ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 50, 2] (by decide)), ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 53] (by decide)), ⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [40, 34, 58] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 62] (by decide)), ⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [50, 52] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [51, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 40] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 26] (by decide)), ⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [59, 50, 26] (by decide)), ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩, ⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩, ⟨(m.upC 60 0 [62, 52] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 0 [60, 53, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 4 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩, ⟨(m.bitC 10 0 0 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩, ⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 17 0 0 (by decide))⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 21 0 4 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 3 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 1 (by decide)), (m.bitC 31 0 0 (by decide))⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 4 (by decide)), (m.bitC 38 0 0 (by decide))⟩, ⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 43 0 0 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 46 0 0 (by decide)), (m.bitC 46 0 1 (by decide))⟩, ⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩, ⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 54 0 1 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩, ⟨(m.bitC 58 0 1 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.conC 6 (by decide)), (m.conC 7 (by decide))⟩⟩⟩, ⟨⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 1 1 0 (by decide)), (m.bitC 1 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩, ⟨(m.bitC 11 1 2 (by decide)), ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 11 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 1 (by decide)), (m.bitC 20 1 2 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 2 (by decide)), (m.bitC 21 1 3 (by decide))⟩, ⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 25 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩, ⟨(m.bitC 26 1 3 (by decide)), ⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 1 1 (by decide)), (m.bitC 31 1 0 (by decide))⟩, ⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 4 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 3 (by decide)), (m.bitC 34 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩, ⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 35 1 3 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 41 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩, ⟨(m.bitC 51 1 3 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), (m.bitC 61 1 1 (by decide))⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩, ⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 1 25 0 (by decide))⟩, ⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 1 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩, ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩, ⟨(m.pairC 11 0 28 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩, ⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩, ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩, ⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩, ⟨(m.pairC 22 0 52 1 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩, ⟨(m.pairC 25 0 44 1 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 52 1 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩, ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩, ⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩, ⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 48 ||| pos 56 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b8 : f 8 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b48 : f 48 = false) (b56 : f 56 = false) (b60 : f 60 = true) (b66 : f 66 = true) (b68 : f 68 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 16, 65, 77, 96, 112, 121, 133, 136, 143, 155, 159, 193, 213, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| pos 48 ||| pos 56 ||| neg 60 ||| neg 66 ||| pos 68 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 16 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 96 ||| 2 ^ 112 ||| 2 ^ 121 ||| 2 ^ 133 ||| 2 ^ 136 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 159 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have hb3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb112 : (2 ^ 112 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb133 : (2 ^ 133 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb159 : (2 ^ 159 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have hb215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      simp only [Nat.testBit_or, hb3, hb4, hb16, hb65, hb77, hb96, hb112, hb121, hb133, hb136, hb143, hb155, hb159, hb193, hb213, hb215, Bool.false_or]
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : assign p 56 = false := by
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : assign p 68 = false := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : assign p 106 = true := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b2 b8 b32 b38 b48 b56 b60 b66 b68 b71 b77 b79 b96 b106 b107
