import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (leaf 2348900355))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))))) (.fork (.fork (.fork (.fork (leaf 9060786307) (leaf 13087367299)) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 79790579942186610048679940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113810124955783)))))) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 1187857) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782145159)))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (.fork (leaf 119307280507029) (leaf 88520954912905)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (leaf 154))) (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595979) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 126945623585576177102004386)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127548389367904913555996806) (leaf 127550160291368085293949090))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 128104447402149) (.fork (leaf 128104984289445) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (.fork (leaf 1400875) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))) (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64324987412501) (leaf 64325524299813)) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (.fork (leaf 34638307680279) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (leaf 1531963))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107132035271)) (.fork (leaf 128107132035269) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59929625469003) (.fork (leaf 59929625468997) (leaf 59929625468941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 1744981) (leaf 64327672045589))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 119311441666201) (.fork (leaf 119311307448473) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))) (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332555800609) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 128108608430249) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)) (.fork (leaf 147498100659037338361987240) (.fork (leaf 147498100659037338227769512) (leaf 1941613)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590573) (leaf 148707174052606756505026764)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913457) (leaf 62129722695729))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213249465437307715638)) (.fork (leaf 140204310323415) (leaf 135805189939383))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 66528440393833)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523833459) (leaf 8523833435)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (leaf 8255135803))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980598971) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 1252872095844639916863203786938)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (leaf 4260105))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4342025) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (leaf 4210975))) (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (leaf 4243773))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (leaf 4260167))) (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4211039))) (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211055) (leaf 4260207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4211071)) (.fork (leaf 4260223) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271)))) (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4456839)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (leaf 4489631))) (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4571561) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (leaf 4407727))) (.fork (.fork (leaf 4456879) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4407755))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911))))) (.fork (.fork (.fork (leaf 4506063) (leaf 4538831)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (leaf 4588009))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4440565)))))) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4424193) (leaf 4489729)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 745483)) (.fork (leaf 1794059) (leaf 1138779))) (.fork (.fork (leaf 1794187) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 942099) (leaf 1990675))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 10201292824))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 10201489432)) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 745507))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 11275034664)) (.fork (leaf 14698217512) (leaf 11275231272))) (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080537652) (leaf 16308928564))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8b0bb58232c19d6081b1f8c829144133235116d44fc6614f22b19071085be42e623010958cc200c5b523a690722820e46c320c5f0f7c8290c2d721f1f07328b86617c60dc49b0cc200410060a650f92822942e620c930f90837143e3e16b9065c8290c19be0df91254820fa6fd3080104018ebc44e521f1f07328b2a45b520e450fc28328c14f23a6905218390c187a3369056d85b6c1d160d8b04cd820ec197608cb067587f6c2f2622c90ffe82c9415f2083f046a83acc1846091299b4c7ff47f520a830ff58af441d160c5f041d832ec15f21793041f8308c11aa0eb29d34c30041d520817050b8245c12f61f7b0b7d8381c160e0e87057d8aaa27f531ffd072182a0c57a20c5f057c820fc106608d505ca4b6a618020ea9046382b1c2d8e097b0fbd833ec1cf60c8706838221c555309410454832a41b8238489654c20e469530be31054492a616aa0d949c54c231c148928a9873d8c2a612f608c69054c37143f262f298fb58362c18752729860087ff4100608c514f08a1247c923bc9055c85ae41972094105218337c1cf617c304bd82c1c19520c09061e85b545ec20beb0bf583a2c1b160adb061d82aec150637c98fc98250c13653bc984008200c1c8a1f85053c8328c14860e43061e8dd2415b616db07458362c133608cb06758206c719222c9862f8f3263e4a17310650824841cd938c99e8482be41152083f0bc4823546bc137498ffe82a0c57a20c5f1e848b5242f1208a896a4c2be4107e08d51af08b22462931feb10a4c3a2c19753e49860083aa4102e0a17048b825ec3ef616fb070382c1c1d0e0afb1a704e1262e1220e09424c224c14ca0a0d062f8f0241c8a1f850f7c82be4107e3d090454832a42f120c091af087fac10360e8b06c5836ac17d60cbb0b6d8c22412f61f1704718b2263ffa0e430541830f410660eb29844c300410060e7b040b8250414860d4106448390c3e7227609e84c300410060b070b8387c1c12f60b7b0fbd839ec190e081706fd8341c12820a430f618ef8278130c010ffe8200c157216b9065c8250419be0e7b057d825ec2df60b07048b832a414860c090be18bd8417d617eb07458362c15b60abb061e826cc4de308d305414ebc61d520803071088d4468e22c7105328399418be1f1f0b7c82ac43f0a0a450bb885ae43fa21fc51d38825ec160e08a906a4837a4150e0e8705bd87dec124e0a170bd2899c62e460a429d38c3aa4190e0e271138c37a415ea0da49638c3ac460e13471868387dec3e0e28718464822a260e308030bb882d446ba232310fc282914107209c314d887c7c138a1f6b06c5830ec728129b1840087f1419720cdf1e98820ec18760e8b06c582a2c2fd60bdb0fc083734616209e304698330a61631ffd040182a0c76a217c306048290c19523331840b825ec160d3d318ffe8200c3f26179304f18204c150617c305098290c18be0c170bd282dec124d3231860087ff410060a790fd085be417f208a9062f82c1c12f6081705218390c77a30a8315e8c284c67a317930452820ec5ba30e8b04754d74610020adb0b6d8376c1d160d8b062582fac107608cb06758212c3f0217311ca087c7c51a20a790b7c8e04251a308010fc2832e419be3b510ba0830f466213b518b6a8bd8256a30eb1042e833c246a308c71f208b54612f60c869aa8c300410060a6507328317c3e3e29e112288250415f616fb048b89c441c8a0a450b5c87be414852451875485be415620a450bb889c443fa20817050b825ec3ef60b0707438f64611522d9186a4837a26b230bd10f8f8e6461cca394094c8c21746181319186008381c1a0e298104bd87dec1cf608170f8382b1c4e2208a90654829143f821fa104a04c246128609929048c231c3f093f1184bd8205c4e21371185fc8290a4e2308030fb185d8c14853311840082b6c1bb60e8b06258266c1096096d1888c37343f0121118ffe82a0c18460eb3045985b5415a52a118ffe82ec418be09e3050982a0a6823083b0bc9490461c860a829c08c7c9418bd28118b7c8291260230c5f053287c927fc3097b073d4bf863ffa17a3063182a0a77c30ea905e8828842ee2170904d8837a26bc30a79057c83654107d29e1860083aa4118e0ac70b63825ec3ef60cfb073d8321c1a0e08871f208d38611520ca904a085c2417a220e186f485e642ee12f61841c832e44ec30e15066f4ed8615520db3045e832f41bf93d618454832a42e9225618444837a272c308010ffe82a441d22388104b28b48475421f8105458262c1716084b07458362c2f160c4b06d5821ac1336083b074d85cac1bb633211b9082e7416c617930fc98c68418060d430f968c50263431ffd05418388c150a0e85066a822e275430801054883a4471022d210fc082a2c17160e8b0bc5820ec2e56332105b18e5026e430aa906d9831cc14e60d689990c2aa415fe1ebf06b44b48610021ffd06a682d34117e0a7f1a008c5041d16099a9b10c300450420ca90f838221c3ef60cfb06838319c15e217c10b764a08618020dc104108ff0615e222c10b764df061d520af10678820c419620de891e0c30046d8208a90f838221c3ef60cfb06838319c19e217a105764db0618020da104308ab0619e20aed1160c341c79831f7b04334b30618020e070583833c41b4208a89860c39ec2ef6097b0fbd8381c160e0e8715a0c22a419520ea90578833c41a32179906f44e5061b3a0be30fc94c506173a0b6305364f90618020ea9056385b1c3ef60cfb06838221c11520ca906d0835242ee20d1906f44c1063f0a0887067d85b1a5f030c01073d8371c1c4e09410ba285fe415620da496c0c25041bd2177b1cc0c7dec1d0d298184018381c1a0e097b0fbd8205c158e0e450fc28328c3ec60a429e40c30041d520a51072885dc2710308010554837bc2fde0c1f0fc0835a417163b018bc585caa56030803054a87c542d860de5052187c9c19f60e169480c200c1cf608fb057d825ec19f616fb045387c9c122e0de5052185b0c11293401840082aa415160d2b0fc0825fc1ad1) (ReplayFast.packedGroup 6 0x81706338250414860e2d042e85bb2531b08a9065485e24751a308d06ca8b2d4107d3a8d860083aa42eaa0cd5041f8337c1692248d8f84832245b01288d96a8837a2611b08010ffe87fac10360c1b07458362c2f16086b0b6d8332c15d61f25045285cc412420a1307428f8361cc60a829706c30041d520a7913fa8a3d43eca0ae5048285d1c3e8e097b05bd82c1c1af60a8704548b1d4195137f58544825024feb0c01040187e8418c208a905838221c12f60cfb0ba38205c18ce0a43147a831943eca0ae50702837bc71ea0ba30f6187db413aa099d1c3a4e3d610ba0aec947acb0d41bde096504ea8358c5ae937758754822a419520b490b84837a246eb0941042e8d8825aeb37350f6788ad41c0e0d0704bd87dec1cf60c870f8382cf418020ea90454832a43f422c7584a085c2448eb174906f44e1d610021ffd040183884180a17f905218317c1c862bd1054182b6c1bb60e8b0625821ac109629b587428c4d4190921b585ca8c5241d652eb58ffe82f8c728220a9041d838e4473122b5842e8f252796b0e8b041d4b2d619920b3d0454492d6426a1f1e9c5ac317418620af0985ac284c18be3f35842e82ec419e137358400839641a1a091b058d83a2c2f160a8b053583a14726b17610f7087e02626b1f410fc0484d617c631391ca04b8d6199208a89b1ac2dec1bf5263584018224c14860ce3111ac205c12f61f16961ac300410063965176a82e141946271114c08205c122e097b0b7d82bec4d2a0a6507328317c3e3e16f904a082f442ee209b107528dfe25dab356514aa89d542daa0cdf1a6a83914444a0dd50f674d35661aa09b904bd8381c632930d58401839ec102e2b55052189d561bf208d5041f4ad5618020db904dc8250419be09f905aa820fa72ab0e8b05ad4a55618023de5041c8a4543d9e231506ce8ea541c8631950f7c82fe418be383905e0825041cf6177b04bd87dec160e0e8719ca87c7c1bc620a899cac3aa419721fd1066f837a457320bdd14cac5d241151319584018290c122e16fb057d89a5610ba26e49d4acd25456a23cd91a5487c7a792b26e50b9e8c302692b08010ffe85f0c3df20df905418317c107e16db06c58232c19d6081b1ad248c562e7a31909e8ac26e43d723515852182fe41281391586698b662522b1ffd072c838f41a1a091b068d82c6c1d160d8b0bc5823ac15b61f6b0b5d826cc1d663be50541897641846083f045282be418bd3be58ffe8ae6412863da5066f4f7961c8a0d9d111287b3c1cb234e506868278c7dcb171b0fc987e2c1c7526e58600833c415e20ba104a08f39617a239390f8f4d3963ffa0e59071e8343412360b1b0b8d83a2c2f161f8b056d85aec1c762365854183acc184617929ab2c30047cca0ea89cb2c30041d520ba315d28f99614ca0e65062f87c7c2df21ef91e6c8a6041c8a08c70663825ec16f60e7b06438209c12820bd10bb8826c41d4a2dd895d2c829418be0c6314d24f6961b8a0cb90f8f4d6963e4a0d950f9085cc2534b3c25074585dac5fc216db06c58232c19d6081b0f92824c410ba0cf107038a60412f60839040b8d862414b0af90b7c820fc6a4a1ecf072c87d54664b0d0d048d8f4961d160adb17f04d49618c608d517f0897642db60e8b06c585dac11960ceb040d82cf45631322586e8837a2444b0b3d104c4f0963ffa08eb056d82a0c3f86082304524c0963ffa1ebf05ce894e43d9e0e59051e88a145a8a0c5f136287e8c14c60a83056d85b6c638b0e8b06c582d6c12b636c585be82ff24d8b2ac506ea83432558b08010ffe8246c1636171b074585e2c3f160a8b056d8366c1c7617930fc98284c15060d4304b688d163ec209e10fc04b5166f0a096314a2837545ef129458f8f8f91459521f849f22c231c12f60dc7071385d1417620da50bd2823d41026083f0bc987d54508b0e3b1822c34343f16171a9fc2c37a413623a709bc2c200414f20af9041f87d541a1a091b058d83a2c2f160a8b0ff5828ac1b360d95042487e0413c20a290f608258c12d922858401829941cca0a0d062f87c7c12c62f79053c85be43df20af91e6c820fc63f20d4105e88a1641c0e09070683825ec16f61f7b040b837ec104e0ac70521839141c860ac30f6183494144217b506048976419be0e8b06d582fac3e720e149bfcc3aa4100608c70fe383914144a08250561821d414860de914fcce604142d31f9860087ff410060941057d85bec122e0a430721897641d160b5b065d82ff41d660833187cc2df415063e3904ad4bde650f22d790fc285ae4197223b91ddc896e419bd2d79860083aa4118e0ac704bd87dec1cf617fb06438389c1a0e0941055885dc419e220590fe8837a4123a16c905304a1e615720bd10fc282b1c3ef60d07142c49ee613120a209ddcc20e419722b99066f48ee610060a43132c8a2e26b73097b0703496e610021ffd0be182a0c15b60ddb07458312c10560beb04cd8212c76a209090fc087d841cda0ea106144a2e61d52080305218f364182e0a17055882dec3ef61771049383a1c3fa21fc51138494e61a7a21989c9cc2d4442b23590989ccbca41789213986c587daa7c730d8b0b6d4b8e63ffa2bd105418200415b616db07458362c133608cb06758f32270731771049887c9411d60ceb07458362c107616db0bc98a8443f2523d9861387dec17f52dd986f4821d4104925d98ffe87fac15b60b9510ecc20cc15053ed985f582d6c1a760cbb070a85ff4136617bd05694f36618020803055c85ae471b30941146cc290c61b30afb0b7d8245a7eb30c01075487e14118e0ac704bd87dec1cf617fb06438389c1a0e385904a082ac454b12159861d82f8c1b161f6b05e2499661c0e097b040b4a9662ee20cf1102c87f441bd20d49048e8298270b30bd1142cc2ec42ee13059843a8349240b30ea90bb8821943fa20af506f44ee661a0e0af095ccc5b5411a62d9891ccc2a0c7b330e8b056d4b66613663599848a8966615760d8b0bf54a66615160e8b0525486663ffa37e905d187e8c14c60a83056d85b6c1d16)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0717d18d50c3ef60bf9119e4b98e10060c8707438da8c12f61f7b04638285c1c8a0a450b5c8dc4270c70c3113014a18e190e36a31031c25ec2df238a897d1c200c1c0e0d0704bd87dec102e0ac71ad18290a5b472bed05fe4d68e2d720e4492d1c30cc196539a387458bbf25347170705bd85e1a43470e130bba832925d470c5d05784da8e18020c870743825ec3ef608c70bbd8a40a59470c59052c8396468020e8b05258266c3fc20c6c9791c36cc6e47083b1391c3a2c6df93b2393ce82ff256470c0b05fe4cc8e13c638c29191c36cc14ca090d05fe8302c7247091304b987f6c42470d8b05dd4f88e3dca0e149711c20ec1c760e8b0fc5834ac11b6279d0bfe4f08e70460bfd0bfe821f4778538238ffe82d6c11b60e8b0fc582b6c1c763ec305414ef0e15521ffd06d98b6f41d16083b1f6182a0c3db629c38bc585cac2f763abc9f61c298c13c609929b61c21f45b7926c3875482ecc1762085d057882634104a0ab50fa24930e17620d5e9c61c298c3f2528c3848689e74468617929fa1c3a2c10552f438554836cc126a0b350b9a8e5945da923439e5a834aa7a87395505fe4b50e3fa20de89aa1c30041c0e0d0704bd87dec1cf60ac714814b90e10063cd9052183914615208169921c3004118e0cc70563825ec16f61f7b073d8209c1a0e094105e882ae47c05278386d9835ac11d60dbb06a2825cc1c2608a49ac1c37f47d060b5b14c1c7bb41d16179a90c1c25f41d393e838ffe82d6c2eb60e8b06c582b6c14b60a8304f18387259070e45052287be479b1388386008231c158e097b0fbd839ec190e0d071a814ec0e1af616dd05bd8379a46070991073f4f40e1c0e1fc71f014d40e1282395d05e885dc25207225d04a04c40e12820db905214f80e1a4a098d0bb84d80e13220b8e9301ce5742ee13a038bb2823941a3d320384c882a442f9d3c03851a85f542d9d34038554836cc10fa3fbc9401c7ff4150616db05998362c14f6090a93fec7fd413ea1f9495fec3894161a1fa491fec20041ae2091905e485d04142139fd85b087e0253fb0acb07384c7f6155217fd040c828a25dfb0db31b7ec36ec12e526fd843c8309275fb08930bd387c5c797922fd94be835c279fb247504544b3f6105a16ec9a7ec30041d5217a70633825ec19f60e7b06438221c7b2209409dbec2a2c1716084b074585e2c1896083b0bdd8376c4339297d8490839c262fb08010545836ec3f02219d04908cef274fb0c67153ec33ec110d327d96de82ff244fb17a71e3ecff8412812c7d85ad8236c1d161f8b056d836ec1c762cbc9fdec35a412e608ab0625821ea777b393504004aef61c26097299dec39c412760c4b04e54b6f615520db30695836ec757929bd84008358415c21f809f5ecb64412812ebd84008338412c21f809d5ecb7741ad12abd86ac85d641bd122bd850583432797b0ce30b764b2f65fc2219c9a5ec302c12e524bd8464826b43db928bd85bd85c1a617b0eb3105ec5fcc12e53f3d841382dec198d373d85ad83a2c15b6261d1a1e4ccf62f160a2a919ec2b1c14893d3d91e0885725a7b0b5b046d83a2c3f160adb06dd838ec43393e3d861482a6417f9363d860083914148a1eb9191ec27e41281223d8600822441a2209409a1ec7ff43eb608db0bc587e2c14d60e3b0742826143f26179307118cf7616860a8291eec20f43f7a17fc96eec35f412e535dd84e58cb724bbb0801055482b6c3db60ddb074585e2c18960acb0b958212c65bb097106b885d4411a2321c9a6ec20043ffa0a8b056d836ec433a0a3b0bc5829ac130a0e85051c838e43f021f7905414b5761282355d875889576155a0c9c9caec3aa416b21f5906f448576180230c11b10825026cbb0c0106e087f0454bb092507468289244bb0ab907224f1763f26179306f1891763ffa0db305098384c40bb0a831fcec25cc3db6379d8bc585eea4f3b0aa9062c829641ad1339d869585cac11560e8b0bc58312c10761edb043d886763ffa0db30fc985e4c1bc63a9d85418304c12e5329d86cc82df2453b0a3b0bc5829aa593b0e8b043582612493b3f4d05414e27613423140944ec7ff41236171b1e8e83a2c3f160e39056d838ec15060a130bc94f47612360b1b074585e2c15b60a6b130e83212423b241d051d4f8761a1a0d8b068d4d8767b32091a930ec7ff410c63e0c950ec362c14b5321d86b4834c43f013c1d9caa82b6a583b1f5b0759890762f1616ba9c0ec2c641ab9281d85f18e50415a20c3b17f6c84e42f8937ed8516828824fdb0e3b0fc58236a57db16bb19f6c5e2c3eb523ed864282c8413092ded843a838926bdb0ae50722497b615520db3049a834d4166a1735065b85adc161e1f0f04d782ebc117e0cbf0bdf87efc3f522e0d121682e8c7a5a0def04b28ceb413aa3b6d86008200c7ada226d04544f5b6180217891536832a415120941171a820fc4cda0c5f0fb28a6424cdb0e7918468365254db0c010401889b6160e170704bd82dec1cf6081706fd8250414863ce504e187b0c14420c01073d8dfd2675b0e2104ea83ac44d5a1f65062f886b4155a32ac98d6c2a2c3f0121ad8bc487d24107e0e791fe649ab6695a0d6d04648cab611520a610583825ec2ff534ad86008200c59820cf104bd8341c102e1f7b052187c1c10ce1ec30454821843ed93d2d860083aa415ca319113888205c142e3a6904bd87dec10820b0707438d54411520eb106a485dc4505a0de89216c80b46399382d86bc8af42505b0b510fe8892d2405b3dcd14384ff3610020d950ff58206c1d160d8b04358262c53693dcd8583825ec2ff60eb10464826b414c131cd86008dd34532223749766c2004699a0d9512ec83a2c1496086b074283484102134cd840087ff42ef20b79054187e047e9b0ddb17a6c312c1095374d863287d9419ca0ae5062f87c7c1bde204d06bc8b9341cc63c250f8283a2c2ed62e189726c36745d69364d840087ff43f020a8b042583a2c18960a4b04358376c10220a83071c82612409b0c0104018a634160e088704bd833ec1cf6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6b074587e2c1b761ebb171d825ca71771ffd071185c946e760985109d821aa6e771ffd06d982d0c6a760c530529884ec19760cb29a9dc7ff440ba0db29c9dc5e2c3db5293b86148a6cc17f9213b874585f6c12252e3b86298294c1965263b8ffe8e0ec15061f791bed488ee10020aa90f78827c42f9208f69c1dc7ff43e860cb2981dc22a46eea1f4904a04bf6e1d220d8e9bedc200415521f8106b4824e43f7a0ad306594b76e10020aa90ffe836cc4cb60d3516ad89d6c10760a3b1bb583a2c2f160903054587cec14d616bb04c283a1416721f430fc082de44b46080b065949d6e1b66179305058ba2c40563b611db14b56e10021ffd06d983534169a097f1ed585e4c14163b6310154996e10021ffd06d988aac3f66087318cd8e50417c6083b061d828ec1c760e8b06c585e2c3f160a5b053585c6c130a0d0d056c85b1469ba0d4d0ba682872633708010ffe8cc6c129a0d4d05a682edc157e0d7f064f8f6ac1b66179306058b6ac1552172b058d87d6c1a1a0dfd0b5a82ef410fa37ea998dc2aa43ffa0db31cb58ddac2f260c0b15f58261410d60a6b074585e2c1a560adb058d87d6c15060d0d06fe85f5c1b5e1faf04b7834bc2d6a0e1905de8dfae1ad20899046c8c82a57d70801055487ff415b2373d0541837f415b616db0f6d8376c10fa0e8b06c585e2c1896086b050d8246c1356172b042583a141a1a0d691ae987e0411420aa105cc4ddae10021ffd041d828ec1d16178b056d829ac15060ad904c24e5ae15521ffd04f187e4c10760c3b051d838ec1d160d8b0bc587e2c2f360e1b052d829ac2e361eed04c28343411860d39050e8306417693bab86a387f1c10f20d2491d5c392417313dab851d8b6ae2f160d9b1d95496ae3ffa0db3056d836ec12e62653145982c6c1686178b05358261265570e8b06dd48aae10021ffd06d98ccac62560d4d05a6822fc12fe097306dd83a2c13363b2b98a08acae1d220a7e9995c20043ffa0db3056c826bc1cde392b84c289c8c10d5312b8ffe836cc6e7a3b61111582a0c13c61f9314598dc8a44570db3056d87b6c1d16178b048d85eec4ca609729015c7f6c18d60c3b1a454df2e10020aa90659832ec157616bb0f5d83a2c1b16178b0fc582a2c1a56179b0bed8296c16360a3b07358dc843dda179304c283a141226172504bc834343f020e19060c827041839374b840082f2c2fd6288a95a5c25d42f29334b860083aa4195208a90544822242e9208c916c04c52e18020ea9040b8285c122e097b0fbd85bec160e0e87057d832a411521749046489e2c1bd1304b86a487ec43f313f8b873c82e525f170c01124683aa24f17170904a04ee2e1a5631c505954ce2e1552270b148587b2c7e160d0c92c5cb74410d5398b84bc87e0253170d9904898343412f239729745c2d6c3eb608db074585e2c3f1617db0535838ec69170e850bc985c941225288b848a834542d820d089f85c7e2c1b3208db06fe49c2e10020aa916e9825c413320d3106fe87e0416b6390b874582a2a52170aa90b8d87c6c3f160c4b0f658336c12e22a0b84cc837f264170e11060083aa42e220941073d85dec12f61f7b05c383a1c1bd20889117949fce11c23f929df9c99cc12d92bf387458cfce1cb60b7c91f9c362c12b60b7c96f9c20043e821f3892f9c24541a2a16c10f9c4c7ce1d520ca9058385c1c12f60b7b064385e1c1bd222f38fe887c6279e70c6b05358362c2f160e1b058d8c74a61e70801074287d0419092f73861a832cc2fbe0cbb0b5d83a2c2f160d2b058d8dc84136a0d0c9cb9cd74c3f01297391a28c7f262e70e3d16d182aca7ce7099b05ad821b44ce717ed0bfe4e9ce15421f809539c7e6464e716c904a0489ce14c209409e39c29242f292c7391f68200268e70b950b9f491ce1d160d2a9c39cfecc127209850ba0838527f6708010fc08bb3416f20d3906424aece139a0a8299d9c25ec526523b38464825027b6735630ffe4b6ce2e220e1104a0496ce105217fd14d9ccfb4145531b38f888244412813eb38504838525d671fcd040e4dace3eaa0801055487ff42db209d904d7839bc1ad209750fc48365251672653130e8fb9241670c01040185d941c8a0a450f7c85be462053333851682502466709750fc485e525a670b7b067d83a9c3e4e21329499c2c9c154e213384f2831527c670c01064882c4412812633860082c1c110e349304bd833ec185a0e7b0b638319c19da0e4504d6836e412812fd3873d85dec4fa7097b0fbd82c1c1d0e2cb51ee9caaf41d512dd38fa8835c26ba70a39049c82ed273a70b7b05434a74e1b2a090e98e9c2ed41a1921d3846c8c0927da73653070e4bb4e413236d394088b20a4da70a3506b185fba55a71ed7051a820da45a72e631fa9822242eb20ca904438d24c19f616b91e294fd4e1d523d5306f4823242df209ad0bd88356465593d5387548b98c59060de90b63835642e92271290a9ca2f4194d3e53847b836441bed3653950e830ea4ca70aa906d9824d41a6a0d0c9129c379419293c538b638391258a7176515894d14e74d227109229c23e41b293853840082614190a0b211fc9c37843f012f93860083aa417e217f10f94833da67270c0107548200c3e9a08cd0bdb8263c2d7e0e7f0bbf833b41c7a17a7063382f3c12f60cfb046c8321c110e3d609a49c200c160e088704bd833ec102e16c7052187be414892713867d8221c11512b13857c8291266270ea9040b8305c142e097b05bd87dec1c0e0a4707438c38c1bd216c90fcc4984e7dc608029d09c222c19e52a13860083aa41cf60c8704a0837a417a20989041288f6414412013860083aa4100608c70663825ec16f60e7b06438205c1bf6094106f48290c17a20e2d13dc4878e13220a6e9f71c231c3d8e097b0b7d8205c14ce0a430616833b279c70e451f9e8209269c70d0717d187dec3df2233c9871ce5743fa217709fb1c22641bd12f638bfd829826ec70b7b052387e6276c7212304b94ad8e12f609e699b1c200c14862e4310318205a6ac70a630fd182a0a72c7) (ReplayFast.packedGroup 6 0x9409d17c3aa4190e0c470fcc837a2785f0ea9064382a9c1bd20cf504aa4a0be57e6083a9817ce1dc12e5202f84638331c12f60b7b05938329c1bca248e99e7c28241c120ad29ee7c7bb418392dcf8f9c85c526b9f179317678e73e10fa0dfc94e7c38f45fc23bb690e7c3864457a2efc9767c36cc18160b7c9367c200418520a290f908e4da459f360706d94f33e619e0c29199e85b2a499f0e911c67cc80c3e9d28cf8bf1837ca619f179d04b84833e1a560b2b07458362c15960b5b041d8256c12e20d7105fe85ff43fda307705c94a53e4a6e0bfc98a7cf6cc15b616db0f6d8bfdc1d160d8b0bc58372c1056099b05ad83a6c2e5617bb0bfe8963c10fa08010554835a415320c290fe482b5416120a010f6087cb418d9258f8554836cc47ba3abc98c7c2a443d9d218f84b1831ba7d1f097f057f8ed84783a3db29d47c21f42ff92a8f861782a441c3d228f854887b5a791f0e2f054882d3a691f31b306004923e2f6a0cb9044a4a23e185231fd054c835a27e1f09651f5b4bc3e1d660c2904dd8312c12552b0f96d983002661f08ad057648c3e18020ea9052882544186e1737071b82394197217b51e714b83e11520ca90ba4823245f152a0f860083aa411520ca9064487c247d79240f990183a44103d280f86d985fcc3e620b9511d54bfde15b61edb074585e2c16b6172b1d9148fde10021ffd056c87b645c3125f785448222469f929f7840082aa43ffa0d8105c087bc413e20a8304148fd0c15b522f785838221c12f60cfb073d85b1c6c7928f7870985dd4121520f79cb18e2d27eef0e070683825ec3ef60e7b040b82b1c4165237798bb8f5de10760e3b171183a2c3f16087d109b4c5de1b661f930bc98278c6dae0c1304b9836ec2f760e8b0bc5834ec19761edb10884e1de47e60bba943bc34f42f9d30778554836cc1816099905be4dede12da0d430fc94eede3ffa2bb79cbd83a2c10760cbb0fc985e4c13660eb304a18308c6dad21b78511839b27d6f373d05fe8e5ec42f60e8b1efd8c4aa656f0db306dd89e0c2eea09729a5bc32e43e2924b78745834ac1ad128b78ffe836cc79ae1f930bc98278c3fda0d71190382b2a666f0aa9066889c2c1ad12d3784558c7f41ad1253784cc825c2726f0cc10fc04a4de1b6634bd05fe484de11b6327c9f1bc7bb4724d2e37840082aa44bba203710ce836ec2f76087b074585e2c18960acb05c5822ac65b92037840082aa41076093b07458312c15160d2b1aee48f5e2dc239fc9eebc7ff41b661f930bc98cc8c6dae0c130511825cc65563e729b6bc7ff41b660a831a9d82b6c18163d429e6bc20041552083b049d83a2c18960a8b06958272c418d2f5790a987c526eaf0c0b06fe49d5e155a0eb115604ad5e1802080306ec82f642fb209f705d7821bc1ade0d83046c8d15c16c6261d053787b6c2e7a178b17a385cac4f392c5784f18ea7268af0d3d075482ecc57ce0a6f06728825c3f2617931de38cc8c3dc60813122e87f443e5e2e1705d885e9416e23a7104938349c12f60b7b0b7d87f1c150e0967072b8339c184a0de904f682a7418ea08fd06794825e10021ffd041d828ec1d16178b054582b6c14d60d9b1bbd83a145ff60a830fbc82c8c3f020dcd18a04b85e1d521f930bc98cc8c3dc60813122e87cbc176217a51d388249c12f60b7b058387f1c150e0c2506f482a3453292be78fd68ff1c16a20801055487ff419ca0e91042e87f447b4e25670fc9820ec18760a3b07458362c2f160a8b0695835ac11d6179b056d8296c14d60d450f76828741c3a087d06b48fc9c150608c30be68d59e58e61f8092b3c7ff413c63ea706dd82eec2f761fbb07458362c2f161f8b04358226c18b6083b067587b6c16d6085b0bc982a0c1a8a1eed07118304c7e4e30f31a0187f3418393da7875487f1c104e097b05bd8321c120e388690d3cfb4c3f253ea786d982ecc3dc60c2504b982a3418ea0bf306798295c1aae097b0b7d8381c160e0d8715a04fc9e1d52089906f48321c12f60e070678824c417621f2f050982dd419493927855487ff41b66302704f182a0c12e60c130bc9830ec1b160a5b060e821f476f60d690fba8a09e2fa6090a9813c7e4c6ca60a1c9fe3c224c19ca0e91042e8f11a778f0ea905d987e4c2f261ee304f18204c48ba2a5d0f9787f1c144e0b6504bd833ec190e0e27052b8211c174a0b0d057a85bd41bd20cf30444829f43e3120c786b88c21c12e12f47844982e8c16c60e6304318987414de0adb0f6d83a2c2f16091b062d85cac3f3608d9067283a4410ba1eed1b4385b347f0e3c4785788241c16f6082706cb8209454ba0c750ff14fe1e15520ea905a887f44143a0c1d0f71821f46a760d69044c87dd41bd20d0d064385ad412f61fc706124da1e1d5216ed1fe085e9c10ce1fd104bd87dec190e0d071c43c37a4510f0db106784c21e5ba60cd1190e4fc1e15b60e8b05654dc1e10ea0889063e87c62560f25990b8a4cc1e580e23078fbe837a27a0f0803044987db42dda08a30b618338a620f0bb3052b87d5c74252e0796a88f74a6c0f0e0b147d4981e115a1f9d0fb64a81e1c460a829903c3a2c15b60dbb1d4e4b01e18020ea9073d8321c188e09411825837a27ff7174914464bfee10760a3b074585e2c15160a6b06cd8dbea7bf71ffd0435820ec4bf70e85071185e4a53f71ffd13ce8a30c1a560e23143d4dbee70a60e85040087ff4167208c31c4e87e0259f70a1718a587dec1d0e3dd2947dcca74155130fb84b6839b4134209c10fc04ddee4fe6080093bdc36ec76f70aa906d9825cc5b7a0c0b070583864508a17929cbdc2ff442f62efc98bdc270412d9217b86d98302c3fe61793108e83aca74f717110bb84a9ee10060bb304a982d4c2eb92c7b99a58d1ee74fa1f6c923dc5c4470b1387b8fad85ff250f70e8b043583a1240f708ad0fb64feee1d160a8b14de4deee12f61fc693ddc5d1c1c4e0d0504324ceee3ffa0b4304c2896ac6b770e8b0435496ee10021ffd06d98baec15b2176f1c954baee3ffa0db31c5d83a1410d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdfd04be822b410ba73a0a0b0c2ef472820b9f043a8c7ca9cc30aa921d0826a4d4c248a1061787b54be016a6185548275419665f01065d85aec185e0e8b0bc582a2c3fd61f5b051d8ddec17fa17930f7f825f415320813046c8ad2c115a085d0b9f87f54596a0b070443825ec19f60e670bb38319ce7431f1d0fb6820b413d943a184ea97682fb430be93c005768615520cb3065d85aec1d16178b069587d6c751e0d68b4d0c200415520cbb055d85aec3d760e8b06c585e2c3f160a8b0bed8386c16361f5b051d839ac17fa179304c28a62c1d0942a185358366cb943098507429328661f60800ba50c2aa4197616bb074585e2c1a56532106b45228611660cbb074582a2c6ef60b3d0f7f57c8654fa2cb4b790c200414560a6b0514830a4130a0e850b608e9cad6430aa9041582d6c7c795321855482c6c3eb60a3b0bfe85e4c3f260e1912dd83432ca430a713910514861c7a0cb30617832ec2d761fd5074585e2c2e7e1feb0bed828ec2f26462104ba8fe2c1225462197b9839d412255a218443833ec18ce261eb910c2fa46b7d5221871e830bac4430e1f3540830bc146a2a8f226082f74ff8250211ee983a1c3ef60a171388830f43dfd5021861e87bfc8043314b13885ff06ed821fdd19a58c52c160e088704bd833ec1cf616c705728300415520e450522820e414f253410bef85b5419660cbb055d83a2c1b161feb05e585fac122a0b1504fa87fa41a120b9506a08c8f42e7d76c184268f74c190e0e871731825ec3ef60b9f046385dec142e0e450522820e4a68217df0f5a85b546b320cb2a260d09048282734104268f74c190e0e871731825ec3ef60b9f046385dec142e0e450522820e4a68217df0f5a85b545b317341a1a0822caa6830c011e8a8200a86830cbb0b5d87aec1d16178b0fc582a6c3eb60a3b05cd85ff43f267581057293604e4816141842e8f4f2828308d9045985aec3d76178b0fc587d6c14760b9b0bfe87e4c15ca40413920c7bfc10ba0b3d1e9e50906bf0208d9045985aec3d76178b0fc587d6c14760b9b0bfe87e4c80821eff138882cf4629540418bf6825b2ff030b210fc057e0611660cbb0b5d87aec1d16178b0fc582a6c3eb60a3b05cd85ff43f26758126c087bfc4e220b3d167d536062fda086cbac0c2004ab0317210f965960618020ea9138885cf4102e0a17048b825ec3ef616fb058383a1c15f63dd306f4822a419520d491bfa5ea0660760c00ad40c8f5c10016a8186ea93804be01728186b889b3c619d628185549920417fa293b046d832643f161ecb18675920615520a9904cc8f33ab1031f2d07365a2061d160d8b05ad820ec12b628ff05fe5fc06468a0800af80c200415520e3d06598c5cc197616bb04dd83a2c2f160c4b0545834ac1ad608eb0bed82c6c1476092b1b9085e4c3f260d99054c8266412260d0d0614820a42e821f81059087c94158a0d44a700c2aa413520be905389e004147a620104d95a80610020c2904b683a84622162018400832ec2d7609bb074585e2c18960a8b0fad824ac52e578018ffe836cc6b7e0ba311ff8314c14a617b3071e83754697e09b293ffc317461fd3bff857a87bd43e260e9c91ffc36cc10fa0e3d06ea85ff45c460b5b0fad85e4c1d16178b06dd85aec61793aff8bf983aca55ff086b053583a2c2f160e5b0fad828ec1bfa28ff976785e4a61ff0c010572826444e220817050b8245c12f61f7b0b7d8381c1d0e0afb1cae82bc46f82227e98bfc20b440f5217f94c18869a7cff0c01067282bc419e20bd1153fc32c41281327f992f83aa244ff17d104a04f1fe587e0ea8963fc20043ffa0ad904ec8340411020e2f041a822bc141209b5070a85fac1b160e4b061585d6c7bdd35bf8ffe836cc48be1f551c5f8314c14a617b31e5f4dafe180208031af682914657f16b9055c8d452797f0e3d05598d2fe62e62bf3065d4e2fe417e2f3f049e831ba417f2fdf189f8bcfe1b660e3d199f8ecfe16b6229f13914ccfe1c7a219f1d374f4fe18020ea9042e8987c56be36de949fc5f4464e5313f875485f5c3dee0daf04b7831bc1c5e09910572821744c3e2c3f8bd38219c12f61f7b06438341c1bd2395d14434bf7e10021ffd0b828bb7c15b216d91cef87d6c2f160a6b12efc358c190939df95b7838f41ac6217b05fe4fb7e3eca1f12976fc38f4763d36df8bd38219c12f61f7b06438311c1cce17670683837a472ba1f7d06d88227419e21f7104f687c342fa22a7295afc3aa41cf60d7b0bbd825ec16f61f7b0bd387d9c1d0e0d670bb6837a4105a1f7d06d8827b41139325f864385d9c1bd20db10fbe8227248bf0db3198f85ecc40bd305f8fe58252240bf08010ffe838f41baa219f056c85b641a02088118cf8358c190a217b05358cfb417f9319f96f78ea3a433f0aa906d988a7c17fa17fd1ddb8382c1c323324914fc36cc16b61f5b046d83a2c2f161f8b056d85aec1c762fe1075985fcc2f253b1f86b189cbc7e1d331f8ffe836cc6dde17051c0f8314c14a60e3d06ea82acc2d762e1f8bc5821f470f5261f842e8cc3a743f0c5d167e4a87e2f4e0a6704bd85bec1cf608170f638d6ba703f0db3071e837544ede08010680822045bde2efd07458292c10563def86088c7f25bdf0b5b0fad83a2c2f1617cb04a5828ac12920c1106144dbbe10021ffd1137837541c7a376f056c85b641c5e24ef86b18321410d60a6b074585e2c3eb6397a9bb7c36cc4edf3a6f1db7c9c8c16b52b6f840087ff474de0ad90b6c838bc1c7a0dd506b18e5ec6b760c849f37c362c12b628fa9b37c3a2c4cdf0e5b17674e9be1b660dd51fce8a73a44df1ffd06d98220c18a60a53070f838f41baa0ab3065d85aec13760e8b0bc58312c15161f5b04958eef463f935af86008200c15ca35ed18d7c29141bf209f918814babe1b7617bb074585e2c17d609eb1f1148abe1b66097306dd85eec1d16178b041d87b6c4c3a3dfb0fc98ceec6a75272f9dde82a2c1316084b07458362c18960b5b041d8256c1bb6261d1ae7484be18020b8504fc82a541712) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4b054587b2c1c760cdb2d4087e4c2ffa1fed06b859326147a17e1056a8994c12360b1b0b8d83a2c2f161f8b0545828ac3d967280a7a4de4243d9e0e591cae83674de1208c7066382b1c12f60b7b0fbd839ec188e0e27059382a9c102e0a5706fd8209c194e0d1706cb8341c1b4e4c89053283994141a0c5f0f8f823d415f220f7071e9b6242f6a0cb907269a124e493080305d98224c14866b8906008200c17a21fd139c482504785e0ab1055188162d0930c01075482ecc185a09d305e182a542de60b8906c4833cc12820de9058582ac415921f98b5c4c34942de61fe2b9c4c30041d520bd10fe88250415920de8b6c4c2004180209e514998215417a617892f4483acc197609bb07458312c1516092b354457a2610020c0117f082b6c1bb60e8b0625820ac10966a898614820a4181217410fc08388412820ab905e88dfb299130e3d3a44de2241baa2fe11b0e8994af1131ffd06ea8994c69ca0b1b0b8d85e2c3f1616bb071d8df22de130e45162982914d5e20839062f829e413f20df9066f8299479b20ad5132987c7c12360d1b07458362cc7e21f6b06f183712f2133dd306ce9782414ca0e65062f87c7c58a60b3d14f057826b4120e7b04bd8231c148a6af1066f9082490115a09a5049a826be4216c6a504c29146c7a0cdf2ef89082612b26808be04c300410060c870743825ec3ef608c70bbd8285c635e0e44b404c29e45e8548098401977c41cf60afb04bd85bec118e091716298291418be0a7906fc8290c1c8663f107458246c2daa2652b1f8c7ff415b63c251de8577c63ffa16d513298246c1a36171b07458362c3f160adb0bf5838ec5fc21793059e9ea04110e0cfb0b638391458a60839062f82454142626f0b578c200c1c8a0a451b1e826e41bf228d8be78dfc04b50221d30f67533c63ffa176504728317c3e3e0a1306f182a0ad1e30dd50759523c61baa09b2b878c2cf450ed50f1944782aa2c1e30aa906d99a244eee2096904d795c42eee36d91368897d448ee309d524b85edc63d920940adb8c3ac419396b71858385c1c12f60b7b05938329c44a57d718f7183892bae32bbd06d95b5c67ba6175905439ac4490e20b7b069485fe43ff60a60a4b8c2aa46e7a7ad13268835a43ffa4c310ffe8300c7bf60e8b393882bf4455e1f7531388304c2f25727196de837f2a4e30c131413589c63ffa083b051d8ddac1d16178b0609831ec14d6090b069183a12b0e317b905105a1c61d162dbca438c30045b020ea8a838c300410067cb10556832b48b621f591cae8f1fc190e0e8704c3825ec3ef60cfb070387f1c2ef617c704a082f44145a08f10b768ebf4138626c2a2d8c30041d52089325e892ac41bd21fd105788381c120e097b05bd839ec1bf609410516826246d0e0a210bdc8338a95630c873518825ec17a20e0705785f2c618020803044992cc43eb2395d1e3f8321c150e0e8704c387db415da097b05bd87dec19f60c2d051687c5c3ece177b05b38338c128217230758968c296634bd1369887db410ce3c7f0fbd87f4477316d31860083aa4100608930616828b4d4620de90fe882bc41c0e0d0704bd87dec1cf60e670bb38219c12820aed07588338c2e465a3184f683272d4630c01064383a1c12f61f7b070385dec85a20cf0b618c38f413ad4c31989587dd41afa396b05418afac593a0adab418ceeac3e3209f30ff1540c618020803054383a1c16f61f7b0ffd85dec142e094105218232415620805053052f461d521f17064b825ec3ef60c8706839b7461bd21fd105785d74618020e7b0bfd8250411920eb105305a74618020e7b04f382504119209dca0e8c217415e17ed187548381c120e097b05bd8321c104e305906f45eb4669ba0e8b041d8e50295a3092d05105cb4619e20af106e890b461d620940be68c3a2c656d5cd18597829741bda2b56ba68c30e4eea20984b268c34ac11560e8b0625820ec10f617933bc887e4ac1a30ce53fa8503461c7a174ebfa8c7f4410495f518554826a413aa4b50bba8c21ac14d60e8b0bc582b6c1b760a3b10ce52d466e7a0a5d382885e2c17160a6b0f6d85cec2d7609850742969443f26083b071d83a2c3f160dbb0b8d821f41bfa1ffd06d9825cc3fe60e0b0686826d419661f4305695694610021ffd05a182a0c1a463dfb071187de41d1617930fc0834ac2f360c3b0560827041b160a5b131d8f73ae0a30b1b06ad828ec2f7617930fc99de441d166390bbc8c7ff41b66086b1efd826141686539105058302c57d5539184b9836cac7237d911767837f2fb230aa910e7836cadb2308010ffe82b642db209d9073782204150a086b053583a2c2f161f4b0be5834ac1d561feb0b6587d6c147617930fc982aa413aa0e3d3148826a4a523087d157f58a4615520db306b49924466562dbd05058384c501d64918554835c4619e1fed15055a24610021ffd378882b642db209af07379d84415096f1186d99b4448e225711843982754aa21471184ea93042f62317231aae56c4614623706b588c321c1d0e097b0fbd82c1c2ef6223d0f945744610763dd6b688ced8413aa373cba88cf74cf50155118ffe8994c12360b1b0b8d83a2c2f161f8b056d896ac14d60e3b12fd82a0adc2317072708c2dec2dcd76118435829ac1d16178b06dd87d6c147629370bc95c8463ffa1f5b046d85e2c3f160d9b071d8deda98230db31b9e85ff417fa277b115783a2c18163410a408c7ff41b661f0304418214c18a60a530729831cc14e6177705278253c11de087f047f85ffc1a0617b33110953848bc20bdd055482754196674a104d49a6828bc359e104ea8df2ab3c30aa904d49878413aa69a1065958786a44209d50659830f48a4216bb0f7f85e2c3eb60a3b0bc98204c11b20e9119a582c1c110e097b067d8321c1cce1767063399582a9c30e61273082f741c7a09d50659830f4185e4521065d85aec3dfe0e8b0bc5834ac1cb61f5b051d85e4c102608d919a582c1c110e097b067d8321c1cce17670633995846e420b7d1ce7595861d52089906f48222482c2) (ReplayFast.packedGroup 6 0x17e90414584161b664805074585f2c1b7609730554836cc1c160c0b0686825241636171b0f8d85e2c3f160c4b04a5828ac3d960e3b066d82e4c2ffa1fed040c835c410520a10a402c2aa41b660a4b0565820ac12360b5b068685ff41c160819050c835c412e60a1105dd820a4e7f30d8b182f54fe63ffa0db3054187b6c2f1617bb10cf825caebf30aa90ffe836cce3f216df054187b6c53862ff6b8fcc2004d1f254f917fb82ff45fc20b5b046d82edc16020c810bf791ce41d161f8b3e048d0043d96628118678373c16623dd3072f9a82458a554f985548b6f41d1677391067835a2d1f3080105549e5e4c6f20d692bbc8b6f41afa0e8b1a9d8292ccaf1577984008bfdc17fa2fe10fad82c041902178b04a582842c6f30801069585cac1d16178b052587b6c5fc26579858083204142179798554836cc19c20961313c835a468020b2b045583a2c1b160c4b04158246c16b60cbb0fe5821ec17fa7eb90686949e61c160972b13cdd1e4ff7217ef17f08d4ec1afa2ff6ba3cdc1e417fa0b5b066d83a2c18960dbb0f8d946e2e0f30aa906cc981e61a1a6871048d5fee613ea1eb52b5c8bfdc17fa2fe105ad87d6c1d16178b0bd5828ac19f22783072f823d415f22c530463825ec164e0aa714998279417a6085518b985e24142a0828a8dcc36cc1a1a41b98fba825cafd730db304b9825243fe676b9b25c820a2ad730aa906d98366415320d7d04b98b6f417760e8b06c5820ac12360cbb045d820a41a1a0c33325cc2854156544b9840c85ff2f1733dd319a58bf4c91730cc90443833ec2d8e0a450722827e41bf26c2904a05dce615520acb05ad8a53a8e730963053f5ece61c5e099110c75ace63dfe0991070f5cce618020ea905d98224c19fa39633e048b14c72ba08c7066382b1c12f60b7b0fbd839ec164e0aa714998209c1b4e0cd704f282154e712177106d0826c412820de9055c821d41a4a0e4d068585bcc19157c39846c98502b87325f304005b0e61552087d1a9d835f41ad164398554836cc12d20935069a82cd42e6a0cb70b5b82c3c135e08bf0bdf87ea410e60cdf0b6a96d64c7b2096306b187afc1bde0991209458f6681b258d92fcc87b3ce9b208d922ec87afc1d2278d8a2ecc7ff4187a5e99396c8ddec8542178b051d85e4cd5b20e8b056d82a0c18460a230759839b43d761f8b05cd5ab6610d6099b2e505cb663ffa0a8b042583a2c1896083b065d8376c46c974d985ce87afc1d2208d93c6cc5cf4c28158d986f7904a4c1b20b9d04c887afac1b3709918c75036614ca0965062f837bc11ea0af9209483984631e0e3d3a3456d6610060ba306ce9ae6414f20ca33aac8299412ca0c5f057c837baeab36519384c87b3c9cb20def057c8317c82b22711040b89f4c142d41598f5f830f4f0520859374c5396618020ea904018224c2e0a263504e187b0c11b22d75057187c5c112e0c9704bd82dec3ef60e7b064385d1c102e0dfb06838e1d4128209051e728e9ec13622561051057e661cb20e3d13298246c16360e8b0bc582a2cb7333bbd37905ae663ffa6a190446823d418be0a65328c9c2643d9e42990f5f830f4dd3250991c1697a6415062e3906ed825e41896331104258ddeabd330d3915cc5ba661bde30252ad4825644ca67829048d82c6c1d16178b05458366cf9e24ca0a14cd22641bde2711040b8285c122e097b0fbd85bec160e0e87057d9d6a2913350992f8c5c2661cb24c88a84cc25644ca660f11fdd8246abe332fd3368c825ec190e0b2705538279486320e550fa4934641a0e1f7b0f839d6a2863308030f9197466167a25ecb68cc2c1c59694d1986008250479ca41d0b28cc3984a2325fa906f7983c41cb20e910f67544663d7e0c3d333487b3c631e080304498ac3c1cf6097b0f8b82b8c1d0616e2b50cc200c1126466906f78259490320e613078839643d9e0e9115879c5a41cf60e832c0cc25ec3e2e0ae2a40cc200cf1d24be91329983c412360e8b05458a6f4777a1ecf046c9d7a4167a1f2319d68edb297d30803042c8396412b21ecf3af487c8cbdd20bdd12f65d7a65266097b0583907a4eb520a87074382dec3ef60ea70b93884ca83d30d7b1699823eabdd31ffd040182f4c3e460eb3131a832ec2d760e43074585e2c15b60a3b054185e4c102630b505098381c18be097b05d88389c10c978e9860083aa4100608930f5f830f4ccd21ecf373482164e2d20e8304e187b0c15c61f17044b82a5c12f60b7b067d839ec190e0b270553837ec110e09e5171a8215416921f490494837a412820dd105105c5a6100608930b71898d43e2e1f2319d95b9a64ca660f1048d8e42c6ef56669872c9d2228cd3170521349c2a4e6524fa9042c8f74c99121ecea134c3984bf521ebf061e8c63ce8d30e591a47835ec11f60b7b067d83a9c3e4e09e5062a8215417a61789178757ea64e2230d91f1953ea6e15273292d5487e14107255a913888205c122e097b0b7d82c1c15f675a90f67839641c7a7888bad4c5cf4f50155a98f5f8c094187a09591c8a8ae644ca6091b068d82c6c2e360e8b06c585e2c3f160adb059d85aec1c7621110bc956aa61006089304638271c12f61efb059382a9c102e2933074b827944e221f23042a8238c1c8634e5066487b3ae1530a6507328359418be1f1f047a82be4e652395d181299ca63ec627110bb18205c4772097b10485cca610060893064382a1c1d0e097b05bd87dec118e1f17075385c9c142e1f8504f289c4413860c550f918238a82537c0927a487afc173a63c9053c827e415f20c5f0532948a43d9e0e59051e9d222a4533dd31812825649f927829066f5b0a61802080306dc87f041486333105945e0a6187a09630b6a8994c12360b1b074585e2cc7e216bb0469826ca9f930c01117b9abc4118e097b073d82504187a74890f6783224839163c985228231c2d8e097b067d839ec110e395d1812825641aca7ec9061e9d2243d9e0cc9074482ca283930cc905945fb2619be64c90f679ea0417ba16d504b18994c1236171b0f8d83a2c3f16))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d4a65ac2e8cb16974b586d9831942eca179315de85cbab16b6f3506ea83acc1b66573504b985fccdfaa763506085bcd61b660d653d9a85e4aae6b0a71359a836ccf66b53910bf99a3c2d66b0aa906d99bf542f260c11053282fd4101a0a0d04b98242c13661fd33f1a835a43e62758105cc821b41b921ecd070a82b4afc6b0aa904d482524679e25b2bb1ad70d417fa0b5b0fad8236c1d16178b0fc582a6c1b360e3b04c985fb4a0695c3586d98db0c1d16083b065d8264c1d663e730ff99d60412e62123074d540d6eb02086cb01ac20043ffa0d4d05a6821b2dfab0dd53bea53f56ca420d68bbeadb294cbca4c15378a9af5414fe7d14b5ead4f5419b2086f2e8a54f56f5aa0ba30bc98319414ca096538ea85f5c3dee0daf0fd7825bc3ede70952b6a85cbae3ab5d1504a682edc1d1e0abf06bf87dfc2fde0e5f2b6ad7ea4b62a2710a36ace57419e17ad5840087ff414e2745504a68320c176e0e8f055f835fc3efe0c81070182c0c96aa17ef04c892354115a4354a46ac2aa416b61f5b074585e2c1a560a2b06149ed54147e1f8906b4822b4a6a97b558bea8a87cd6ab093d130f52d5612ca0d630bc954d5617d2093d1e9f50d5615520db30bfe82ff484aa0a290614943c415320d2b05958ee2c1d160d8b0ff98382c12360d3b0fe587eac10360eb30559825241ac60e5d056982854102a0d0d05ca8299411f14255841583a2c127a3d3f05f48b6f2e8ab08010ffe906542ffa0bfd2e8a85b6413b217d70f7b836bc3f5e096f0fb782204e12a085d04c8976541852082b0745822b41a561feb043e8daccd92a17d505575765615520a990554821f41ad20b2b39fc9e6561b660b2b1dc58362c3fe60e0b040d82e52832b0b5b0745834ac3fd65d150beb87bdc1b5e1faf04b787dbce12a170504c882174115a6c950bea8b1fc89296c95849e8f4fc15da0be9150f912566d660aaebc4ac300415da16ed04d68cccae12b08010ffe82b642db20e2f04b282212de2b086b0535839ac1d16178b0fc5834acff495b15840b8285c12f61f7b070383a1c862b395d1f9a5f45618de5d158ffe836ccbc2a0b5b074582b6c1b762fe126f28264c13660943288ac2a0c2fa60972a08add794c02a2ff6af0ac2aa417fa561504d490d92ac2b0db3290a943c410560e8b056d8bbf43fe64de4a90ac36cc2e563b8b0bc587fcc3db64de4a60ac32ec48e66fa4aa0ac36cc16b61f5b074585e2c1b7616bb04b987fcc1d65601584b29d7946e7a0adb0f6d83a2c2f16082b0b95943c28fcb0aed1e9f85e9c10ce4be58fac825ec3ef6275721f2c39ec1a0e094106e882bc29bcb2fe107595d79612ca261d307859796100268e5069582cac2e560e8b06c585e2c1056099b05ad9ac843f96081b05c5828a4185255650bfe82ff4f9ca566504b6839b43d820ea10fc05f39610021ffd06d985b6413b208811a018382c3fe60b9504a45a39610021ffd06d99be94e0ca55652cb2822042e067d6529b28258c1d661ff339b28edbca1e16b65995582d6a96cb09652e525cd965c3e0a2aa9b2c2aa41ad24365b4389ac82facb0bfd05ad83a2c153609632c405559610021ffd06a682d3418d95965ab32825b41cda0993133982d6c3eb60e8b0bc582a2c14566a00bb32d9994accb1fa318a7599963ffa0db304b6839b414466c6506058244c2fb60e8b041582d6ca1e16c65840087ff417fa2ff7149d82d6c15060ea1074582f346359706586cd82e6c2f161f8b3fd2c7d6c1c5648a4b7d2c5aec1376178b062587d6c125648a4bdd2c300410ba3f351b4389d5c1c0e0a2d1e3e50e964582261ebed2c30047eee2e631b698231c12f60e7b123d82504156216f90bb88c38c7eb21fc51d385069610020b41046082872dd4b0e87173187dec142e2710b352cddecf94946a5917b9abc4f81208c71ff08a83ae54b08c70bbd8285c4e2220b2be52c2e74b94b0b6330785b29610760a3b071d83a2c2f161f8b0695828ac11b648a5a87882ff2e14b7f0128785429616c6377b215050296155209a93ed057c96176230e2b792c2174a0e14f25840087ce45be6317ab392c30045fa648b9165a56c9610020aa90ffe826042f221f9105418fc1c1ce15d258ffe825fc76c23c1d0541554961802708505ee838f43fba0b330b999b8942e6e1eef04ef82b3cf81278b8b712c36cc988a474538e2988943d6a097306dd83a2c1b960dab05f591512c44b0aa93be283a2c1a5616eb056d835a43dca2fe11ba582edc2fde473906e78362cf8123dd319a58346c4c660d0d05ba8397aef8b0801055487ff414960acb06e582fac12360b5b0686837f468060e991867839c416820d0905088345419021ee50541837ac3f1609dab8e2c2aa41b667c85074582b2c1b960dab05f58246c107652c5068687dd414160d6905c982f8c9a8952c58400827d43d6a78c50f72993145ba61f410ba082c52c98b0d090f9c82c52f18b1eeb06f58362c3f160a7b04ed8242c5fc20e1305db85fbc8e720dcf064f88b4c1cbd474585549b9143d6a2dbd074582b2c1b960dab05f5915141afa0d6926a2c5cacc6f2178b16e9985128a8b080106d9825cc6a7617bb058085e2cc28b0d090f9c827ac3dca0b14b722c2aa4b88a4a45074585bac67e61ee506cc8f8746e954a4585548246c1a1a0d9906b48f9bc16555c4586d98382cc0f14c458554836cc135209b524c282bf4970a0e0b06868246c1a360b1b0b8d83a2c1b16178b0fc582b6c15560bab0bf58252c3d96758517f052e163ffa33f307458292c15960cab06d582fac61f27585840082aa416020c8111fe85fa411a22dcea4c2d2a147346080105548292c15960dab05f582d6c1bfa0819050c85c541ae20e7131428b7ca950b7c85074582d6c739d62858b9c8248414217c85856d831ec5fc20bb70bf791ce41b9e7c091ee98cd2c4c6628f7072f5c21610020aa93afc826a4a7f20b01064085b7c136a610505fe82d6c3eb608db066d83a2c2f161f8b062587d2c2f960dbb051587b2c3e360d0d29c885dd4116209491867839c4aef2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd5043c824fcbe3a0eb10bb8838c4118a749d06f487df4d13a331305215d276130e5031067d8357c2f8e0e7926d65a27610061f7d18258391c3ef6080705f39dbb2be3b0c0104a0921c41af60db10fbe8dd8a8e3b0c01040185eb4175a38d8a58ec30041cf6590d22f658c761cc260f112075f476cb9a751d0730983c4499d751d86008200c983a0dd90bec87f5c13ee17af06778360c2e9e092f046c983c48c3a0caf061a83a24b4420ca8a30ec200419aa6c1d3ba88edf417c60c39163987e0411820b413c765b07657ce0b2ea60ec30041d52701d05288394413ae08d9042e90e943ee1701d84019a4b491da084306a78247c145e60f1046c8987c8c1a0d550b8682a34f3596bed85d982ef414fa0dfd0679825f4146656f4aef6c30041d520941046485ca411123306a2f6c30041d520803073d85fec190e09e7040b825041bd20a430fd887df4eddb0a61075183772cddb08c9260651bb63ffa0bb30f8c82d44f1da1ee304f182a0c6a760adb05f987f4c1d160cf3065d837cc3ea60cb2bc76c7e4c604e2983041d523b610020aa92cb682f3c3e9e764d3078833943eca08cf06678edf472820be3343682dd410760c3b04d483a2c1b160eab0bcd8296c3dda41a50fc0834841242796d96de82e62b2db0c0107548200c11b25d2d3c3687d34119a0acd0676821742f4e1fa70633825ec16f60cfb064385b9c110e746d05c68339419520a9f04448fd8cd0d9746d87548ff0478fe0d191c0e5e1b6ca5a432cac36c2f44b0e1686d85548ce7472820be306b4820ec10fa1ed110bf5beb6eea20c39163992eb2af5b0bb3044987f44d0617bad86e183892b75b7751061c83212975b08011ca082f8c18721eb51b26830ec16822feca6d6c7d14184a1ee30fc99f344107579ad860082aa41d5217a70fd38319c12f60b7b067d839ec190e0dfb0bc38221ce15a09410710826b4119217290444837a411320cb12dba8e8bc14f2097d06fe821f41ad20d2b07458292c10d630f304085c2b610020ea906a0828b4151217290ba4837a417d20dd1051087c6410720bbd3486837f43f022c733438821aa865b0c01042e9d032ba5b0c01075482fc42fe25a210b94594b6171a5c4d3c96d183410ba6ff4b496c30041d520bb3067e8223c2d7e0c7f047485dcc11e609cf046c82174dfea17a70fd38219c18ce097b05bd87dec19f60e7b073385d9c172e0a070b7387f9c3f2e0d070443827b41cfa77cd05c68339419520a8904a0838c41d621f70bbe6c30041006089313ab8fcd412820a2d14108d8843eba172906ae830d419ba0dd3046e83a0c3e261f1cb2e6c3004640666cd0f5b8223c2f5e16bf063f8273c146a0ae5046c821749d9b27571b10889f4dfe966cd86008200c919a0dd90feb827dc2e9e0a3505728236410ba5ccd9af68231c158e16c704bd87dec19f60c8706838221c568148cd860083aa49c9a0e5104eb82b9411b2085d21d2833c2ee9b4d4d1ee98c52c66960b070b838221c12f60b7b067d839ec168e16c7063399134a2994d4d864383a1c5cc6097b0fbd8351c118e17a70bbd8285ca29b0e450522833b4a6820c2d0516831e29c9b0ae533265d93618020cf728065993646ee6a4d05e7828d467256a4d86009093419ee08ad042e91f92849b0a353e1c97136b4422f92b626c7ad450894c4d875482bc47cfe2d42b226c300410060a45195f83912d09b0a8b05c58212c1d16178b0625820ec2f760ddb27c6c7e4ce61a1792abc6d8c348be9678dbf80839b28f1b0a91061b5ee3611b23c80adc6c32a4dc220d5ca5c6c30041d520ca9058385c1c3e0e097b05bd87dec1cf60c8706fd85e1c1a0e5b110bb8837a419620941055c92b42831b08c70b63825ec19f60e7b06438221cea21668d86008200c1cf60817058b825041486271106d682fe41b457c8d8400839c41ae2092104585d23610020aa9344687e041a1217e9117e5a23610020a0106609dc341ce1608d841d838ec1d161f8b109b5bc361cc260f11c675dc3610021f810f9885d0419820d70ad86c302c2f256b0d8bde98c342ff9730d8ffe8b15c1b65630d8ffe836cc16b608db074587e2c15b60dbb071d87e4c58ae1792ac86c5eb41281690d86d982a2c17160e8b0bc582d6c107617bb06fe8d2f42f25760d8600928341005660daeb885e4a8c1b0c67153e97032b41b0d071e6087db2941b09c30fe0821e2a41b0ca30571588363ffa098514fd8cf72b81b25f706545b0367276261ca606c5d2490e1740db7fa89d5c2f4e08671e3f825ec3ef643e4a406c2e2c3db673f4a806c2174dfea17a7043392f9478fd6ff586008200c2dda0aed0516830b4195a0aad1c6c5afd6146a7c38a5fac234c43b173f5930e967d2a7eb0e3d17f085e8c18c60bfd0f6d8d4ec2f16172b2aba597d6147a7574a2fac38f41baa3bb6acfaceef4c1e169f586d982a2c17160e8b0bc5820ec2f7654f4af7aca21cdba16ef5849085cc29deb0b750bba8d00aadeb0d13188359bd61baa0ab2a37ac36cc1a5608ab07458312c1076087b2a7a58bd61b660b5b046d83a2c3f160dbb071d953d6a76a0972b27ac37a4150e0e8705bd87dec2e2e0a1706d18290ac1eb5b7504bd82d5c1be60cf3072b8255c16f61f7b0ffd85dec44e55b758600839ec2ff62272b9bac2ecc2f4e1fa704bd82dec14ae6d758bab837cc19e57575a2ba95992aaeb0aa906be93f528aeb3db31fa69fc02b2eb08010ffe85e0415b216d904ec85f5c3ede0d0104408240c2e064cb53fda969d415ca7c74ad3ac35542faa08350557822bc6d6609b51f595f1d61b66097306ea836cc14e20963063783044832a09910bf98282c1c260b950b9790ad4155d7fb586d99d2d412e653b523da92ed473220d2ea3dac35542faa0eb30fe982aba976b46b506ea90ed2a76b0a65070985e4a876b0db30b9783acc3fa60bd30bf982abcdfaa0993047a82be41cc21ee3399c8b98c6da617b5065c8231c1a4a097b0fe8839ece7123c2ea35ac7f1c104e097b05bd839ec102e0cc71a478dafa856b085d05d89f0247eee) (ReplayFast.packedGroup 6 0xbad04a0960641cf569e387548200c1a820a8924d1827fcd1c60bad3a718c52c66960a43058385c1c3e0e097b05bd87dec190e0a5706fd85e1c1a0e706328319518c644974e386aa830d44c6a09df3eb19858c1d3d68e384499798c1aaa1f8d0b8682a34186a09df30b183a7c17a27d630b71898d4f2c61f17044b825ec16f60a570bc39afb43e317d6384018224c1d061ec32c3682b8c1bf60b7b044b5e58e1d5208930b71898d43e2e3ffb385e5858e10023b7d3fc096eb2bcc70ea918a58cd2c160e17070f838221c12f60b7b0fbd833ec190e0a5706fd85e1c1a0e0a9728319518cb0c60de8aa31c22641b62686d20618e9eab0c7089306e885b8ce0c7614304015418e10020ea90ffe8200c189a1f0d0746833943eca0e9f06af8edf47282686d0fc0820ec11320b75049082c841d160de9047582b6c1ba21f1905529afb41426241105215268e10ba08ad05168b1ec1006089305c682a349146097b073385d9c13da327f06e885c2415e20907068382dec3ef6178704338325c3e321f6d05de87b0c1bfa0ce304be85c8c3e3948a386008381c2f4e0af10be087db2fe470c0104018c304128208c907588d2b4194632acbd91c28d480415b23860083aa4100666c33511827fc103e0a3505728cd2c62960b070b8387c1c12f60b7b0fbd839ec2dce0d0704a0823242f5a0eb1195685dc419460a4337fe85b0c3d860889058c87d72d4470ea9042e822b4eb860b69301183554171a0a35061a87f54a0e21eef04f782bbc7282686d0f5a838ec12ea3044b011c30041006334b18a58b1ec160e1f070616825ec3ef60e7b073385d9c1a0e094104f683ac44aba0cf10b9182b94123e0a42bae1d9bb49386334b0583825ecb3870e6704f68c9fa93870ea905c685c34146a1fd5351897c74123e0de907589a274b80566c385449fd0c8586085d0456828b43eda2c7b05c68f1fa85870ea9040f828d415ca334b058387c1c12f61f7b06438341c1bd2089906d89a1b42ee240c385e883a7afe870ea9040182da41ba2444305bd837ec168e16e7060b9290c13fe081f051a82b9466962099058387c1c12f61f7b04f38341c15e23a7b068e8930c163a7e4305219850e13861ec305105f90e10060ca30f9187e141bba0ab90f5c833241d3e09df38c1824fa94870803042e822b4145a2a7b05108b1ec4e2209c305c6830d4f9621fb8a221c241c2e0e334b05c6828d415e2085d040f5810efa3a0b8f073f829bc10ee09bf0be7827fc11b2631d20c18207c146a0ae519a58c52c41320b0707228291412f60e7b1b5f8d6bc41665341074f824fc1abe09df38c1ce50411aa0e7536265060e1d5208030b82983c413aa627d07418390cdbfa5f0306a082a241a5a448304bd8321c1bd208990ba49a1b42e520e9f0b838d8d4b0d9448384fd82c1cb0da334b074f830d43faa09df049f8d334b7595f03875482ecccdda6ffd04bd8301c1c0e0b0705ab8cd2c171a1f8d0b8682a343faa5f1d0bd683ac42ee20e312e01837a4150e098706c382dec19f616fb0ffd87d1c3ece0de7042b82d9c1aae0a610702827b4c406097d0bbe837f419e60bbd0b698a33ac4070e9d06ee85c4c12655c0385d987df460960a4707238251c16f61f7b067d8259c17ce0c570473827b41bba0e9d0b85824cadffb0c0107548224c1cf60c8706238399c2ece0b9704a0837a413da17ad075887df477fe304ab6fec30041d520b69044496df4e5fa09410710823242f5a0eb10b9482c1c3e0e097b0fbd8321cb6ea0d07053c96bf41d3e0ce5187156bf6100277511dbe8a6d2e5fb0e7b0bbd825ec3ef60e07058387f1c178e334b05c682a34186a1fd504ef824fcfefa1fd1074f983f6b75a177937d65fdf61006177105d88930c3e8a0e792dd683a7cf75a60d0adbec300410820d41069683744d2fa09fb06fd825ec16f60c8706e385c1c66961fd52f3e8d334127d697d8400961b414420e9f041c9dd4476fa3566af3ec2e34151a0c3504ef96eb41d3e17b92c368a84c1bf61f4505bd8241cbe49627d860083aa41006655d042082a24ef7a0bad05218205c142e314b04bd87dec3faa0b070743824fc2e52174906f48374491b977bd87548200c967a7dbd05218205c142e097b0fbd82c1c1d0e24750b945f6f618020ea905d98224c2f8670bd0ba4833241bd20c8705438261c12f60b7b067d8381c160e1fc705738265c3e8e17170be38cd2c171a0a8d061a8277cdf5a0e9f05e892ac42ee20bb10b8e828143e8a0da304128389415ba0c210ff187bcc2eb970bd87548200c2e520b0704bd8321c1cce176704f3837a413da0db10fbe83a7415460ddca59ec200c1ba24c3d0b9482c1c2e0e1f0704bd82dec3ef61747073385d9c13ce0817058b8295c3eae17870683827b414867a3d0f8c82ef487ba0dfd0719825f41bb97a3d85d983a341b1a0b0d053a8e9ec15e20cf3058e85c741466088aa61ec200c17660cc9049f9237412f6174706e38399c2ece0817058b8295c3eae09ed052190f74e7ba0d8d0586829d419e6177d05198344c111573ddb4ee87c645346334aa1eec2ecc177a0a7d06fe833cc12fa0a3306898368c1d3a0bb105025a77617660b8d0fc685c34186a6bed04ef87c642f0e1f87042382dec3ef60cfb048387b9c144e3a7b057882ec42e3a24c3050287d141cf20da32dd682b7414660e9f05ae833cc3de62deca46ec224c1c0e0b0705c387f1c132e334b05c682a34186a3a7b0f8c8277c126224c3053e839e41cea1fe32dd683a7c5bda0d2504a2820e43e4a258b06425957618020803238e9e6741112425d0464825041cf60afb04bd85bec160e0b8704cb8245c66960a4305c682a34186a17c304ef95eb4df5a0e9ea12ec20041802080305d985ca4160e170704bd82dec1cf609e7040b8295c2f0e0ba70b7385d5c12820a430596838841d6217c32dba83a8c100a0c0506ee8357c127e097d0bbe837f419e60bbd053a87d74d3ea0af30fc0823048dd9799d87548200ccdda4b1d04bd8301c1c0e0b0706a387f1c66960b8d0b8682a34186a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9306c582f4c11ca0813040d8365414f2512b042282914157216b90bc699a3412f60b870f8c993d2a25708c71309825ec162e0da2af15c399412ca0d65074982a4cdfaa0c1107258362c2e960a5b04e882872a4570e8b052583044d6417c2b8fad85e2c12960c11246a5d0ae1b9e26d32c158358c15ca17eeac15c358c2fde08d93815c2cf4a05767253ba68cd2c135a0ead05838221c4c66097b067d85d1c2d8e0b0505225af2e3f5a4738a5e5c2564594573cb861c83852a7970c011d0f83174efe57dcb8600991342d8e0cfb04439c72aab970c01040b8245c12f616fb058382bece3970ca9045482a24476541cba0dc836cafd970ea90fd699b2cd9960ce92ba5820bacd970ea9047495d2c139d5acb860083aa416d20db10fbe8e8bc527e1f70be65dbbd410015ccb867293132d9970a5d06f698c348a666042b265cb4f414ba68cabc65c20c45d4558cba4d19584ad1970ded2465d22ccc08570cbaba587f5c2f5e0b6f0537837b4c61a0a5d229994ccaae970c0107549852c18820a510728835443eee0877046c821743ee20e070683825ec3ef61767040b8219c4c3e0803045687db4193a1ec313385852e18020ea928258290417e217f1040482ba42dd20d4f05c7823642e520b070b838221c12f60b7b067d8205c2dce0c67054b9e12cc61a6d932e965e12e18ba082d1d0f85d744e223d06a825c3aa417664bf30b5e87af4137a0dbd0bbf87ffc3ee616ff046c94e2ab7170c01073d8279c497a0940a9c5c30041bda085d3d4583554171a0a35061a87f54143e0bdf059f983c4c1fa0d9f04569c6ccad16588b04a083ac4113a0cf11adc85d9aad170c0113ab889f415d97a8b860099fcc115a790b059f82354ae160d9f06729c6cc9fe6588b04a08b3041d62097b0bb382272b11708030449839ec1af6097b05bd8381c3ece17971f9a87c742e461f12ab85c2aa4118a3b7d1ca082f8cd0da083b061d838ec13520e8b06c587e2c11d6179b056d8296c2e361eed38855e42e596a0cc905838ad8c3db9710baa0593fcc8c160a1f18c889c4415e2081704bd8301c91460e30a305c7ff410061705307890694c2c67d3305ef838e41d120a832dc685f0c3d862634aa05c200415ca1f65050f91dc42ebe41a505ba87e04fa660d0d049082c84198a1f24a7f9d3b34180177f39b1088f0444f967f3b99988dda8fe70e8b06b55efce18020e7b0bb38b57297e70ea905d996acc3e6a08b5065a82ad42d7e0c7f0bb9823cc137e08d923398217410020c0127b9822a4160e17070443825ec16f60cfb073d8205c194e0c673479821041a82597305728339417de089f30789dd449e660b2104ea96eb4190a0a89056f820e43e2968f386008200c128209ad0fb682bb43d860a4306519d7429ee708c90664830fcb2e60ae5067287d9417de089f052f85d54eea20e79073a8a27478ba0c850686820ec1c720cc5074598fc2b2e708ad06009b9cc12f60e7b04a082a24145a347b06545b9ce11260cfd04d38235c19160e4ca339c30041006089306aa82e34146a0c350fea82fbc15be0c3f3078837b4c61a60fd380e8227c10ba08ad38d99584cf76608c904a0839ec12f60d470fe385e9c132e1f6d0f6187f8c4df97bb384018224c2e5255b304bd8351c3f8e17a704cb9d8343eda0c250f6187f8aab670c01073d85fec1cce176704a0827b4c36571b385e8828b4d16561b38400838841d62255d27998298410261f41053c85e4c453a0c84ad59c236495656ab38ba487b72956748b32d995cace1d520e070683825ec3ef60c870f838f3f2996717a70433825ec3ef60e7b06438341c989968b3ad0682bc291670ded318682974d06560b3869585e6c15b60dbb063d8f8da9e6708010fc08a664102167338554821aca52224b6ad99c37b4c61a0a5d30215ccce3fba6b0ca999c37b4c61a7d1ca199d8c74de197d338400820ec14760e8b0bc582a2c14d63566a299c30041d52080334198213411b21f5905ac85f3c179e0cf70ba7828bc1bd2085d045682a1c1d0e09871e3f82dec3ef60cfb0fb687d9c2ef60a1705b387b0c145a271104f6898d4128217232db85a0ce1802080339a985f3c179e0cf70ba7828bc10ba08ad21e99cb4c3d861f6d0bd38219c78fe097b0fbd839ec1a0e72d0a1e9c200415ca0ce50fb287d3c119e0ccf30788e50417c6686d041d830ec14760b7507458362c2f160eab0bcd8296c12961eed20d2820441a42092105cc835f45e4572d3a669828b43eda08671e3f87dec1ba23b98a669c300410066a312069825ec1cf60e670bb38205c128209ed3d888290a81a70ea9070385e9c19e20af10fb6836c416a216cd06f49e3b43fa20be304675cd4e1802080304499914cdb260dd905ec85f643fb209f706778360c3f060a6f042e822b4d4a659c304bd82c1c118e1f173b29828d419c57653865483a24195e6c53049782b943f096a5384449314c195e6c530497828d415ca304106545b14e8c3a60f0a629c30d43f6a2f5706545914e180208030fa682334199a0acd04c7833fc13060e7f042e87db42f4e1fa70633825ec16f60cfb193f85b9c3f2e08870444835741952175d053e830d41ba56d93860083aa410060893394982fc42fe2080906a782e3c2e52085d045682c1c110e097b067d8279c102e0c67054b827744e221f6d0f9187b0c19c57293860083aa410065b230b82983c4d3c67013042e822b4ac26334b06aa82e343f1a170d054687f54f35a6a310fb685b343d86711305c185f0c9226097b070382e1c16ae0cf1057883ac41b620b5104a0837a4a0e278ed0bbd8222416320be30fbd85c7c12ae46eca489c39ecbbd97113840182ecc11260ce3131a87c5c1aa60b5304bd9a742ac270c0104018224c160e1f0704bd87dec1cf617fb073385d9c172e0d0704a0827b411920eb1053089574113a0cf1065185df47dbd701386008200c112609ff3af198f8c66960b070443825ec19f60e7b0bfd82a5c128208c907589483414c163e3840183554caba0e8307219b7f4be0575e386008224c2f5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d5065982154197616bb053c82be41d16178b04af828ec9dea3c5d13c15261e17660cfd0f6e85b7419920e290499835741ae60e7cbb43c3aa4190e09e73559837a2f50f1fef14de983c2d50f1ffd06d9825cc44560dbb05dd83a2c1b16083b040d8256c3f26179304f182a0c1c460c230fca8a3ec12ea340306fe5021e1ae228b7199b57c1e7ac20ea8b783c3004100609410bd683ac411925b7518718328cdff94b07861e9116ae60f1f933c76830ec13a20d8b0ba55741e2fba6b0cb683d9fec13924efb22838bf6c8665450787549841ce19608e9067485d6414ba48cab083c20042de216f70b8782a3c3f1e0e4f048087c041b1e08d93a0385fdc19ca085d255891fec1aaa09d51860837dc63225ccaba03ce5041476178b04a582174102208ad3003837dc13aa7ffab003c2b94f6466bf4bffdc5c14e9a20a0f061a8b83cb196765ab3fdd5e34d6f547fb87549cccccdb60bdd071e830f4d6f64efb377d8903ccbf670cb0474833a42eb248cab2fdc5bc42dee170f054787e3c1c9e0df706c7987ee146a41fb857282364f646502ab77dc5c148df54efb875485b5c3ed24333386551beec1f616f10b7b85c3c151e1f8f07278363c2fee0e912e7dc2364d9f70ce5267dc3aa4115a085d21969f2c4e3660b690ba4836c4fe46170d30cd583ee1d524333386585da411d20ce90bac9914c86f67ecb04ff922cc83056b7b8be78275c11ee174f21999fb2a86f70cef2e685f5ee10020aa905c885e443f220851062882b5c17ae0ab706db829dc1c021701041b87b5c3f6e0e91046c9eeec146e0ce506d99a1ec1d160a4b06d5821ac1236083b065d820443f26179304c288abc13c60a0b0bf9822e41a1a0c1506595a1ee1d520db30475836ec12e621a30456821749662093705b485d2415ea0c7130cd5eeee17c6465b181387ad42d9a0b37045682174186a2c7aaeddc5d64c9956dbb9b3782b2a9b770bb905105d6ee10020aa90ffe836cc10760c3b051d838ec12760e8b06c585e2c3f160c4b0fa585f2c2f560d6b047585bac3fd60dbb059d85aec2e3608db04e5825cc1bfa0e0b06be8302c3fe62dbd0686832cc1b6a09b5060c8351415a616e506b8839c4f91a0c0304908f1cca1b5773b86d982e8c1ac62fe1063185e8c3e660a1f05fb82fbc3fde092f061b820dc183e0df70fa78207c15b61edb074585e2c1236089b062d82d6c2e561f9b0bdd825cc90760afd0554821f41ad241cb06868a00c48ba16ef361d87ad43dde0c35126787d94f8716c3b857782d948875743ba0d28b74aa8770c49069882e62887724cf046c8217499666b54a41dc2aa41b660dfd0705835f41a1a0d69045682fa4136a0c190f778f73c1bda0c35074487f341a8266ed35888933c7ba6085d3ae15b76e14ba5edb06b18bf8418c617a3041b8307c1bee49db856d87b6c1d16178b05ad85cac82b55edbad6d99b6c13aa083706fb9116acdb71ffd15db8ecfc1b655adb8ffe8ed84183e0b5b0bad87d6c11b609d507458362c2f161f8b056d82cec2d760e3b04d99a36e3f261793386dc250c422150db840082294194a08a1067c57d6e3f264cf10bc953d6e15520db3059a85cd4161e595abdadc246c3e360e8b06258336c72f5535b8ffe833943eca1f1f062f8e0b415060de3071c882a2cab7214906955156e5d6a17c32e8c5656e3f5208732094837bae2b709d512ef5456e3fba17bd0bfe5056e2ffa6c3905fe5796e94b6279cb72dc399412ca0aeebb2dc5cf4f259565b86ce8b1f4a8b5465b840082aa42f220851109a5296e1a56172b045583a2c2f160c4b041d87b6c10f64f9aba2dc2cf44c3d545ba22d82f749839445b86ce99fcaf0b7173d2306832a4dfea3f1105835416e15520d0d04da9e5b41ad15f9b8fc08242414514f9b86ce9166c5185579b9adc8fcd2cf370e853e6587c92f7370ea906438fe12d7370801061c8321458e609850fc085d04168273cb04e287b941cf20b44b2cdc2b94b999459bb98687e4af337261d0f6a904541bb62f4d1dde5466eb596769ab0cdc3aa419e20e0704bd8321c460e3a2ebb4dc37a410620c7d0fb887c641d62098904a052a6ee8560e59049e965ac8936096506b282a4cbc566fd506088b87c1295449b852e837541ac617ef2d8d97c6c1d163401043e9f0ac2ff95f1b86d98292c16b60c110bfe82ff4dfaa0c0b1a0156c6e15525ceb1a00835a41d160b2b045582b2c10560a1b048d8316c16b6083b065d8362c189617fd05fe8232c3f96081b04ad821ec177a5deb350d9686c1a1a0bb505f182b4414395a1ba93c836cad4370db31b03836cc1a1a1eb53f5c825cc193e1ff3060582394cdea0b93045687d4c142a1fe50f7187fb410520b9507389f2342f120a79049882c94148a08c70663825ec16f60dc72dba8209c2dce1f4505168d9743eb95deb8fc682a34106a17d50b6f828fc18020db305d988b3c1a1a097305f987fcc181666f505c9822b43ea60a150ff287b8c3fda082905ca9cdd41ce21789053c833b412620a2d307a573ae155270eb0bfe82ff41c320db31b6183a2c12360d0d07058c0bae1d70aa905ad85d6c3eb60cdb07458362c2f160c4b0be5836ec14b60b3b051585aec3e367d6b0414820642fd20c1cbeb5c36cc1292656b04b982b4caad71fd30559595ae136a0d0d06ba94e42b2d70aa9044c826a4bc560a5d06d997aac16b6175b0fad8236c19b60e8b06c585e2c3f160c4b075585eac3fd60dbb05e58386c16760a2b0b5d87b2c1c761f1b06ea906acc5020be10bf7825cc5b7a1f75068699eac106a17d50b6f828fc3f121fd33b5c59eae155275ab064c87e241ce20a3f31d582f94c4f163ab86d982ed415a61ec5337a85fcc172575ab841482e6416120b3105f287ad42fca3a03047c83654aa4a0a3ea0d5c358cf85617eeaf55c2aa42ffa0bfd05de836641afa0999054c822b41ac60ea90401836cc2fde36c307458292c15960dcb04158246c10760cbb06ea83434d64208290b5a8304418120b0904b9839c4142a1eb50bf287fb417760b51337a8327cad72) (ReplayFast.packedGroup 6 0x60d0ad7bc7ff4106a17d5065792fd41d5d62f7860083aa43ffa7e77052082fc42fe21ff1040487c3c1a9e0bf70ffb8303c6c066f77041a85f541c1e4bf506875bdde3ffa0db322bb8383c11a60a830be9820cc12e60d0f06dd823d4127a0e8b052a82d6c154e17fd04bd82ef415ce0b5ca2bbc923c197208a70653825ec16f60817066389c446bd97e778554836cca26e0def041b837dc3fde091f061b8287c15de16ef2c3b83984499e6fd50bf9825cc1b76087b07458312c10560b5b35908b4dab0ef1ffd040196cdc13de08f5239b90cdc3dde721705418390c836e085d05d8976dc72ba3f350703825ec1c4e0817052187fe416260864aedbc200c150e0e8704c382dec3ef60cfb0fb38285c16ce0a4304f6832b416260c9ca0dbc3004105a0c5d061898adc72ba0c870743825ec3ef609fb070385dec11e20ab1205b58ade180208031c5a932cc1c0e090704bd82dec1cf60e2705538205c1bf60a430ffc82554be6e40b784a082e249b755f3786008200c15620861043285c8c11d94737a19b82f543ddd5b378ffe836cc3fa6083305418250cb22d43378ffe836cc11a60a830be9825cc1b76093d074582d6c2ffa0ded1a0182264de495137875487ff4176671d70b5e826f412ee1f8f06df85dfc3ffe0d9f0baf82644f86e08350bea82f7c97ea0b3ebe1bc7ff41b664bd705ef8234c150617d30419825cc167e0dbb0bdd823d415f2093d074585e2c526609eb04bd87b94118e0ae70fc282d7410720c091f6c52f5e18020cb90bda9da5c11ea0af90fc28231c198e097b05bd839ec154e0ca704aa82a5417127b70b8ebc200c176640d70ba987ddc2f3e08df04c89f35c3fbe0835065c85ed4112a08a70653825ec16f60c87048390c52f9af1ffd046982a0c10661f3f0bea823d415f20c55055383a9c12f60b7b070382a1c862940d7860087ff410060db33c2b87d34159a17b7065f82a7c12be230320ab87b7c11a60a830be9820cc12e60e3f06dd85f5411ea0af9049e83a2c52660b5b04bd85ff415ce0bbd04ae5055e106a0cb90bda9c95c7e6a395d064383a1c12f61f7b04638229c2e4e5456b92bc381c120e0d0704bd82dec3ef60b27065382b1ca8af08950fc282be41bc97857a2f397f9c982e09913ab39e65cd72e0d1f049e82174865a2711040b8245c12f616fb070382becb9956b978ffe9765c163e08d30541820cccf4e171eaecbcfcd47eee29810fb185d8c170a23b8a2cbd90e4882d799785f29b25c196e1f1f062f832e42f6a71a714c09da5ce22e1f6327ad5da5e18020803101787e146da60ca30b7c89c445202081704a0825ec171208a715805b25e3ffa721705418390c12864717378b823d4c12e65170f5c95e6c5f016097865c85ed4e34e2981388b5bc5e1d520d1f065c8a60410ba5ef4a38bc200c9a2e0d1f065c85ed4405e29810fc28d7b419462901042e931329a2f45170b8f832e4ca2f29811f9a5145e1b661fd32c8bc25cc1b760e8b2eb35c45e11ea0af90fc28231c198e0ac704bd82dec3ef60e7b07138205c104e0d9706d39c9241c9972178ffe8300c2fa60db30569825cc65560d3aa60bc20d42faa681704c89405a882f1ffd066f92fd4107d68178ffe87e7c97ea085ea80bc24f47e6a432d1f888381abfcf0c010754829441ca20951071b834dc1322177107038241c12f60b7b07138205c104e27111a7185c34151a0da506c2820928bcf0c01075487ff41b66088d04c685e34d6ce0a510728825442d6e0e37069b82644a1ce44e705f28234c150617d30419825cc116e0dbb057c83a2c5266083b04bd8264c3f8e7d70a273c8c3c2e6e2711065c8205c6f760824a873c7ff410260c230fd282a0c124e08d305bd88c3c182e2710a3b3c7c7c13225b67b7528e572d6cf09913ab38e572e6cf09730bf987fcc132627ed05fe5759e16b6083b26b3c8c8c13257567864383a1cdd4a097b0fbd9ca941a3d69678554836cc3e7a08bd055e839dc109e0d6f05df82dfc17fe0b5f04cf8307c76c209910bad87d6c1b16178b052d82cec2d760eb304d982f4c88ce6ea51cae9c19a88cf1ffd041a85f541bbe4bf5069f5c19e3ffa7fa704a185d0c10397fa78ffe82a0c15a6083305f2834fccf4f08f5057c95e6c52655ba78f66821b2d74f0adb06ed83a2c1896084b356c50e9e3ffa16bb0f5d85e2c3f160a3b073587e4c2f260e8504f18a81ad34f0b3d3d918bb4ae34f27ff107b5469e19721f84b0d3c2ecc1cae6d74bf53dec8c4e2229f91ee953a9e3e5a086cbb53c9c4458a556a786758256c3fb630770f928244ad54f0c010401825343e9a08cd05668310c1b6e0a8f0fd7833fc1306178306ce9c09c18ca0a65073282594121a080d05068257c153e1fef051a823641a7a532705d18318c2f462fe104b18ce4c93b55327844982ec4e84e72b30bb88fcd416a20e7f061e9309c12f60b07046382b9c3e2e08a906548238c19920c090744839141c7e1edf041c9b09c3ea6095d05de85ff43eb654150bc58bfdc6b0616bb041993792d84f2b0704d95309e190e7f46ba13c7f442ee20e070683825ec3ef60c870f8397c1ae04f0d3d2fe382164c8a609632f2d57f1efb8e0ba306b18258c3fde0e7f051a833b42f4e0c6704bd833ec190e08871ee997c1afb8f0ded075482eccd09a630d25839b41cf50e0e7f0b82828d4f88e6f4704bd8321c164e09e7052b97c1c2e0e1f07044382dec3ef60cfb0b7387e5c1b4e0c6706769fd1c11120d5d0bae82ef414fa171906fe833cc1ba6097d0b6e9e42c1a161f0b06f2839342f0a4c52bfa3c3aa4460e7686b7a3c2aa4160e0ae72f83822a419522cb5054385e241d120e3f05bd87b7c11aa0de7042b9aa1c17e60d750fe9824cc2dba097d06fe82ef410fa095d0fa9832cc197616bb074585e2c1a560eab0bd587fac18f60b1b051d835a43f2a5271282d94ed41a6208f8be23c22347ba61759064382a1c1d0e097b05bd87dec15ce17e707538379c10ae172724c3825f42efa0dfd05de8357412ba0e29074487d4c13ba1edf04f282f4c1266))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97305f98302c19e609931f6187b8c15060df30be185b0cf9bd713f8bc487e543e6e0af90f648e20c3f096e3fa21f85be4947e097b1e8182f443fa25f1d057a921c2947f0c01073d8311c1cce176704a0827b417a20e9d0bb89fb44134a1f98a21fc7e14118e324304bd8bd8a907f1ffd06d985e343f1a170d0546820d42faa2ad3059b87cdc83be1f530469825cc15060bf306058264c17621ee30bf69869c10da0b7b0b9682c8c3ff609070fca85dc42f120bd10fe897c742df20a60a0efc7ff41b66097306058264c7d8617ed054193c9410da096d059185c541b921f94a96fd5d7cc5bf54df328f826caf9bf080304498cd8c1486223504715537eabde0b5b0bad8236c1d160d8b0fc582b6c16760e3b2f7787ff41b660973056985fcc6121575f8ffe836cc1b760bbb0bdd83a2c1b16178b05ad820ec1a760cbb0fed87b6c17fa1ff33caf8300c12263ec2bcafd007c3ff9595f840082aa43ffa699f0f78827c41be20c690fc7824043e020d8f040798c3c10520a35046c9ce7c8f3e09b3342f836ec2f760e8b0bc58292c13361edb0ff0839b412da09230ba182a0ad0bf0db3202f83a2c16b6605faa4782ff280bf1feb056d97bbc141e0cb91fac829e415f229d2a3cfc32ec2d760e8b0bc5836ecebdd739f8759832ec15760e8b06c587fac2fd61795048782be47eb20839065c83854141d699fa8cf82ffcc23e09fea8cfc7ff41b66711f057f85bfc1abe791f05e99527c853e0e8b056d836ecca3e09b3390b82a0c12867366a14fc7ff416b6083b069d832ecefde09b2aa4fc3aa41b660be52e8f836ec1d160b5b065d85ff417fa09b30ff98234c6a760833049f85f5411ea0af9399c8d00c4986732914998226412f60de907038c38aba3f0db3328f826ccbdde548f17fb5947e2d76178b3af75e47e1d66591f865d85aec923f0e8b3f375c47eb6de76ef308fd087c1d160a8b0b7582a6c15b60dbb230f9987e82de0eb2a30fdd7bc2f160d9b0b5d826cc8ede5eef0b7291fba843f1ffd06d982d6c10760d3b065d82ff41d6609b30ff9825cc2f76178b0f6d93fbc11a6401f85418844412463e7304c953fbe3ffa77efb90b82b4c12864d66a3f7c20043ffa65ef3af785e2c1b3616bb04d99c85c1506174304369560412d975ef8fad957bee91e0bfcb2f7c2aa4bdde09b3055d85aec1b16178b0bf58dd2c3eb644b9068a57bbe3ffa0db3046994452eddf1f3d05af8ed8416b61f5b074585e2c15160d9b0b5d83acc13661f5323b787f3c11b260ef069f82be47eb20cb90b5c88ee41bbe17c3046997492c1df0e9504199749411a60d3d06ef8cd2c2f6a0e8935b851dbefe027b6fb50099e32b6df0801051a820d42faa466f074582a2c1a560dbb38b79fc0414520c2934b7834fc1bbe084937575a5bee0ca766537ea5c5be3f9e3c033b37905be2d767e6f8bc587d6c2ffa36c305fe5d9be1b660eb30fe9825ca8cdf0db305ad832ec76c20bfd0759826cc3fe609730bdd821ec2f160c4b05c5822ace14a3c030567820cc11a6353aa437c2aa41b660969059a85cd4196e0b0f06df87efc3f5208730f5f8317c955e0a35041a85f543d9e0cdf041f93abca35e0e8b06d5832ec1d6609b3220b85b6c1bb60d8b06258206c10966ccea8d7c200415161feb3f809833cbf356eaf848487e029d5f082b049583a2c18960adb04dd83acc882e09b2a557c7ff4604a098d046c8e5743d9e0c870743825ec3ef608c7045385c9ca45e0e9506f292cbc10560e2b049583a2c3f160c4b054582b6c173609bb3e7899e341d66096d04918aeca965f0801271783a2c1b560beb04cd832ec1d6609b30fa98923c19be4597046985b6c1bb64f2506c58312c1c2a081b042582424c19e1f80a717c200415161feb3e789833c14521f81060482424696e0cdea917c20fc15f251a7321c5f0be15520db30fd693d3c15b616db0f6d8376c1d160d8b0bc58312c10560dab05ad832ec3f56081b0bdd8212c76c20bfd0759826cc12fa0bd30ff9825cc1c6a0b350b9a832dc2d6e0b0f0f8782ebc197e0dbf0fdf87ea41bde1f1f062f82644d99e75672db39563cce5236d327ad8e58c118e083f04bd820cc1cf609e72e65824f445a6658f06ee87b3c2f1260cf12295b33e10020a35041a85f543d9e0cdf041f8234cc19e1f8104849583c7db160cf84008212418520b2106ca5bd3e99661f6ca7a7da59cc41e0cbb055d85aec13760e8b06c585e2c18960a8b0bd587fac1cb60dbb05d585fac3eb6092b0bfe82ff4a29e764f34a7c2f5c2dee0baf1b615453e1cc224cf0748888ec13220def041b93052ec9f7a4f06f79993e106e0df71b615e93e18020aa906d99923c941e518f059a85cd4196e16b70f87832fc1b7e1fbf0fd487c7c18be47673ab39563cce524f5b1b698e58c107e08c70f63825ec2df60e7b0bfd8299c989a658f049e833b44c260a2d0be1825041c420ab10530823e42f120d94aac7c29e45869658f84d683ab41ada3cd91b698e20c13622012a8c7dfa3c1b6e0a8f1b615fa3e9d1e0a370bfb8db0a9d1f668f05bb8393c6d85668fb54785b5cc61e173d32fd5aa3ef91e5fe71b6182b5c14ee5d97049b5f23e6d860b91056b829dcb6cd748f86d99523e3fe60972b247c5e34146a08350bea98c3c941e660f26879fc3c1b6e36c2bf87d5c3cbfce36c3049b99c3c146d570f85bb8db0ace1f0ad7053b8fcd41c0e093d04bd8205c4e227ba4b187c200415521ef104f8820a411ed4d0f840082aa43ffa0db3059a832dc161e0cdf041f87b3c172a1795042487e0411f20909060183854ac1f2df305145983e15520db30ff994e443f520b7ca507c38d4156e170f1b615883e1d521ffd05d983acc13660bd30fa9937dc116a0cb50bd785afc18fe0bef052f8227c132277f7041a85f5415be4bf5061f5dfde3ffa4577056f8234c15060833061f82be418aa0aa70753825ec16f608c7060b9da9a9bef0c01040198bdc1bb20bd90bec87f5c13ee0b6f0597824bc3e5e09912d7b97bde3f0a6ef784638331c12f60b7b3dcd8209c10ea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf21971ba3c861002394105f182b44f1da083b0460a8c838e43bb210472b2c84119dbb21c190b2c84119e0d4523f9bc48396432e3704008e50415a2281d041d87d0546430e8b056d8c5f30643ce216e90a9084119ddd218449bc4841d160adb06dd93e341c761f8b0b8d834342daa08d5056785b3c197217b50fc282be4425e1f450f6987f8c1849f121848d820ec1a1a1f930b6a823543dc60acf0b67832e42f6a1f85061282be43e89ce218fce8c5fb1c4309c938789fa9b6c43655b13ce7588611126580cb10c2aa41b660e35049a834d42d6e09af05d7822fc2f7e1fbf06cea5085844282212fd49c2643d9e0b3d3f5370887784282218f5fbf086187ad420de10c2b94e1321ecf06c882cf5984308ad3ba6630863ffa0a5d386d826cba8430963421065086146ae421b84c87b3b48430ad1109a71086131ec6c0c210c20041552b78106aa828341c1a0df50ffabdf042f220c510534839a414ba16d568208f75c18760a3b4c208362c2f160b3b0b5d82b4c1165f7c1840082aa5fb820869063487c043ffa3dd72e83820ec18760a3b07458362c2f160a9b059d8366c2d7698410b6a822cc15a60c0347c07f7063ffa98c154e08ed84ba4a0b5b0bad87d6c11b60e8b06c585e2c3f160adb059d8366c2d760e3b0bc98288cb74e2110d4e0c2aa41b66eac14360838d4166a17350b5b87c3c175e0cbf06df87efc3f5208736760a5b04cd49cec186f79d2243d9ea6c12d40a5b061516688104c569b0611b28080e360f9104179d86c19eeb98c3410762e237da082ff3d583cac13186ae30395830aa90ffe836cc3f5208734e6087e4c2f26b4c1133783a2c13360b5b1df96730610760e3b074587e2c1cb608db1b626d30617fa0b5b0fad83a2c2f160adb06cd886dc1505b8c18bfeabd0417f998c18ffe8300d1e8272111db085ff417fa0aa90ffe836cd5e821fa904398a0bc3f260d4304b68afcc1335af419b6183a2cba218f4186d98398576820e3505df8f75cc61a3c2315918bc8bf6830e8b1b616ed0615520db354a08378c3f26083b071d83a2c3f160a8b046d99a94fe023b610bfe82ff58a8236c3059a85cd42d6e1f0f05d7836fc3f7e1fa90439837bc15ca7cf0e2a0c300410061f4d06218263c197e178360206a5061802080340a087d341886098f065f82dfc2f06578d6020605066646083b071d83a2c3f160a8b046d99a9476c217fd05fe8db0c2d6e1f0f05d7836fc15520db3059a85cd43f7e1fa9043987c7c1bde08e53e786c9061802080306ec82f642fb21fd704fb82dbc165e1f2f054897bdbd88308c70b63825ec19f60c87044397c1ba8837dcb14548db4bc88317b70bbf9edfc3fdd84419ff09f72bf083247b37836e10612e66b650bfe661061b66083b071d83a2c3f160dbb046d9817ba08309e304e68c09bc0831ffd6340836cb80830c01040182334159a17b70bbf833fc1306702705e763e063e5a09cd04366de0610020aa9052eab805b3020a69073485c05a7020eb3065d85aec1d16178b056d836ec14764f8ce9c0c7ff41b66e581041d830ec14760e8b06c585e2c15360adb06dd82cec1b3616bb04d997bbd85020972f2c0c7ff41b6617930bf98308c6646353aecc0c7ff50e020eb304d9bfc05430266db13298246c1a36b7010b8d6860610020aa90ffe836cc10b20c59072c825642fea0c0d5e40821a43e02fa810fc985e4c1286c6818bf98308c6a75fa818ffe820ec18760a3b07458362c2f160a9b056d836ec16760d9b2f7794e45850317d3056985d0c9d4dbc818554836ccbcb60e35059a85cd42d6e1f0f05d7832fc1b7e1fbf043987b3d01020def4440820ec14760e8b0bc582a2ca14988818ffe87e4c2f260943061182a0ce5b2377b35d36020615cafe00ff80c2aa43ffa0db3045e832f413fa0b5b0bad8236d6e030e8b06c587e2c15b60b3b071d9a36b0e030aa906d9832ec2d761ebb074585e2c3f160a8b056d836ec16361f5b051d839ac17361f930bc9a780410b20c59072c825642fea0c0d4a80822f4197a09fcca80c2aa41b66730d071a82cd42e6a16b7058787c3c175e0cbf06df87efc10e61ecf4080837bc631e0a352fad8c0930203377b2e507f8062e0a318f051a8c0933c0326531db099b6b5c030c6505328399412ca0d65048682fd4101a0a0d3e17921fd1402e2010b7882b5c3e1e084f3fdf82e3b14030b910b6b85adc1cee7fbf043b78806ddfee401063b85e3c1ade0b7f04cf8307c76c20aff3bdf82d6c15220e8b0fe782a2cfffde4018554836ccc7fe0cb7058782ebc197e1fa9043987afc1bde1f1f24378c63c1cc277ff074582a2c1cb636c53fffc7d6c2f160a2b06cd91dbaefff1ffd04158266c19760e6d04b6826cc12461743124e91dbac7ff7eff040f87edc14de0e7f06c783a7cc5be77bf06dd821ec1cc2320324ffc3a2c1896082b05ad822ac91497effb16f8caac843d6eff8759832ec157616bb0f5d826ec1d160d8b0bc587e2c18960a8b0be5834ac3fd60adb06dd82f2c175617eb0fad828ec1a960b9b04958ed842ffa0bfd3fbf9a53cb6fd7f7f86db82a3c197e177f073f87fbce14a0bcf3dbfc2a44d54d5b7fb6bf832dc161e1ebf06f787c7c90de318f07309edbadaff664f32bf87edc1b1e791eb2bfc200415521ffd293f82a041c02170106d485ea4146e4dbf11478398418520a29073682c24129241df04698205415060b2312ec549fe10020aa906d9825cc181609931b6185fb43de209f1048087c0412da08290ff0521fe1c6a0ab70b8782efc137e7fbfa10f83a2c1b7662df330f5defe90de4dbf2caf820ac1456092b074585e2c18960dbb0fad826ec76c20eb32a6f826ca9b7f0aa90ffe836cc1cd20a7705bb87edc126e52df0759832ec157616bb0f5d83a2c1b16178b0fc587fac15b60dbb05d585fac3eb60a3b05cd85ff417fa0bbd04be920fc9e7e09730605837b413263ec305d887b8c2fda0a83043685f0c2e5a0b233e6f85ae4e27e6e3ea79fc2934131a395d06438361c50c6097b0b7d82d5c1aae1ffd0401836cc1766) (ReplayFast.packedGroup 6 0x75bb074582fb42fda1fed056d836ec18f63926f168c28d580220c01040182ecc1aa60b537cb0822b51c221f6d05169a7441282097b046482c1c13ba334b06f38e74c7ba5b8d1b55382f3bb1a3a0d133f966346129a1f7f06e7828d42e7af96137fa99605ac4217593c2d683462f460c637ba8a6b83fea30e3d06eabed44174617a30631bdd4562a253f4fba8c20043ffa094d06a685d343efe0b010640a5543f6a30aa90ffe9116cf6b60e030581b35442ffa0bfd1cbd885ec1d1634030415834ec19760d99054c826cc1a1a0829050a82b4b9aa308db317a87e2d11220e3b0bc96554617464a9af2a8c34ac2e5608ab074585e2c1896083b065d87b6c10f68210e4a8c246c1636e1510b8d6c54616b61f5b046db85461d16178b0fc582b6c1b7616bb071da08433ca3e2517d287b9461c1a279d069585cac11560e8b0bc58312c10760cbb0f6d821ed6f21fa51852eae14374a308010ffea18441a9a0b4d058083204c06a4bcb04cd9247c1b35e2518ffe836cc3e06088304298314c14a60e530639829cc1aee0a4f047f8340c2f661eff05ce8258c187a62215b10822cb70a3f8916948aea4555228d9171c8836cd2f220e0d13ce834ac2e5608ab074585e2c1896083b065d87b6c10f60eb35bc882e74417a1792dbc8c31bc14fe8210cbc8f1e4418de0a7f222d71e46173abd11040087ff415b216d90f6c87ebc2e068b91d9c883555d121b391f448837555e220b4ef1c8d1ce4431e2fe1056d87b6c1d16178b05ad85cac4f3a0d9d75706364617ba0d9d754882e8c8e721ffd061e838f4166617a3063187ccc18de09ff073f85f3c15060a35470882b6c2db61edb4648a12441d160d8b0bc58357c1d3e091b053d85cac2f76279d06d9825cc48ba17750485834341afa0db519906ea461cde097f430882bfbd523ca915548c32fd2c41ca91f148830f418de0a7f2f2d74a4610020d81518878a46187a0e3d0637827fc1cfe0a7f0be7828d5b12284916f0883a7b1923d96119a58f74c190e0e8704bd87dec118ef010c248c2395f421f891840083a052621d891861e831bdfa21e891f848a22447aee1792c448f14441b65f0918554836cc8dea62f50bfe82ff410fa217b3046835a412e6179305bab2c435e230db306fa87fd411aa16d51a5482abc115e0d2f0472832e5162262f519e882ff41c2609736588c848cad4d8b118b9782be43f0a0d3d20c664c46130286110fdb68c4610020b814188e18441b1dfd11853fa24437a230db311bb829fdda23603504cd8366c1d16178b06dd87d6c147609732d8682ff38a23d911060585fcc583a0bfcec88ce48c1b65991186ba87f4c4369a91186d98d00d70818911b878a7843e2230a4b04a58352c1d16178b0fc582b6c1b760a3b5f08c7aed0421de11e790b15833c230d9d1901829c411b248b2c708c39ec2ef6097b0fbd82c1c1d0e3dd319a57184679aeafe0c308c2e75f841fa1197318f74cbe0e314b422082c1b54230c01075496c441862386325c6837a415122a7ed108c7eb41b3ac010c108c7ff41b664de517f0826cc12e617d30bf982a0c12860d92da08c20ac12560e8b062582b6c1b7609bb17f0923c4bdde0eb2cc08c351c118e0a4506228239418f1f011850b882cb602308671e3f87dec3eb20d073c65700472cc2b16106f6aeb8417ba89e104c8aa7835fc308010554836cd47c20b930fc98bf8418c60adb0f6d8376d4bc20e8b0bc58312c18160acb05ad85cac10960dfd18678b74c10fa321cd1f0c278d7bc2a5e117f0ad7837bc30adb0f6d83a2c2f160acb0b95835c43fda3336daf0c36ccc61a28b71bab85e4b4bc30db304b98d4ec1b7617a30745b0e8415964086d4f0c38f415ca764cc4f0c364415cab360d8f0c7e4c10760c3b049d83a2c1b160c4b075585e6c1b760a5b04e587bb4e876080105548f35c3f020d210490839c419a20d6920e59e5b375c3dce16970a6b8765c2eae197f08318c2f461edb1d809056b65c33d2505ad74b8610020aa90f78b6d850ec208f70b9e82b959841dce1b186b0e84d61a17fd05fe821f4af1ae4e1222d85cf411ede4e1840082aa4da0e8f610f78824043e02db61047bb4d84cdb63177046a85b541476093b04878283c2f160c4b23528252c139608e5050885fdc15a20d70c7b0c2aa41ad2608d16de826643f260e8b0ff68a7f30ec30dd5063185e8c53eddb6187308f94dd6c30dd5071e828a4cdb63d2504156cd86a056d36186008200c109a3dd3064382a1c1d0e7c0926a6825ec16f61f7b046387d1c2ef60a1710598291418c209a3058271586d6f65dbb28257e5862f4e2e07230676586160e088704bd833ec1cf608170b63882cb62c30aa9042c8316414b20e5904c8bd9855cc20d690b9585e2c3db62fe0d730c23dc15ca0b3d35fa7d986bcb608f705729c0ab2cc30ba30fb185d8c4e225fa9040b8305c142e091704bd82dec3ef616fb04fd8231c3f8e08a70bd38265c16ae09270fb383a1c178e0d6704ab82bed1c42d461072c823dcbcb5d461f23095e3411ede461abc6824f4d6f667f30feeae68413ea0df50554837b4d09a630d04f6822b51b428f2161d0abe841d160adb06dd93e3483960d69043e9d6eb5f430db305658372c1b560beb041d834ec19761f930bc98278c1416245d70208b7cc12e60cb305dd82b4c1b1608cb3a46838545d5e0995354370e861a56172b045583a2c2f160c4b041d87b6c10f64f8cc6d0ca2dc79ae338b06fe85e4c12fa081336dd83a7412620970dcd0f1c842d6a1ff567908233c11ca0ded342698c3413da08ad5a5083a2c1596083b065d87e4c2f261ee304f18204c48bae0410667832cc3ea6faa104b88a2dc1262218306fe7ea861002f2a1073882d4416820d250fc08388479b1f2a184008300417660931049083a743f02097d0bbe835041bfa0cf304a082ef42df20df306468219369430801069582b6c1b764f8d049d8f35c189609cb4450839c4c1660921046087e0311430801060082aa41d520b51060c82d041ad21f81044c838841bd209411e6c828b44f71)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f1056b87bdc3e1e0e8f04278253c1a9e9f89430882e3b3f13a78905ee838f419ee0a350f9482c1c12f608171388971334f13eb8963c4c29750f130d9d4d70ab804cfe5db89b3f9ac545d5c1eb89870682435caa2279cc5c4f5ec418ca0a65073283594121a0bf50406828341b3aea7142c4825341b6e0a8f0fd7832fc16feb8d1071e829755c0209635068839fb0b13abf10fd6af22417ba0e3d50c4bc6242f3ef7b104677c6270312178d046c8e574145e6ea4d0c4c237def620ccec0c4c200cf74a1f630bb182ec59d12fc89052173a2610060bb3067e8254c16a60b730517828d51c22334b058385c1c3e0e097b05bd87dec190e17870b7387f9c1a0eaa111871931341cfa0b6d04ae7f226af360816de44c20043ffac08906a685d34190609b70647822fc12fe1f7f0580832041c060b03064f8397d2aa2a8897d848373b5113a0090bea828fcb23e0eb33b3787f4c1b76522b5488702275e120e6f1db082d6c1d160adb17f0a2dc35e1308014d84a74241b020e4f0bfb8203c14baae0143b0823ddf6130a35046c85cf58a119b09840082aa41d02179106288380414baae01063183a4c5fc20adb07458226c18b61fcd050e674277c128d090fb787efd37e18d09ec84a6fc41a5e172f05a7828d411b269a6e284c8264632236d312288d14bb2130aa906d982cd42e6a09af0fd48317c3e3e1ecf051a82364ab1e6729052285cf44131be098554836cc1392f009059a826bc3f7e0c5f0f8f829755c020ba30bd18318c5fc20adb0b6d8376c1d160d8b0625820ac1b560beb05ad87eac1036084b05fe825f5581208350bea8337c9a1e0d332e1c6b0269eb647673ab38e58c6da6083f04639833c12f608f9073d8279c1b2a0b952626824f42f120bd332c783773e013c0094df887dbc1a5e172f5004d6d9cbb2dc0098beaa6fc410021ffd0b6c827641a02088105578b1fd77e20e8b0525820ac16b60c1105fe9ac84f32a50f0ddf8c34ac3fd636b2cdf8c297541a2ae00d5f8fe245a522ba915f78828d4106a17d540f8ab3c543e2f5f10be7831bc13fe0e9f04efad04535c20a5d28cf7d7c610021ffd06d9a184412c60ad90b6c82764169e0aaf4c88825cc1b760bbb043d83a2c1b160c4b05f58206c11565a74d0f8c30f41c7a17cec0f8c29fc187afcf0df78e2bc417ba0c3d071e85f3c13fe0d5f074f82364fb4a8e1119a582c1c2e0e1f0704bd82dec3ef60c870bc38341d5422f840c578ff3c525e21fbf79b8bb3c325e3d4f1417887dbd0c2209fec178f75c5d9e1fcf1845f829fc8e72d571301a7b3c719e2acf184d7a18443d7d8cf1ea7882d3d0c2217ceea78c7ff596e2170306378258cb23e0eb35bb882d6c2eb61f5b046d83a2c1b16178b0fc587d2c2f960d2b075587fac15360dbb063d85fac1676094b05358366c1c7654152cba6ddc62ffa0bfd2af78db0c177688914c2083a2c1b166fd504c983a6ceb023e72e5b8e6b8516e30a5d57007cdc61392dd710554836cc166a173504d7822fc3f5208735360775c610021ffd4cb883534169a0a7f239c821b5aae3099b06cd82e6c1d16178b0fc5836ec3d7675ef0759665c611b2b17105d18258c1abe7da5074f6c5c614ba08010ffeab80415b209d9068082204120617030637a99c416b61f5b074585e2c1536094b06cd87f84b101a6718bfe82ff410fa36c307458372c1a123ed8f538c7ff41b661f0304418214c18a60a530729831cc14e60d770527823fc14061f5f05cfa7ec415660cbb055d85aec13760e8b06c585e2c18960a8b069587fac175617eb0fad824acb8720bfd0bef820d41972dfb10f7f9c294185e08d91fac829e415f23472efd8d6d9cca2d9fb185ee830f41c7a1eff0617bdec6fd4e0a3559b075ec63ffa0db34f2887eb5fd621f0304418214c18a60a530729831cc14e60d770527823fc1a0617b306cebf6c4146a0ae54a187f6c6185e0e59071e8375462e66a81055982e8c197616bb260a83a2c2f160a8b069587fac3eb62ebd0bfea46c41552087d06b482a6456966b55150f85cfb23630aa90bea85cfc814a233306b47fac6100283314358a9ac51d62098106ceaeac31d6308015548b04c417020e4f6d98a88434d630dd7057bb04c30d630db70547b04c3756308010554b1cc42f221f9104288314414d20b77070085c0505620a350b9eb4cc305631ed7072c838f41baa578d58a8b2545e2220ba30bd18318c5fc20bfd2d9282b6c2db61edb060883a2c1b16178b0572bad8411360c5b065d833ac2f76cf31052e87f34127a0a1d1a9d82f8c43460a37049b96d9cf749cf31841a85f54166e1f372d0d83434142a556b1a9d71cc75522c1310727b0045b6630d55051a820d411ee0a0f072c838f56822630ee998e8cc55522c331609868cc616ee41fae198c393d802183318554836cc117a0cbd0737825fc16fe0bff06ceb94c417ba0e3d30fd87f3bca6309fd05ad85d6c3eb608db07458362c2f161f8b056d82cec2d760e3b17f087e4c2f260a5d04f1884438263aa915a188216418b20e5904ac85fd4181a279d069582cac2e5608ab07458362c2f160c4b0bb5820ec11960ceb0f6d821ec1b3a08010ffea30c5e86216d90f6c87ebc3ede088105a788fdc1a5e1731051a82b943e4a5d970b97630c610ba98d0fa18cbf849f19b43186ce82175f06194318b9ea10c3c8630dd57fa8b3544a2b58431bf53acd83f06308010ffe82975afa20ad90b6c87b643f5e1f6f0b81bbf4517220ba3049e9bfd42f4e097b064382b9472ba432cf7e8c2f741c7a0b4f3f53828d5f2c26ff4ebe8c37b5fea298d16c6882f7571a2b3d105d1b2f44146a08ad7cb082bb397a30a2f600882e34ec99b3d1855487ff41b66630d3426b0e84da0ec61158f08278dc5a20a2f60088355478069ad10bc989175c0829ed10609835d418160a8306fe82b6c2db6087d0ff683a2c1b160d6905658246c13561fab040d950ec1ce20d0d047c832644ff99ed1840082aa41b6609733543836ec17760d2107458362c3f020acb0fe582d0414920c99073866b461076) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb30bf9825cc1b7649ff043d6786774320db2f70cc5c15b432bf69530cb98652c323202eb0cc297446ed961986eab6e23cc331fad430869867f4321fad35e5ae943f4330991053f6e866d796ed10ed0cc28357ed2c78904c8a07c3943308010ffe85e0419b20ad90b6c87b642fae0af706d785c0d183209650717a9065efd20e61440c63067b032a4190717bdfa41cc20d63307869067efd2f819071e82d3bf0330d91061e831bbb0339fe97bf48f23cf6720dd57448620661b660a6505068f23c982a7b3934789bf542fe6d910fff4c2e7418dedfe984c8bdfa33fd3096506ce8275449ddcfe98b959b0346739f7e9875482ecd7ed21f3d0b5e87af4137a0a770fc78313c12de0dbf06bf85dfc2ffe1fff44f4aa7a4143e093d53c4838f4105e0a355af48319414ca0e650baf8367c11b255cb1388b51036bd3f1e97b74823542daa2711059f82f7c102e0cc90744825ec160e1f28d4f4c25941ac6f0e8c4f4e18442dfdf1e9ea7482e8c1ac62fe104b18287c3db616ff0bc585cac4f3a093d052ebdba4105e0e3d43c47dba6146a08ad4374825ecb7160a2d7274833b30dd3080305838231c2f4e0ced0616828b545d20a435674a6044148a0e890426832a345d30c01060b8245c16f616fb06f382bec47661edcd674c300410060bf907518ec0c1281d4e9cc74a43a561d1e4e98bd387e9c12f60b7b2dc585b9c15120d5ccc74c2f75d71266db05ce824f42dfdf0e9e874ac3a7d712445ae874c2f7521d30e3d061e85bfc14e20d9d2f2d9fb2b7ed30aa906d9b6125d2d208bd065e82af41ce60c770bc78213c1cde097f05bf837fc17fe0c1f5d48825941ac609d506ceacda526d21fced9b4c39641c7a6ddac9b4c23652ad20c3506efb55a417bab8a906ceab5a4d9f6099ed6b4ce50418720be33e9985b44434dd56986ceb94c32ad30b3d5c54be5851c22085d3c4a822b52a920a2d0fb67a5a615520db36cd4824d41a6a0b350b9a832dc161e1f0f04d7822fc197e17bf0fdf82ea43f52087306f7ab3c412ca0d6304ea87eb4bf321ecf59d482365e7520d9d0b9e82175b0d20adb0b6d8376c1d160d8b0625821ac107608cb067587f6c109639410bc987c7c19cad4690fea830d4107e93a9066f751a6100225ed1e9e85f0dfa92091306a08e62ccf35d8698ffe94d6d7f5225ed1e9e9156c2f860cad7ea487c7c15066f4f06a08278c2d9a7306dfd4c7ff42e1a1fd5061a820fc19becda90fc985e4c13c60813054185f0c705a30b5062f8381c1762097b073385d9c4f7609ed12ae7cea618bad3a8d9d4c5e74a131d3a9859ea692327530801056d85b6c1bb60e8b06c58312c10d60beb040d8212c70e5cda98400820ec18760a3b07458362c2f160a8b0ff585fac14d63872dcd4de66caf19d9a98ffe836cd3d520c530529835dc149e0e1f04b28358c13aa0cb3065d83a2c1a56279d06ce920433d5308010ffea8ca4129a0d4d0ba68320c136e0c8f074787dfc16020c81058185fbc12ca0d6304eaaf2a414fe0b9d061e980d413360d9b074585e2c1a561f5b13ce8e5eb79531fad7b9482f741c7a0dcf0538823657152d8a9062c8296468020e8b041d9b3ec72820c9edc54c31753491d8a986ceaa2a4d9f60c9ed454ce50417c6083b051d838ec604e0e8b0bc587e2c3da20dbb04a5829ac2e36340104089072c130a16c506867dca741920d9d4d949647dc8620eb306e7a6104e1e239412e7d8327b36530db3062c829644f3a28c31a0091bd41d16d911065d8ebfb465308010ffebe0a415b216d904ec8375c15ee1ef70fd78340411020e2f04b28358c13aa715b0435831ac14d60e6b04b583a2c1b16178b0fc58312c1a561feb06dd82f2c2fd616cb0fad828ec3d760b4b13ceb38a41d660d9d2af7738a615520db305ee830f43fba0e3d063782d3c1b3a3941339987e4c2f266d91044c826a45b7a41cb0408822b41a120dfd1e79825cc177a1fed058a94ed42fe60e710fa985cbc172a0931055787f54199284291ee99b5c415126b10c214f3b250291f829840082aa5cb9217910fc882b5c1b6e0b77070085c04106ef89104b28358c13aa1fad06cebaf2417ba0e3d0f6ba83254f92e7c9042c830348cb66cfb051b79f261ce27d7ad3e4c2b2c13960e8b062582b6c1b76093b27c67af27e2226ddb072c825641022d8c90fc985e4d9b920db304b9836ec2f760e8b0bc5834ec19761edb4610737261b6617f30759832ec1d160adb21d37972610020aa9406485bc43de209f105478393c12021f0106fba8c4412ca0d6304ea87eb559920bdd0fee838f411ee96c906f683674c61a0a71308373b26596a0a2d054485c1c9c221f5ccb64c216412b216fd0f7e837b5f1920a3b556485e2c12960810d564c20ec18760a3b07458362c2f16179b064d8296c14d609850f769b3ec2fee0be3071c8bacb5993f11177a4b032411eedf49042c825641022d8c9059e837b5f1933941367d85fdbb1931ffd051d85e2c14d616bb04c283a1413660eb30fa18348c6ed5a0c9862ea7d2381930e590414603275892b3495fa4c38f58f11df4986ce9b76b3e93082d79a47bd2610560a2b049583a2c2f160c4b056d836ec1476cb48d3a4c2a2c1d16083b7da4c2a2c10960e8b0625832ec1bb68210e5a4c26ed04218b4985c596e63e693093d75246cd274a92c788e9a4c21ac1cd60e8b0fc582b6c1b76be10fea4c3004100630c104a083ac4598234ad04bd85c8c1cce09ed3df965526115a561319a56952617ba0c3d0feeba52417eed94986f6836756291e949dc68837b41b3ab1495b248207b6293096506b1983c4d09a630d14de9b41b02930c010fea833251c22334b04a082c1c10e217f904bd96dd36c930a7143248319412ca1f4f046cbe9230c93773b36657e92612ca6e5b048f933eb3493082d7524c30041d5226070bd387e9c10ceb01104bd82dec3ef6084d0f8683a341cf60c870bc38341ca335ac49848689e75d7120d2b0b95822ac3dfae449874585e2c1896083b0f6d821ede861d849860083aa42e0a8b89052085bc417e2) (ReplayFast.packedGroup 6 0xb240c8bce85e410ba659ad0bcc2f75d711c179851a830d45fc2092f0657bae24d7361efd2e68739e618020ea967dc8310417220a51072887ba42dae17d70b5b82edc1cee1777579c829c5d8f20e61413c83a44132209d7061b839643daac138c13cc21dc173ac7993e5291e3571b1ec79c63cad7643f5a9478c63cc21641cb20e0d5a9ca8e6328f38479071e836752db1c4799ddebf8e308f309d7046cba1e417460d9d5fdc7a1e7e0f20c370572b01e4f719f0798b828358c13aa9fb9062e87dc580f30d070fbd8219ce8b5bfb9c84c82f749df59fb986ce98c34acb647fae7dcedee4131e177f6a9c6dee63ffa0db366dc8314c14a60c730539835dc149e9db945dc839641c1ac73913ce62ee61b3a48117bf483985077209c9479c9488504b183b986178aa3c1d220b630f7f676e612ca090d0506b57639b73d2b952dc82594121aaf39739cb3ce415fda5b986cead365ce72fab90538b86e418ee178f04bf82bfc76c21fcf6ff487d6dbf320c1ef0dcc2aa57d720a690f6b838f52db1beb98554836cdefd2f6b9049a834d4117ee420fb5ce5b6417baa1f10fee838f413220dcf3b9d9adebf57308010ffe85e0415b216d90f6c8375c15ee09af0737a7e63a57309c97bf483985797209650486828353ab1bcb9840087ff5b1721781056c85b643db20dd7057b826bc1cde170306cea306418b20a590706bace3b173d0b904db822fc12fe0d9d63ccb4b64187a2b2ae85ce9ce41d220a915678be245a5228611040f8358c1b3ac79921996bce6121ab838e79cf7fa4183d8f39fbf4827541baa2a8eeb9cc2e2c6f3aa748f39cc2e75e9b1a739c09cab1638e730d2b0745832edefd20cb306b18aa3bd6730aa97bf483985da720e910548be245a5220d69069583a2c10d6709563cc82e743dfaee50f69ced364169e1ed7047b8373d6a731efd75c4754e6129a0db7054787ebc197e0b7f047fb24e41cb2090d05e7a2265cbb1c939dc1cb9765d1320dd57bf48398413221fef609cc358dfc7181398748bdfa3fc730801071ea2d25de92d8c969a485e2c14520c290742826142f7616c10550bed243f01863986008200c19b20dd905ec82f5c3fae16f704fb82ebc10de0b6f761c824bdf8720a6f05ceaa263f8731fad06ceb826417bad948f61ce30e57f320d9d704c630e615ca0d9d704c82f741c7ac4390ba7690e7cc320a6ee21cc23641522ec410fc26e0e6180208030632829941cca09650506bef6419b20dd905ec85f6417ae1fd70b7b827dc175e086f05b7824bc3e5e0b2f377ba9f6414de0b9d5c6c828d56481a7d984c887e157f32c788fdeceaf642d6e08bf06f7b7fa559e1abd9d9ec85f5c1c5effe96b6c6cf6787b209b705db85fbd1f32aed8e1ecc3005abb20c4105c885b5c3eee0c375aec97f9c11b26c3163c46d7670c220876eaecfdfa52bb30e614eac797661cfe0b9d614c717670c2209bec2ecc3aa5b3b20ae97bf4767661d52f7e904f4838d4156e170f06d782afc177ec789061e838f4137e09cf057282364ab96271129e59a4b35db3094d05db821bc157eb799696c75b661baeca18cb6cc200555b2098105c887eddb5b209654d6c76b67d5b29ad9eff4820dbd5b3170536ed6ab6705b2170504b2b0a64dbb6d2d985db8323c1d1e0d7f0fbfbd46305b3ecd905db8323c1afeee190bf77b3678f1216d706fbb7fa41b1df4d98fd6ae36369b30e59048687b5c179e0b4f0f6787f3c2e9ec798dc6cf6d6543e2c0d9706cb2d643e9e17ef0717837dc106e0def6e8c7836619b2086f730c7036612cacf59066c82f5c2dee0baf0437ae6a42e9dcf59fbac822fd3c31f759840087ff59a320ad90b6c87b641bae17d7057b826bd3f31db598737825fc7d1eff990fe772d6743e2b359045fab3c366b3f891650cb9864129a0bb7064783a3c1afe1f7f6d0cbbe633ab3b4590fd682e7532b2c159066c82f5c2dee0baf0437835bc11de092f63c482a44147a174eccacc38d4156e170f06d782afc177e087f05f7b1e2415220a3d04e77056798b20a914b2ca79642ffeea58cf2cfa9643e7a0a770fc7825bc1b7e0d7f4d2c820bb2cb30b910b6b85f5c2d6e0bb7073b85ddc13ae9a59851eb1e23d4b31ffd06d9a87c558b2fc5906298294c14e60d770527830bd04b34c1505597f167f122d2917e78ab3c59432ee18d62cc37fd7521cc598bf7838bc1c3e8610da2cdace530b217ef0717837dc106e0c1f040f837bd7e9224cecc2cc264446060a9110f187edc15fe09bf043b87afc1b1e0c6f06cea87c57a31ff99851ebb4637f330a35206877e662f16480ccfccc5c0d1831ef99dbcca3e658f32f518c7ccc2e75bfd20a7edbcce5e641c7a0dcecbccfdfa4187a0d91053f71e6610020859062c829641cb20e0d51cc82edc191e0abf0580832041b9ef7e907308e5834733fa9976cc85c3c4f3a172b0bc587b6d2931ed99860083aa5cd32279d069585cac1156cfe9074585e2c1896086b041d82e2c3db6087b130e8a30c3f26660d040987b8cc41a0e611bbdbdfa414a20e5104a8821dc1a6e0e3705b28fcd41c0e090704bd82dec1c4e082715fe79a662dae08f77bf483a454621fa99e94c85bc42dae170f0fc78393c1bee08f7051aa88450621d29993ce834ac2e56e449045570a66129a17b705478263c2d7e177f724c839644f3a172b0bc587b6d88429499930e9796bc933909905eebc265b2920a3d25b282f3c1cc26aa6f44ce2264179da89985b19a134cd4988998748ae343e133d09904e4b1083a1330e3d05e76426735c2d618f04cc300410060dd905ec87f5c13ee17af05b7acc64dbb6e619053782b952c32174f051a823643f0a08c7056385b1c12f61f7b067d8321c1a0e0887042e82cf45681b3198730bf464125eb9a93e5285d3c1d220a6efe8cf986443c5bd1985c7a7463ba3365f5768c6746613fead18f68cc7eb50841ad198b7fbd4639a331fad05b1a1083ea3308010ffebb8658f120d4d0ba682c0419020b030bf7825953c320a7f04ea8358d79520e61488c8b76c1b9d911986d99bf54982a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbaf905f782645f5f3a2f942ec6ebe75ef20e35055b85c3c1b5e0abf05df821fd69f209cf0748b0be545f30bdd63c470be75ef20e35055b87adc2e1e0daf0bd782afc177e087f06b19fb2b69f3af79071a836bc157e0bbf043f8358caf19f8f9871eabde41c6a0ab70b87836bc157e0bbf043f8358dae72c478c87cebde41c6a0ab70b87836bc2f5e0abf0b5f82efc10fe8c78d7bcc30041006ce790720833641bb20bd70feb85bdc13ee0baf0437835bc16de08ef0677abce50c720859072c830341c1a279d0ba7834ac2e561f2b045583a2c2f161f8b0625821ac2ed60beb041d82e2c13d61edb05b5821ed82f2b9790748a90e372f3b5394a4c824bc15cab17905d18f6cd22f20a6ed8bccce74cc1a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdbf9d7bc838d4156e170f06d785ebc157e16bf05df821fd63f20d55463cabde41c6a0ab70b87836bc157e0bbf043fb17643f5aa5f905f7828d57e9209ced2fcfe3e55ef209cf059eabde41c6a0ab70b87836bc157e0bbf043fb652363f3af7906d782afc10fe90f962ec829c55ef20e35055b87adc2e1e0daf0bd782afc2d7e0bbf043f831fc1b3a) (ReplayFast.packedGroup 1 0xaf79071a82adc2e1e0daf055f82efc10fedbf90486afd255ef20e35055b87adc2e1e0daf0bd782afc2d7e0bbf043f831fdb7f2096504868283417de95d904e7828d5f5f1))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 5 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124)) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 78, 86, 97, 106, 113, 121, 124, 128, 145, 193, 207, 213, 215, 234, 248] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 77 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h77, h78, h86, h97, h106, h113, h121, h124, h128, h145, h193, h207, h213, h215, h234, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b38 b39 b43 b48 b53 b56 b60 b62 b64 b72 b96 b103 b106 b107 b117 b124
