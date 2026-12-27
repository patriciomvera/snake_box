import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531)))) (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1105927) (.fork (leaf 12644987756547) (leaf 12645390409731)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 92919001391241) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 95118293082253) (leaf 119691183188128672001376388))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407)))))) (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 120295719893927177464438922) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521))) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1220629) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119309428007063)))) (.fork (.fork (leaf 101715094446217) (leaf 119307280490633)) (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161)))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 55528357437477))) (.fork (leaf 55528894308389) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 125906229469349) (.fork (leaf 125906229502117) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165)))) (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 96218744414351) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 131403384971407) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213))) (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 103915996881045)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 30239992635415))) (.fork (leaf 65424633258007) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 105015642742935) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 132990990575935767857922200) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 136616439954784637960077444))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630151012359))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023109831) (leaf 118211393151111)))))) (.fork (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 40136939708425)) (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 57729259970569)))) (.fork (.fork (leaf 57729796874249) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 44535388921925)))) (.fork (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 51132727140365))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823)))) (.fork (.fork (leaf 61028197556295) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 131405532684431) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 132506252353743))) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353681)))))) (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 65426781003847))) (.fork (leaf 65426780905495) (.fork (leaf 103366625961301253300994070) (leaf 135804653084887))))) (.fork (.fork (.fork (leaf 122610110881943) (leaf 135804250415303)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 48934106505241) (leaf 66526426882073))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509721)))) (.fork (.fork (leaf 142662397308512430324252824) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))) (.fork (leaf 139103322218653) (.fork (leaf 143871470702081848601379020) (leaf 143870437670901272314216604)))))) (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 141302345490641))) (.fork (leaf 123709890961617) (.fork (leaf 141302345441489) (leaf 145080544100153216969932960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681061)) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 147498100659037338362216648))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (leaf 132507192107217) (.fork (leaf 141303419363561) (leaf 132507192074449))))) (.fork (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 141303419347153) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300533) (.fork (leaf 64328208916533) (leaf 139104933028021)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905641238713) (leaf 136904835801273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))))) (.fork (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732084845)) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825015)) (.fork (leaf 70927023825007) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4292929)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4325717) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4309349)))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4538767) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4522397)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424121) (.fork (leaf 4473273) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4440517) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424153) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4489709) (leaf 4506093)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4555247)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))))) (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))))) (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 113260972589096)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 11677687854) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 113263120072776)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x16bcd14f40a7b08db2fc3db25684b425029111d1ffc5af3453d029ec236cbf0f6c95a12d0940a56f55be95a962b73215b0add656f12d61a140814ee053c2c95a15f8b5cc5ab2acc50fff2d4a012d00a1c5ad903fc8391c1d5c078103e501f640fdc52001daf0ffe181aac0acb596a6ec6b7a83fec0e500eb703c301f381f740ff62c5d8edbad4a039681cbc0734039b039ec0e1c52000e5d0ffe07ff96a50b5305ab0072d039780e680736039c839d91cf48e7b038715a98b2da8b07adff515f0583ce0487ff16a50b5305a9d2b3135a98606ab02b137635bd4b2da8ffb039403adc0f0c07ce07dd03fd80afd65c6b5285a962d4c012d0b2876a4a1ffe57061d5f0fff2cb8078287ff962883fd43ffcb2fcd1502b7a82b780ff20e47075701e040f940f9603ec81fb81fbc0fc743f5363bd108c05802ca2966acb3f85a7442e8893ad176e06f1537501a940d8a88a2b4de9013470721a940d8b67f6b28a592b6d192aa8c28cc599117199693111ce239e45a321891b28a08c608160206d097884350362a36390d4a06a806af0367c1b4e06f1037d15bbd1bf609ce23752293c185e298b2c000c6eaca2823d9115c0a4e090322d190c48d9450362a36390d4a06a806cf8369c0de206fa2b77a37ec139c04b004ad827f90b70a98b0617045105fb56844b3fa86c54363236391b1e86a506a701aa00d5406bc036c81b901b9e06ec035b036e81aec5a136ca28239c103686246ca281164119e9128498d010d4447e864514ad08f64457927faca29680108985a0504bd212f1094420b1440da1a94083406b8119f594506c7a1aa81aec1634119f59452cfeb6420362d65148f742d190c488fff055b165140d4886a646a7a35590d4a0d4e03540355c0d8a0db706f701bf00db40df6038401bd02026116704bd212f1b37a07be684e9674c0f6884a20250016e112bc05ce05fb2a0c80bd88a7e462f0245c52b42ba8188e8546030487f70a8e4913c468da34791a3e8c9f06530329c1a1e0d37069f8343875080570030e22b990c20464e168c862447ff965145c6c04b004ad81ed10b7085b902e08128417ec8bea432003178149e213d44790fff2ca281414141c07be43da2aa8c28cc599b4352235590d4a0d57036281bd022ceb8dab28a599142e8893ad176e06f1537501a940d8a102b0975594517198b8d9202606c646c7235380d5006c006d3036e8b2fe8a3a0f870113014fc890765b588cfaca2a00387ff03ffc1ff60728075b81e180f9c0fba07f301fe14dd8d96d4583d94b87ff574387ff03c39adea397e1ffc59452c95a14f014f61013432715b991c1c870847fd81ca01d6e0786078701f381f3c0fba07f303fd81fee0e7a435281aa04dd886b803628353cb29690bd114a011a9b12c57250f2d0ffe076db457d0a120b06025a520087ff962e83ed43ff8b272d8a2024a0249c60560e5a072f01cd00e6d627e1ffe07f903fd0391c1d5c078103e501f640fdc0e766b3124ee1124c04b4b1df0ffe07ff9638c1fdc0fef03fc21fe40ff40e47039203ab81d5e078103c101f281f2c07d903ed01fb81fbc0e765f87959892770d6e6425a02b780fd4d8eb2c77a2118b1fe57152c83a1ae10d4a801208d4d9012b8b21b150d4a06bc40b324eb50010de68473963e90ba224eb45dbd2f4ac79a1a940d481fe646bb21aa81b1e47ba0d7008d64235223fec4e43ffc1dae85090583520087ff814080a1c0a16028603b5d0f7cceb10f6956f32b8316288b17458b74281029d8adccd6eb18158c0d5b1960e5a072f01cd00e6c0e77073d81c381cded8cc0397345528afc22eac4743ff8adea26ec47fd81ca01d6e0786078701f381f3c0fba07fb162ec1db6850e2c490796a763cdfd87ff03eedadea39ba1ffc58a7072d039781cbe0734039a81cd80e72073a073b81cf01cf48e7b0387161beb7fc3ff8adea0f0e07cf03fdebb643ff80ffcd6f50e7d0e7a473d81c3ab7fc1b141b6e04bc453f220bc09b284b61ffc58924503865b47bfd5d34ad6e8a7b053b576c87ff039681cbc0e5f039a01cd40e6c0e6e039c81ce81cee073c073d239ec0e7c070e0327161bd0a040a7602870285c143456e658172399d1ccc856c181ab2ef9175d2d62b0ce56b748db213800a1007326bb891bd2ba8415b0606a8adb0737a16000a8c574208db01cc1affc88e72c1096135106e3101435221a940d7004694224011301ccc8a0e030482ba84ac55e620c48846a435c21ae50d748d76550681a941a9c06a8035501a900db206f1070701ab80d800def06dd037781bf60d8f08b3825e9adf0582d059fb608d11fe081b453f2323c99ec2d190c488ab6085e21638120c0a7e464702fd90b8217b20c48859cadf357fc0b1a22d190c4886a443532353d1aac86a506a701aa01aae06b80362836dc1bb606fc036d01c200de808d648b38120011fe04bc459fa29f9191e09fa052b231b912bc04da02dc217a05fb55fc5aff68837af7b08af047b21af11af686a5035401b141a9e0de608b3d716abf3811a90d708d76435281aa80d4806f106c78459c8f741891620286a443532353d0d528d564352835380d5006aa06ab81ad40d700db706eb0376c0df806e806fb035ec0e100dce037a011a511ec857108b381139af820a7e65ba024680a540b3f4637231ec81382fda0c48ce03051d841d459fc1188aeec856c181aa39bd0b0005462ba1046d80e60b101435221a991a9e86a94352835380d5006aa06db837581bb60e160374035ec0e100dce02b895e7011ec848a048b15bb453f4239caf328505aedb5796089e1323c2acc18911a368d1e464f8329819f60d37069f8155975080548022d0399daf060b3f42bd224182178864514fd0c474312216700b2a0c6e4637828fc0c5cd6f74308017a80c38860418ff56b748db213800a1007324737a1600175c53b9022d0e6787ff15bd41ff60728075b81e180f9c0fba07f303f9c1fec570d6ba5246d90a10574d2bad31afc85ed5d41245c86a446a7a1a940d5006b806ed835ec9778168608d486b8648786ba981aa9bb10b015d061ffc56e6581aa15b84dd885802ba001e590a100baeadd90b46425a02118ae4888e72b9721a910d4a06b80362836dc11ac846a447f829f9105e212d426cd7038ff3235d90d540d8f08f722d190ba22dbf45bfa228ab8d8b4685a335c54239808f6435e21a940d7006c5023535c590ba22dbf45bf8820c25d4820c25e41a911a9e86a5035401ae01af6046a424488f687ff03b6d9bfa850902c1012d0138d47e61ffc075c6b7a8e5b825e212e90ba20b7f5b7f072e68b021424096809c721fed200a8aa8907855b085b86ad835fe665c139015bf5b9a7e1036e7adcd0fff1b73872486cf8369d85e5380c59fd323e66243ff81ffe0ff747f7a2b7c39e42d190c488ffe07ff95add16ce05b402da82ef80c6a063603930393c0eb20eb6078381f301f6e07f007fba3fe81fde873c43270125021c486fc46ff21a941aae06a4035a15ae80f2aca05076d242f49950844142bf0e8d00a1007e545d74cbd9ce683b69ab101f961ffe5697429f1262cad4c07fa075781e081f2c07da07ef039d9acc4c2265275a247c0923477a1ffc0494049392f011cb40e5e039a01cd80e720e7a473d81c381cde8b060284d162aaa315930acc4d6512b2ab59600c9c56822b45a1de40f884e9d0f1d56872b42a3a7cacfe39ba1d0c567f1cbf4e9d273ca1d12b3fc1e000fb04e9d1e4d56636b3e2206ab2742d19ac9c8a7f0543815101c76074e03bd03e181f5e07dc07df8205816be05b2078fa3e9dacce0b0726eb045c26fcc239c160e54036a714df9ab2d5661a8ac5654ab2895955acb04e044327128141e3f593a0ee0ca050ec10817020613a7438b43ffab2943ffc0f0554321e1d5402168c85b605b74e9eaa6481df2a6842d191ffc0fff025a1583d14fe0b6f071d838f80e9c0e9f03bd03e180f880faf03ec01f691f768fbf03f0020580b640e6e432715848ac2688462b0f35858160e2bb626e38cc6111ec84a0028e01af11af486a506a701b141b6e06c4025d229f909b2259e576c5614047b21af10d4a06b5035c02c1cffc42c1c08b4cc26160f371eaa8e3b3e0a04050e29000ecf821503ff8aaca55756ace039681cb60e5e072f81cd00e6a0736039c81ce81cee0e7a473d81cf80e1c0e6f6acf95681ab5831012af62174422ce86f146f333a300d4a06a8035c035ec160f10b2abbe224105fd357850d4a06c506ed901d11bcc86a8038455a1870713a32ad0c2d1916b655b1435281bc40df40e0e2aeb13a32ae2437e91bf68dfe46a701aa01aae06b6035d036380d6804bc44bd212881036841a02352233d27a0113a0c488ab605fd217f17a16407442f406c9017d486c646c721918191c0d4e0354016811bae0dba279e059085a321b140df8097a42e08bfa83522353d1aac86a503540355c1bb606fc038401bd022ce0b078ed555880e5d05020287142e839742d190c488ffe2ac222db818ce0634072b03aec1d7c078803e803ef81fd407fc03ff3561d1f9ed58805838ede845d5323aa9183b79a6463f3e9ec6d4c903f1038fc1dee07c503a803f381f4c075107e301f180ef839cd2aa3876887ff81fe40ff40e47075703abc0f02078203e503e580fb207ee07ef039d9739a55471daf0fff029e0404da1d80e0e438421a940d5006c506a783798aaae0eaf03c151cf87ff019381ff60728075b81d700f0c0f0e03e703e781f740fe607f3839e9739a0edb4284d1f987ff015f8aa20d51c6a9da20680e280f0e43c50397d0c9d54761ffc552f03ff01ca40eb80f9e07dd83f9c1cf4b9cd076da2c1a79f41938aa5885801f4f042a21ff21891aa3a8c67031a03af8aa4605821dbd050e0423137ec322212e925db88f6aa64d4cf87ff81fe80e480eaf03c103e580fb40fde073b2e7341dae8b0627710fff2a6d1542ca2b04bb21e4f550043271540d1c7c0e9f03e201f60a9fa39ba9d3a0730438b54dd87ff01ff81f773806168cd4dd453f82a1c0a880e3b03a701de81f0c0faf03ee03efc0fc0081605af816c81e3eca050767b37581f4ecdf946eda1a940d7808f66a01a1408142e0a1a07bb337783d853a741e5e54c9a9a10ffe07ff820680e280782478721e281cbe864e2a64877ca74e879083e303f180ea2077c1ce6816083b44235d188ed4a54239014440a240a27074b01d300ef007c203e403e7ca970b9cd2a5ba2c183b2d3a7478dce73472ba0765428493d90a95c36d92a21b518a904414300f5c8aea1cfe8225874fc89d742b82aedc33b550f90a80054102a102a181c740e9b074f03bd81f0e07d607d703ed80fbc5444425a0e73472ba3a88428482c189ec807d4456d151a90a180a1607afa1ee9a8e485d128d003cdd0a30547d422801238602e88962a0d8688980ba22581a1e8689464f832980cbc0cc608192e57810aee8d6188e8555467da33fd193e0ca7034f034e9f93cdbbc7c6051f8079badb64a886d45e28cea165822ceb0a310034f33aa288dbe10bf885e405ed15154157c8b17024605a08340a327c1a0e085e159d0c4742e882edc614605555375033ed51f6885e064f82f384c2e869e6adf4e9d1e3d04b4290421744176e30a36e5d08d76a0c2101808840886044381110088a0741074b81d50a83284b41ce68e5741cfc8b06028493d906f4e88372a10848e028d83a284473948210ba20bb76e5d050c03a42c05d74fc8688452f019440cb822fa9d3a3a1e168cd3a7424a8126409340e26074301de41dfe078003c201e240b600b6602c014ed40ee0ca0503b034f95106f5006090808e79d470619028402eb8a7f40efb62899323d94c41891a7d0104a46eda37790d4a06a8070701bd80bbc0bfa42fe22f980be80c6e4773a17a809bd4eea0dfc86aa06ef904aa9eda1bf10dfc8dfe435281aa81aae06bc06ef81ad29d5418640a100bae29db8177817f485fc69e283bed160e425d66438376d088286a5035e14f19142e0a1a03bb33a907754aed88bac189117cc05f40773a137820948ddb43528383818dc85ea19cf0772a84e84425897437ada75e1bdaa750850e0423012e90d8a8d8e435281aa00d780d6606ef01105160e418aa6461d8211aed3344427010a008520471070f838d80e440725039514cd5096839cd1cae8ea19160c0509299e214e00a180a16038cb4df961461af168d001a911a9e8d56435281aa01aae06fc038401bd017f485fc42f202f6836490222a6cc40ee208e14db10df88dfa46fda1bf90d4a0d4e035401aa80d480e0e06c30385c1b1c0ddfa45d0bfa42fe2179017b44088421ac0e483122174422ce8bb71e1c81bc51bcc86f4439021a940d500d57056d01ac41bb60dff070b035ec0e100d560220a40840e308aea060d815180c121760458b8168109180595047b231b910b40c7f4717217900a3009bb04c7a97b82b04f9b8a66c520842e882edc4dd4a022614748229d3a1c56a6444e9d03ca03b7c0f240f2603c701d10a648d3294281335fa99302c1c9b8e600e217a8b078d7f4e044284d0ba825a14ab9092c092e0497812600e840eef03bf03bf81e1e39cd1cae83afd160c050927b214bcd0ba2116745db8c28c0de28de6437a21a940d500d570358835ec1aac044148108215810bc0ee6697a21430142c07744775a1488a5ec201b0ee309bb028c135c93752700a8d001dc5a5ba52084286028580ee88eeb428c14b1935e286a446a7a35590d4a06a806ab81bf00e1006f405fd34b382fe41ac50d68d10743528355c0a180a160378838381bfc07744775a2fe90bf8851802f202f6836480ee644dd81488098c9126134d0441442b148210a180a1603ba23bad0a3052b40304827590cec8678464f819540d0a0d1602b8301786130229c09f48679464f82259d1dc1600a54e529e474d01f24311052650ecd058503ab01fc44deebe30428101438142c50b01dad08d74623b49ed161c0b0f02c401d541fbe07f41d41a14249ec807e8456d149f8a34052891beb34a21081c0bda819d0837a05f367c1beb22a580aca8d0743422327c0ca20cfb0347515982e89481d6028e132a436395d1ce6949650ba2116758518f0e40de286f2437a21a941a9c0d5703588357c1aac1021293314991a4ca1dba0ed88509a29b32262903a21e90a04053802860285815d44ffb020706a943b254680a43a8502029c01430142c515703b701db00ec8d09d208e148ed1bb686ee46ef2377d0d4a0d4e035401aa80d480d5e06c3036380dfc1af108108bfbc4dda6ca6a44486fc46fd237ed0d4a0d4e035401a901c1c0d86070b8363835e21021149b82d190c48910010970168112ee85950252a31b90b853cf617f485fc68bb10391081c10226dde3e69a4110446044701d6808ec520a073fa1438108c11af0467a1ae11aec86a5035501bc41b1e1167813708ba0284d0fd8575519d82e88459d176e30a3137509d6c644c9bd2a3fcd15e0fcb0fff0215147e51d5ed1650ea30aeaa3e551a042e882edc614626ea120b284c87ff03ffca3d887da47ddb45887d3c3ff81ffe51e343c123c391cbe8adf024a145343be43ffc0c3251dc68b283fba81ac23d94066379a1ffe51ce429e0404d1c1c8708435281aa00d8a0d4f06f313cf90c9c50df1ced0ffe09dc21f18a38e0e7a424a09bb27b1c3f181cde8494137613d900fc851a742e88459d176e30a30378a37990de886a503540355c0d620d7b06ab01105204251ad2799a9ba80b2c9bd20a180a1603d8a3ddda33c201b1e75519d4286028580f628f7768d01467879d503b9850c6bc60a310336168c86245b7c340dca20e3e301b77817900bf8d16768bb0e83428d804415d1433ced9e62c0f602460120411ee059102ca82bbc0af006a50a36b03910db206fa070701484136e041826a1231b914ac8b8705adbbc28d78a10840d4886a646a7a35590d4a0d4e03540355c1bac0d5f038401bd084b706ae84bac6bf35e30ffe28b103fda81ad455c1cef40d6940a1cc2940ac0ba1ffc0fff07fba3fbda2ae1cf222789e4a1fff438209280adfa29b0a3f2fab050c050b039999d62399e1ffe0fee456f8e778623a3ff81ffe50fd42d502ef8177e05e002f0839380eb4078407cd01f700fe20ff643fe03fb91cee84e40327143f90968395d058313d901fac8ada2896a14e00a180a16a0473e301b779441ca23888370d92a1105193c8650442b02178193e0651034081a100ac08551159d062442a313f6c85bc8560455f2174410ac0b1702fe211050b4086460d78a10840b2c0d4f488f344150d500a3f3ff306b15f7b923e8220a6bc5084206a45096a1a94136ec806940a1e521ffc0fff2862214f014f61013470721c210d4a06a803628353c1bcc50ec287421f690c9c3eee1ffc0fff03ff219383fd43ffca1ba864e039203abc0f040e76686f92814793c6bc449d647ba1ffc0ffb039481d701e1c0e7a66fea6bc4205c0b0603f63433ca0c285d123dd1b25464f219490ca88c9f0653019541a6e0d3f0348044f1c4043ff81ffe50ba03ff03eec1fee07f8473d337f5138d3d8ea16c4a05079702c1a81ac12d0138e0b06284b22858a1080c4747ff940d517f605fe05ff018000ebc078907f583fe80ff287c05c5994279107436fb42e8ba819cbabf7d864f21951193e0655069b81a402278ac620c488fff2843a11e80a2a0516038e03a680ef207c407cb23e6c0fa43ee7441b946da842839ee81ad420d1f7f40d6a0da85d105db941b8a0be507c43fb283ea831140e01ffe507347fd03fbd21c4b86d5f7b86fc98518459d7cdc26ea120b2838872bd035821503ffca0c8875603c003f790fe407f61f1826f7a81c141810ebd40d67deaf862a0bc8789a06b0b46431230899a06e36f845e3017909ec836ef1f180fa810bf888370d92a2f68247c146c212eae8340882885e279dae8a10b22048c032313cc511ee0481238b01a9481c88a7e436c83838086a05211d678a5685fdd03586bdadb5c8fa53c4022783e7019ab06c947e0a1022364a8c9e432921951193e0ca6032a833ec1a1e0d37069f81a41c45c2ba89ef44f7e27fda1ac50d648d67435a21a941a9c06aa06ab81a900de20e0e035b0377c1bfc1af108b39049817f485e4280413c4022784c8f9f170c4742f083f599fb60ada02a301581157c8856058b816810b2c089b230d0c4767e5a2efc0bc20fd643daa3df915b44fd302a313f6c0ac08abe442b02c5c08829af1421081a911a9e8d56435281aa01aae0ddb037e01c200de805a042fe26c900b2c84b60d028682464f81944193c065e032e06c961ebc17440a8c0896030490b7974889b254228121d831233e510ba230a308b3a2edc644c04414378a1bc91bcc86f4442f021580d4a0d4e03540355c1bb60dff070b0357c1af6070806ab0306c204208f6443d223dc0904085a0207016816318b7ad42c881654364a8c6e464f31c5818fe8c9f03de2fb911e8e85e4066f02b680a3005461334026ec505e13260a8c4f10089e1323c9f1888371fb6a2b682acd03b89f123f0570451b25464f219492b320c9f065301ef11a1e0d37069f82b69c3c41fc40fd28f6767588f7b8312216509ec88b160477831984deea83e06eda377d0d4a06aa06b70373c0e0406fe02fe215a80be20436030c0117057dcf0e608e43ff81ff60728039483adc0eb80786078701f381f3c0fba07f303f9c1fec0e7a6700a12d0739a0edb6765a15f89e6c8502028603db99e7ccec703f621650669405a0458b82ba80a8c4f100304844f0bb043ff83f34170463fc241853f53ccd0d4a06a4275913cd42d041426791c11050904800e1bb64f260b4106b10362836dc088284bc42460106011eca12d42408136453f4bac521ae8917207f0ffe057501f990a8c4f10089e13c49106e1af15f7a8f6510d48be18058b81a940fd88ddb7cc54ee008fa4f05868da34790d208c9f065301954196e0cbf032a0e578364b0ebe1ffc32262647823d911ee4eef277801fb115b42e4b2766a9e4945e60b4706078194129d09c4a0bc8819441a6c309e0b28fbe61ffc0b170241012000b1c09060bb02110521ae8604030481ac9241806a5238c8f6e87ff017445b7eb2262647816e49d9a07ec42ca0cd280b40a757055b0356c0d6210d74220afce40b1c10ba15b429dc0aab0ffe03f321424160d3b1a1ffd3b0a1ffc162903f633af90a180a1607b733ac47bfd1afc35e24eb442e88b6fd0b724eb6441d3ef88e25050e54f3c47d073a8a95d1bbd0b0617f7244f11a368d1e43482327c194c0655065b832fc0ca81b2572cb4b5b2e290b46431233a6d0c040c068a550f2f65029350265343ff80c324e77072d039781cbe0734039b039b81cee0e7a473d81c389cf2a44546eda37791bbe86a5035401aa80d4806f106c701bf822ce0bfa603a220dc6202072e4737a1424160cf9920e60ca059bfd059602d0a376d0ddc8dde46efa1a941a9c06a8035501a900d780dbf03720373c0df406ae06c701bd81ace06fe271a138ec9c9688ba26feb28140a120770038a83cb80f280e87078d83b7c1e3c452c03c8a1e41160c3ea0441b86c9575a2b9d6168c8ffe271e23c39081405b005b301d810bbc05fc44578ccc8298012ce4437298b8c88ce0485a322a1c0a8a0f1f650283b3d115e2bda168ccdfb2717a2a1c0a8b244a168cce18424a8126409340e2603a081de01dec0eff03c201e240ec0b6e4425d214240ba2083703be22c187dea3e1819990efb87ff114b035e23e300220a3fec0e500eb703c301f381f740ff603f623b6d7778a3c404bd217440fcc8b065ceb4ca60ec30624455b12a687ff01e599bfa4cfd994d0ffe25028796842301225984c16890b428b1726f181891156c0596047b21af11af486a506a7036dc1bac06fc06fb0165484a2059045fba31f89a8429fa0a040a17050d03dd999fc1ec21bb686a5035e023d910de07d547d3a2eba6d0c239c11ee4dba07d3b371d0a040bae0bbea377d0d540d670220a21680f38858084e34dc0435c21ae90d4a06a8070703779aca448cd11ac8ddf447f01aa81ace1106106e0fa7428413681142e0a1a050f83dd90f608bae26d081f559b5817c90b450dde46efa1aa00d5406f6037f017780bf885f403d32160189742b6a5ac535911bb686ee46efa1bc10d4a0d4e03550355c1abc06c8036c837181c1c06c006c301b300dfc06de05d7016000c48cd6c66bfa2cb818dc8438056b01e9917ee84de02f50ce783ce4189115ae843805f3021ec12fe0c6e42c7028fc120e8a7e42240113014ac84a403d8227a81334437a0f3906245980a147810b4087a453f214a4631431ba0b4485a1458b81200120c058e02a31356d0d4b09da0c4886b806db81bf008d28a7e442f02278191e0c6e4707a35381bec4d4205fbb24010bc804c0082501f5508b40ada07bb26b81193e80a215ac09b717d50b46431223ff899fa8bfb030081808180e0c67031a039580e580ebb075f01e200fa00fbe07f501ff016bc05b1062f81ff90e7ccbbe432702c1c0a8c4d200b011204d20e4168611ce173202d121685162e0480024106b24120c05082681063ed217a86a4435281b481bd60e0704f3018840f7085de030482eb80b0005fc4bb03323c25c40ad61fb70a17050d01f050f708bae2f91042a07ff133ad0a7810134327038390e14875c07cf03f9c1cf486a506ab8c46424620d7e091698c587ff1338099b28511074d03e790e6a8b070c8f867bd0a0c3d7a0eac07c8039d29bdd160e33314281191187ff132f01cb40e5e039a01cd80e720e77073d239ec0e1c4bbe627b2174666542ad9acd416009980850826479330c0e70b68f6531104a46efab309ee941cc5137c0508673d496584e70ffe0583932dd0e98432b0eb90ffe25df31afc217a4ca807fb132a90a04411a450b828681edc8bae2ea512e90917122a8c8f81420ca9c3ff81d7e0edb476b01d981d9e0ede076701db80eca0e7e03b601da80e220e7f039721c400c9c4bbe456f913d90ba23bc0991d4abc188f4c690284132090b004c17442d011050d628d67435281aa81bbf09da0b003226260ba23d90d788d7a46bda1a941a9c06a803588376c0df806e806fb01b987e7213d2191421064105e05712128815f153162fde168c857e19131308d0a040536029c030fc982ecc39047b21af11af48d7b435f21a941a9c06a8035501ac40d6a0d97036901b580df80dff06af81b501a9e06d006f3036580882bf3909e909bb41036897f0417858b8113405b85acda2e580bd4099720682306a08fc189110b44bed4220a1a940d648d67435a21bc41c1c0e1a06a701aa81aae4bfb03660377c1bfc05a04f560163835ba31ba97d48508260ba2168088286b1565181a941b3e06f1070712fee60b509c43b142d190c48885a028f011050d648d67435a235380d540d570366036980e000dbb06ef837f83d580a7e42d032f0417ee858e024003b1d0b7c24b718dd0b3705a3218910b2a0c6e6133a28f810b405ea2390811050b7086b44ad2b59b83588110510b5099e0c4888f6435e235ed0d7c8d7e596d01a940d5006aa06ab8365c1bb60deb037e038581bcc0d9603850142097a08b3702ca831b984ce8a3e2d8d062442d0250f521ae8535063d82fdd6b3609b702ef225fc1d8c962e026f0ce783b142ba97cc4249c09281cba0ed0cbba1cdf12330af0846a87ff09bb0976c1f9a32a2168a0c9c13b903e283f3e18f43ff81ffe0fee03fc21fe40ff40e47039203ab81d5e078103e503e580fb207da03f703f781cec8ed7449312e3d0a781013470721c210d4a06a8035c0353c217a102e03f523f1d175c4b75306b0fff258ba15b015bc0fc743f532db8175c0fff25ba92df90a040a17050d01ef90f68858096b9087e16bc023d90d788d7b435281aa00d700d4f3fcd050896cb06a446a7a1a940d500db706bd9fba84738142010fd2d9e0c488a4f04fb8634063752d8d175c4b210884cac085d703ffc96aa8a17050d01ef996b01ed240ee9109464f2bae554cc5f210b00058c55350fff259592cb147608a3a022601ae10d7286ba500001a941a9c06a8036401b901b9e06ec03600375c1b740dfb053f24c680ae20546259983cf98b640580194c2155529d085480307057a855b02168120e8b1e42f5124c012ff14c296452a3a0bf24b222547228e80898200002c00cad5402914c222128c9e432921951193e0ca6032a834dc1a7e069002c04239a113217440a104aec441b909c095f688f7257f92a05143423b0451d04908262c86b8435d21a940d5006a40376036e8205c131a14fd0fff02bf03f1d84fe44261ffe411a047b2600d0d78857e035281ac41f8e91095041253a10c20142a422d07be87ff83f1d1ffe4a8903f532b00958288e7047b92a051434044c051d0800095a04ad2435281a900dd810bd092110fb9262c86ba498d01aa099d41ae0950e8ec2156c085a101f21a911aac86a506ab835fc1bac06fc037a0241d3d580bf742f50b1ea08d4ab08623a15f88a263298467da33fd193e0ca7068d81a781a743a8419cd2187928720c0f53d10ab60c01a42f5084006a443532353d0d528d564352835380d5006aa06ab837581bdc06fc070b01b800dd00df606bd81c201b9c06f40a60023d9115e4a8d654721470163e05712379857c82c020588246021b84010c928640d4a0602c04a808234a42f508b406a95ac821aaa49743ffe0e1c81dd14344a2e42a3129650a380a7e653b1282c946c96460c488ab60473811303d94085a25338fce5217a86a44352835fc1b2e0dd6037e4a5d831222ad80d6486b446a70355c0d8006cc06eb837f8120e9eac058f231ec5fbc3ffc1e7cc5b218c682abd0f7c8548022d128d84eae0d7f037e0ccc911ce0a3a0226048b514fc90bd421001a991a9e86a95ac8235380d5006aa027e0357c0dd0070806e7015c415f69985910106bc46bda1a940d5006b106a7842f427a050aa1ffe2756435281ae01bac06fc070b128741e7cb18d03df2116808d2846a4226042f52238ccca0c488ab6028e029f994160469423521130217a8420058f8353d255e16c60354035ec0e10494a11ed0fff022d010e00f7cb12e0f5327571b6f0b46431223ff81ffe08ba0507926211236053e0537014e414f4498b24d183fb81fde07f843fc81fe81c8e0eae075781e040f0407ca07cb01f640fb407ee07ef039d9123e0491047b21af11af48d7b435f235f90d4a0d4e035401aa81aae0d97037e01b100da80e1b06f3036580e1449a42113217441f8e841e0583114bc40ee87ea64e0b270c18dc85ea1f9e8bf785f301664d6ec3ffc1e7c843804df0d56c8b6432a503d4acafc0810846043df2c53c081c1cd7444f0f6c10cd28cd745470327c194e0d1b069d0cec116b4860e05c3812ca07d43ffe49a43ff809280e5a072f0397c0e680735039b039b80e72073a073b81cf01cf48e7b039f01c38931eb03564988e6fa27b217441cde841e92230fff070f21250392410a811ae8ffe07ff924f5100e040402028213808520470023881c391c3e0e26071b038ec0e440e47439281c980e50872a072b0100009c8064e056f912dd0ba24968420f0e3fa4a4a15f892c844821c7f04c007ff02ba81c7e854624a123ff8158e059414258f67c08703dd2038c21681162e176043030303c16b49be94335219440d040d2f05e7856282950c6e871fa2c18890484c007ff0151892800720456d449282ca0a12c7ba416861ffe492707f701fe41d5c078103e501f640fdd24b615bc0fc743f52107a297c267909b02fda0da2273e1ffe492a420f0fc787ff924087e3ca62d775d24710b0a0754077f01f201f5c07f107f592475083c3f1a92043f1a92188a7f03a701de81f0c0faf03ee03efc922049021f4f048915ed05828d57041e1f4f06a503540377a13b523fd0a220e97077783e1c0f920f9a03e881f19083c058105d746ab86f748d285a323ff88ece8495024c81268126c093703a083a180ef00ef6077f81e100f0a0f0e43c481e28081405b005b30397d7e16064e056f9091091bc857e23b401df10a8c487f05d7474fa4111209c0ee489be243f122f491a486a5213b323311bbeacc25dd7062446ed81bf00b448bf7463db1908367109d90ddc8ddf46a701aa81b4c06fe02fe22fdd0ba205e418a08d56c8e651e7a0c488ab605ed121f10bc8283218a0817b118bc0c7b02d12376d0ddc86a506a7035b80dc80dcf037d01c080d6c06c006d3015c490de88e724422134017d48594244483ba911360518044b024e8120e88560db1a337919be8670464f81944194c065e033a019700cd40cef1caf113e425ac13c90a140a1b022e0186057bc3b9d0be80efb643f877c843d8907856d471a86f7320806f7c189190dc48616439a1a941bb605a24483031fa409c18911c1c0c6e451f8ccec874c165417ce0be602d0a3b9d1bb68ddf435281aa81b4e06fa037f05bb63ccc189190ae0c6e470721c290d4a0d570356035f808491b060c48c842435281ad40da40ddb037e0168917f4858e031e01744113409e71aad83ba98e64433d444b0215c86730dea84ec86ee46efa1bc11a9c06aa06ab81c001c2e06fe036f02fe90ba2355b239903b9d0be810e942c7031fd905809b714fd0c3e060da16080a14318d0eed04c023f7a2f689010481d13370d97436621a941a9c06ee84ed0624429c014d4147c051e2409a1a941c1c0c6e45f3c812855b170983122165417cc0c870a1ea1a941abc06e406e79041443d418910bd447f8428f109451bb686a5035e01b901b9e0e0e083c823d90ae20c6e4643c525831231ee50d4a0d5e06d38383818dc8be723c40ee7831231f790bd447df0773b1f908f7286a50367038383fb213720a6a051e026e3094529181b3a09bd1f4a156c0bf746fd21bf91a9c06aa03660375c1bbe099b62980c27c2d1418910bd447c4428f109451bb68ddf435281aa81c1c06fe0637217f10ba31e9e0c48c7b943528383818dc859523daa16850ba20ddf566105fc86cb8376c1334885a84a3059502d0a376d0ddc86a506a701b301334885a1019080ad185c077642c1312e829a8147840568c2e042f01dd90a44094e0a481ff58773a5a0809b88eea429b04f2831222fa953160640064711e3c0eec84fe428506c1c775481390a44094e0334a327c0ce4085e09ab062442f5031b917cc0c8e0643821e98ee4077663bc0fea43fea8669464f833680ce51dc60d1c8d1e43288329819cc0cdb8ee308b70a0306244260017a812f60c6e45f391cfc773c2fe9865417f215ff10761ffc474e422101d080e980e9e03aa81d681d6c075c43af03af81cb6864e056f8139089ec85d12122016088848475023548749827443d39f82be0387ff11cb81cb40e5e039a01cd80e720e77039e039e91cf6073e03271091087c31cf209bc052204a709a68737b14bc160c47304270013880e64873157898fc802044bc4c629b0f5e606a0b068a570ffe2385a9bb160563035456f810781ff60eb703c301f381f740ff68a5f0b4642df02dfc5be2899f438621aa86cdc160619c435381b3e0da6496b08d74328219490ca20ca60332032fc72bc08e645230114024443ff88dee9013432701c211ff60eb703c301f381f740fe607fb01aa01a9e0ffe03f321078175c0b0618bb4503a35403bdc0b051bae8d7e6bde168c862445cb016e15be205be06372321c5fbd1b9e36bc9bb410f4882f13ff075003f103e9873a48c9e432921951193e0ca6032a834dc1a7e069003e281f901f9d08e61ffc46b142e891b2509c204e403d0a3fec1d6e07ce07dd03f981fec422d7f530ffe235a8ea048d7a07ce07dd03f981fed1ae20d620ddb20c706a462908d4fa35b21f401f7c0fea03fe0fea58849140a0fcb13da1ffc0759075ba3aee27b41d401f4c0fce03f101f140fc843ad21e9b0e20e13c3ff8083c46934270826fc09c80ffb075b81e180f9c0fba07f303fd80f428f57458302eb862902f1318a68c5e5f6f43ff88c9a880f024b024b8125e0740077701df81e0c0f0703c323c3c0f10040202d4913d90ba2096e4334a335d0cd88c9f0653819540cb2065e0339019f00d30069e065d034e80d00395e05830235d0c488ffe0230a1181678ec5d118a50229c1df488e6443383bad11ee044903ba2ce6980b4914e48a4814700a14060e063782f788ca00a7e46dba1a941c1c0e1a5e170521029301358773514698c3c854002a083a6c0f8407d607db03edc0fbc0fbe0403016980b5044e142e882c18155e8cfb433f233fd0d008c9f03288329c0caa065e066781a780ccc0cba069d019b072bc046142303015d09803a8419cd218798c3e096e425c227b809bc256a09d224fe188ec61145fd817f817fc062a062b0315c1d740ffa227b21744160cfdf6188ec5e545df02efc0bc2062c062d01d600ff80b4e227b2174415d40b0622fc317d866349b581f5f23f5919748ca7021c0335c39ae1eaa8bde331a467da33fd193e0ca7064f019781975179e8bcc45ec456d42de82a7233e90ca20650065f0e57a1d7c6c4065bc235d8b7e888604438237811be0759075d8100489ec85d122e5a2bf8117e8cb7465da327c0caa069e069dc5d0856d33d888a48fb6975080a972048061e85830ef0d117e8ac7065ba32ed7db48c9f032a819f00d3c0d3b67390bae046ba311d8a88847205130145008d808db031482c188b1ac59d8b6309be66530408464f219490ca88c9f065301954196e0cfb069b832fc0d2005460557a2a5c20b08c0f061d218790aecf88a0a8c13584a1b850c419f68cff464f8329c197412044533814c80c3c896f425c216f21cf43ffc0a8c4577456d0d9f02cd684085844033ed19fe8680454b0327c194e065508a1819c80d180cba0336115c8164f15321f1cc56162b42327c0ce515b609bc12c504a782abd0822134a10bc043803d221378129e134a0cd20cfb069b8f8a1155e86090413c3c98204232790ca08c9f0328819a419f60d3722a9a33e8155e889602a7217221e4c33ec6d24be0b4557a2e380d1caef30a9d0408454b0b1d44044856844ab017186daa25be11ae8c476296a1618161c058803f803fa811b4046e0314113d9160c3c644260114cc15d514ca15b4c03e0fd0859478ff051e44850ada05834338857545248597962898bb3f6d82cb016851bb686a506e78122457bc2c1862ec3f057cd106a503540376c1af6070802d0ad650b2443ff81ff60eb703e703ee81fcc0ff68a250ada3e6d0b0605d70fbd408108c9e43292327c194c0cb7065f8e57808c0846160488f839f34440b83f64346d1a3c8690464f832980caa0cb7065f819521d7c13a908bc89eb09cd44e1225ba1c481c4e074003a10397909280ef74284113a50afc0b0689cb44e649dd9138c75fd139086363afe1174041e2163405a82a0015040a840e3a038f03a6c0f8407d6039b212501f4c850805d71134489708b06899d057e226702c1c7674235d083c42480557a1f5119f6867e467fa2b68193e06510653819781a0e0682065d0e578682c04614473211f011f62afe33de3b3a11aec47e440381098109c04290238011c40e1c8e1f039281ca809280e3f62500142089428b062250a22e8175c42c6890519ef0e21057e0284112040e20841e07ff02eb8890484c02143040b80e408ada02a30156519f6867e467fa327c0ca20ca7034f01a081a5e0d3a1d42015812872061e45bb0bcf9f908e2ea151838b9137d09ba188ec46242ff02ff80c540c56062b8395c1d74075e073da12501f9cc46942bf0ea040a10446b0583876e845d01079fbed118d11740a0f020f02c187502fdf686361dba87da0e5a072d81cd00e720e77070f01420884c0731609790a18853c445242480124847b511090afc0e6f42a31111d1174041e22230f30c80c0bf057c1d0b070e5d3f8c21680f97425c4fdb6334a05a2458b910e00e5cc3fd0737a107880c08ada867108ba21ff039bd7986442a2216220dc885a84800234a105840dcc4f847b4c898246623da142e0a1a0733a5f2073341300137d105e72bc8cbf4653019481a3c39d21fd4c3ada1972e7490ca891e9432a81a41fd4d1019124e0490024901cb911ec86bc46bda35f90d4a06a806ab81bf01bcc070a09b1107e4737d100887fc0e6f5e61c3fca1ff039bd7f329102221305801cdf0b061cdf0e6f59f32cbc909200492047b21af11af68d7e435281aa01aae06fc06f3411b850d08d6824a010a8864e844203a601d540eb4432d450790910873843d55fd4a346d1a3c8690464f832980caa0cb7065f8195072bc0582875f058221d690ed8878a8c9f065b834dc08c0c3c942090102137cef86a7d86896f46078299830f432780cbc0d1b034f0ea10875e865c465da19440caa0666069d8ce690c3c8c0f7cdb0669466ba327c194e0c9e032f032e808c2844a84930a6702990e57980f2865e465fa327c194c0669069b834780970896f461da16f195b432781a36ca6686b64375044b01608871004615caf301e50cbc8cbf4330a1820193e0ca6032a819940cd23692468f01a85f36c311d196e8cbb464f819541a36069e069d8ea103f54339a430f218b9183c45fa391a893a028c019a5384c19aa11aebfa9468da34791a3e8690464f83298194e0655065b819d8197e0ceb032a0e57809cc435c61ae81185186c09d7428c90170204422ee1194225a12c4235d8686bfa942ea8346d0d1c8d1e43482327c0ca20ca6032a832dc0cf40cbf032a0e5950c34206d212c211242ae408e6452309f6844b10cf80b0404614304c07982c12f5184df07235127405182adb3576846f05462198a2e9c0bac3e5d49caa2a58df3c7cd859b2b1720ab3406485010e7f599f10c18c73418910b4490b50b43430542bf10c89141e0b06858908d7618ea23781cfc850833df431b028442fd846bb0a8c8238191f02840671833de995342360236c0f3487ae441b842f5391a86a44334a1a94193e0ddb032f10f5828319ef8623b0bdc85f60508217eb0bf918b4cd7e85810ad20eca076c84c908d7446f039f90a10cd7e11ae88ba050790b11083c42482171a2218110e075803a9222fd15b40cb7465d2327c194e0d1b067f8f974f9850b21778040ee079fa26fa0fcc15180ab28cfb433f233fd193e06510653832780cbc0682065d1092516342afa19f68cff464f8329c193c065e065d0e57a035d0ad1858abbc081dd405b0f3507c503a801f880fc909d20ecac2a303cd226f882380f8e43e2a2c1c338c191f1952220dcca9c235d188ec27442c302c380b1008da0237031380c5042a003b5267bd0afc07e245d710a8581dcc286217b42710f3d4299458307e286eda377d0d4a06aa037f418987ff10a11098040ee441b81f89849007e8456d0c03d7cba85d6068da327c195e0681069702f3c085815860d48bf3684db079e44df01f89175cd2fe7f5301be193c8652432a2327c194c0655069b834fc0d2108e60b4285967e4d335f84df0bae1983226f99cf4239e0925097213242eb99f34353d1aac86a806ab81c200de9049a0ec489be212f07689de0103b80ec4876844df01600175cce7a811618927781091e0c488ab60473c0f8868da3479193e0ca6065b832fc72bc117a0c488ab602d12168518f60590483ca1a946eb4c5e846bd015202f503b8823842385ce9232790ca48654464f832980caa0d37069f81a400b043fa966a10582846708d75caf0239908a0117a831508c6780a10221e7489be21168fea5fbf4347973f88ca6065f8235d7f2e405c37cf0ffe07ff83fb81fde07f843fc8391c0e480eae075781e040f9407d903f7039d983ec8a7704930247c09220ed7447b21af11af68d7e609781a940d500d57079f21b140df80d4f06f301c280a120bfa42fe24d88364807a944dd907dc1e4e8fc745d702c1a08ec6bc603a43ffc82de88e7047b907b183de05091daf0fff1ce681420793c3ffc83540ed75ce683c9d835a40ee07e3a3ffc83a886fc46ff24909220006a506ab828680d4806b403da248b8175c1ac742bf40e687ff817f1823841c04884a32790ca48654464f832980caa0d37069f81a407cba41c120e106b9c3da4286a0dd415f99a8506cd14740a1a20dd215f8175cca9a0c48a3b0498b21ae10c8c06a503760b3687ff81ed1835c857e05d71ae785d7205882101061c85ec6c9043d43ffc1174417b09dc3063c1e4e8b0620cca6bc580a807ea456d0dec57deabbfe089e30641dfdc3ffc81dc0f3e608e0df597deabbfe089e2eb4114bc6e7209683bc0207710470160c0bae660306f10707412683522353d1aacc054035281aa01aae06fc038401bd00bf89b24425b13b84d92a32790ca48654464f832980caa0d37069f81a40160ce2221ffe41320793ae7341dae850909dc22c1882a488370d92a32790ca48654464f832980caa0cfb0687834dc1a7e0690089e0ac600f7c8a161d5b01fa915b4e22e829240bc60770a4dc10de382245fd217f1081d039208421af1608301a911a9e8d56435281aa01aae0db7037e035ec0e1006f4047b30498704489171f7aaeff8776a3bfb45178a7e825a1048d082b03de0d788d7b46bf21a940d500d57037e037980e140bfa603b05fca08d12e4a0672a52017f4c10b823109e7607c84f4820f343aa02a102e83851362829b014e1876d0418223c886e024601224103686a64354a35380d5406e806fb037394c3c2d19173640e4607f9040d80a8206e0912057115ef055046dfa1a940d581092217a86a6602a035380dc015420a1414020a14273e0918c1fe815f02f2168c862458a0a31dc0b8006f8460d21aa0380ce8b80882ba34042d02fe90bf8c0e4421a40bc87ff84f4076bc2ad8103686a443532353d1aacc0540352835380d500d5706ad81ac41abe0708037a0110580ec1b2410cb842e828822738280ca5202fe422580c1240c6603f2e8c974f8881e746f0518203f2e9f108a004520d87b0269193e04f6033b3a36855b023d90d788d7b46bf21a940d500d5706ad81ac40df80de6038540a08473810d0156c081b43522353d1aac86a503540355c1ab606b1037e01c200de8044145fd217f180ec10ba53162bde80e82fea11ae88e64d87a1985193e0655069b81a84750818720894e75e188e8d1b034f02d690c0a18ba0b4485a1463db9fe846ba2138109e0428071721c650e348718428c01489d024bd4480f20461445f21149d1bc299c72bcaf610c3d0b464a4a062485a3212f112f4b59702e085b888f48513872bc406a16550460865ba32ed193e0655034f034eca2441a4173f8865504531be68737af30dfb6d00e0809a40ba113e239a6cee3c6e1dee8edf5b3b8771878f23e996cee3cde0d488d4f46ab21a940d500d57037e39a6822101d080e980e9e03aa81d680ebc047403a3300cc0e8889be1fcb8fdf97f528d1e5cfe26f9d194c089f065f906f9e44b00640dfc86aa06efbe6297950f989162e0624455b0fe810df88dfa4352835380de20dbe06eb837a80b208c7b031e01d45151e054605750f4e5170c84a21f578ba203a4cf2250df88dfa437f21a941a9c06aa035201af00d9006d9037881b301b4c0dd706dd810a87fcc902e43a101d3008840446044781d540ebc0474023b0ffd10a700ab602c8217a87a7284380250825fc4cdc10e00c488ab602c82fe5818bc05ea0c68029f90e92889603048e8807f82ff1e7fc4102e455b011d02c84189118bc0c6f051f016380bd43fa1422101118111e074203a603a780eaa075a03af011d80e88bfbb053f263400e92889603048e8807f82043804bf82959133689ea024e01398276419d919dc8c9f0328819780cb8e8160870097f0747afeb9133684de1fd4a12701a369be7464f8253c0cd212d612fe0e8f44cda13780938fe9e174c05d516b5312e025c21d29301a850a03048749949b88f6831222ad87a168bfa4352831ec1bac16421cdebf84673d0a3674650624455b014d418fc30b742c821a941baebd0b46a70dfa868da1a417f068c9f032a82478196e06547d213a817cbb08d7468f2e7f1194c04512721355b6add3ea05c5b030e91a6e8d3b464f81954193c065e065d8e2e41ede850c028503cb940e81f02156c3f231f9a81ce115d405941f46a14d87e8c07305e552fd410df886fe435281aa80d7806e106e3038381c340ddf047b215686b28bf4f45f3019210af22b5e7be4f2260c4886fc437f21a940d540e0e06ef831b90b1c16820968050c050b0bd211ccc8e674247022585ea211866b3605f402dc225fcb1741105086c085a223d06a50df90aea1f30afca00a8c3f050df38f80c0f22850c0d87a1ec9193e08967c1705947b511faa623906bc07070d65047b4121011ceccf2137ccf9a1ffc09ba08db2fc581cf484e104df815180f42bf101eaf04e40270013880e62873242a30d5d9ed843ff81ffe07f842720e7687ff03c3909c8397e1ffc0e1e42720729846ba15187b5e8b1a02c60f5ad181e3e28464f819780d3c3e1311cd334a0b413e4e11af06a503521af19f64a2a68104c39fc05ad22a387dc68cb7465da327c0caa069e069d8ea115b5c3ff81d343ea01f3d30967d8104605caf21979193e0c0f7c5108d75caf043497d441186196e8cba465da327c194e0655068d81a7819fe0d3b1d4202abd0c3c8c3b4547033380cd8f9b669323ec45caf21979193ed22a35e8fae20cd22f4b44df096f878d214283c642098104e046042990e5792aa625be11ae84614230220980a8c0aaf467da327c0cbcfa8e11ae913c468da3479193e0ca6065b832fc72bc04614df3a6bd011cc847c047d3a318623afa350bfc0bfe062b0e2d87d3085d173eb0c3a469d234ed194e0655067f832ec7d1e1182240810226df68826663506245f3221454145c071c03e4823a811dc07354c66236dd0db88dbb4352835380d5406a4035e01bc40d9806fe1f3781e39175c3e714b170f4e462ecc70a6cec3cda7cd647aa35e251b26ddef9a6188ebde116b5054c02a311ed9e1cbe6582042f80d151cf7c67356eada15d4042a7cc305940b413ca91efc8f9457cb6dec2174e05d616b508d7489e2346d1a3cb9fc464f83298113e0cb7065fab339f10a235d7c628ada0f9b0c220611a0a9613c9233ed19fe8c9f0653819781a36069e065d0e578673484614d7a0118111cc8412040f811f011f6280f454702d69183c05c64e4105467c5d0ddb5b768dde9ed7a2c680b183d6b46078f85c196e0cfb069b82abd0c3c8826053384609f0c015187b3e1b0f464f834dc0810865252233350856d1bbe864f819780d3c10355d4206bd10c3c8cbb432a8d3b856d07cd86d0659ae196e0cfb069b8da4908c28aaf453382e39983c1021193c86505ef8a327c0ca20b47067d833e80a9c2abe158e05941eae217447b5484b41e6c01519eedc311d193c8652432a253a1193e0ca6032a819940cd20d37069f81a4075080b5a430f23078171e062e44b7a25b9181cad027bb2bd617b3f3dc01eeb2cd29eea4f2a97ba405a0458bbd9485a3218911bb686ee4352835380d9006f1070701b307a7285be05fba17d017cc097f0637228f8b1742d197b663db60399217d017ee85be102321a941bb6f6d6669405a0458bbdaf826f0f6c17a06c53609bcf6b22ec08c0f03033d6b9a3004b14557cf6340e60854619a501681162e17604607818187ad63d94468da1a391a3c8c9f03288329819f60d37067d034fc67382abe36200cfb0557a5d81181e0b5a45c72251831222ad85e543c3b08b3a16810de28de6458b81a940d5006d206eb037b80df8070802a305d815eaa060407332f5c118bc0be602c82c649120c0480025004f48312231b9221e858e0242333c8623af58416b48a9a0557a33ed29468c9f060f01a783174346d73f88c9f0413033ec557c235d7a4eaf2a1e1d81681162e05461ea5244f11a368d1e43482327c194c0655065b832fc0ca8d5a25eaa17604733218107a6e86fc46fda1a940d5006a40378836387a7284a204bb225e9105c206e168cb5990b710b46431222ad817f4bc891e85a31ec0d4a06d206eb037b80b2085ec4483012000b8213d2168c8624455b0f36017f485fc5e4482f680be83cec1e850f42d0d4a06d206eb0376c1bdc05a058a082c5c18f6059042f6215182ec08906024001705852c1bc5e754d9d80f3084de18a40f3dc37ce0408464f21949193e0ca60334834dc1a7e1be9025c2ea1016b485bc0c3d1cd744a7819a5193e065e066d019c872bc097b02302207c4d3cf30d175cf3a61c1c4d8a1e2c8f1744dd844f10d1c86905cfe219440caa0ce6032a01021780a0412040f8efed14ae1356156c06fc46fd21bf90d4a0d4e035501a900d7806c80370837180de20e0e0366036ec1bbe055a02d02f30979140bae0e610b4643122f2280e60854617aa839997954851c053f2f2bd0be80be602f8825fc18dc85b842f5025184cdc81190bd20946048b8417c4cfcd9d8398c235d188e8ab602c302c380b1008da0237018a00e72bc3245638165078703c3b03c92f19109803c7f1e44a1bf10dfc86a5035501a900d7806e106e3038381bbe055a1776104585a32189117f485fc42f5017a417cc05f106372bb882dc4a12c78c6843803d42c52039ae84de04a7819a50cd48c9f0328833680ce406580341025ec08583c6745ed02699134e852c040f846085fba17900a8c158a6cec1e7a09801be7021c01ea1629004de1e25a2f68789c8c9f032c8196819b406720433825ec134e84d444a7014b008aa1182195e06690340bc4185a322fdd0b7c05ea102321a940d580ddb02d026be086bc6fa409bc0b5a425c22de816ee80d26dde3c344910116782e882eb80f24b6ef1b7c2f0382fe41fa115b4367c020422a587830308813c92c03c19f68cff43c92327c194e36ef06838346c197410b342b2a1599151c081f05ad211810b8c51a20ba20bae089e21e490d1cb6ef0328817f10d080bda0acb06245d5b216505e540be60d78a16811a9e8c7b3ff50d1b468f2327c194c0cb7065f8e579c5143ffc0fdc207a22790fff1da48ee85106e3bb81de02108435e2b6f85b7781a910d4c8d4f46ab217f10d4a0d4e03540355c17b40db706eb0376c1abe0708037a04d8836483bc707f70391c1d5c07ee03da21ea52278850902ea02c1871f2068e5c112e7f11e7c8651044f81048103e09bb1060233980a4813560c488ab6043d2239d84041425bd3c31bc13d4d9d6082a081b42122c3283524245c09180a7e567a05a182810eed40f24ee5a11ae850c184b21ed41ecc0748038c82c182278b9fc468da34790d208450064f832980caa0cb7065f819517bec235d75383b8c1dc8a1408772c850c184b21ed40e90071975f908d7474381e500e2a3afe0f193b681d0783a1c0f283b8b0f1904c076870f165d0d011057468085a042f017f127a40bda078ba1424160c113c468da1a391a3c8690464f81944194c0655065b83398197e0cdb032a0e57812f61b25023021021081c0412174c2148426b4235d1ffe11f4091f0ead8741a146c0220aed0c10ac0f3e43a283cfc1c5c05090583044f11a368d1e43482327c194c0655065b832fc0ca81b251bcc26bd011cc88f774510b46431222f180f2a87b6428636f8846baeccd109c0428038aa1c940e32850c1b7c217900ba805d2089e2a0301a36911009910fff1d8e0ebb51d0e8eae43a421430247c3ab60220a1d490a120b06089e2215815b437a7468da2a9c0aa40c9f08a181a05c2cc311d177e05e002f0817880b48079443daa1430247c3ab60220a3f590a120b06042b0217815b43b051c2521548740290a7159d0a9605672341d193e0665066f0e8f0264414281e34913c45830346d1a3c8690464f832980caa0cb7065f8195072bc1b2502302b2cdcb04235d747c050902ea044f1160c0d1b468f21a41193e0ca6032a832dc0cca0cde065f8336c0ca83ad7049f0821910aec5ea0bc80bfa437e21a940d481b4d6f61367a0ca90509756b0b46431222ba8745088e7047b812040904212e1096a29f90b4084bc4417832380b220aef0362a31b90d4a0c6f02f4031dc0de2134c6c0f1220715108d742ea0174822788b06068da34790d20b9fc464f832980caa0cde065f8336c0ca8040842290227c5018309604732dbe110ae05e4410d08d74623a16180b100fdf03f801e491ecc850c1b7c248f8227885e40220a346d10ac0c9f034081589154c15861e3cb9cd1d9d07155ce687108a3b8c4783c92e7343b54311d16ac062a73eb30174abe3a3687ff0e9a80c123a63464f819780ce8395e045f219710ca20cee1d1b2276909cc85ba1d2c217145d7c1a550d2c8c9f0653819781974395e117d0ffe065b819d80d2a0d37045f2276914ce05ba030e217105d7c3ff8196e865c465d232ed193e06510653819540cf20cee034b034ec0c1209da42dd02ebd0b8809f6452d061c8d92a32795ef88c9f0247032dc45f444f122046c960b7424fa196e0cde045f214c8262c55c041fc18244ebc2c6823f41bf1217ce8be10ae091e02253a25949b910885a3218910d6286b443528355dd09423d92558048c5d9f0b1a0230a11f90cb886510cc5067446752327c194c0cb7065fba0585a3218910d6286b4491f01a941aae0f164378838381bfc525a0e2a8e2e5b7c248f82470146c0220a133010b4259114fd395e08c309bb0875a44984c7c199819be093e0991064621ef050c21350d1b468f2327c194c0cb7065f8e5782304311d1ffc0fff05ab82fec0bfc0bfe05ff8180018ac0c5703950395c0ebc078903e883efc1fd60ffa02d282d3c189e0ffb43fca39ed0c9c0494027202b7c73a23f3a11ae88a60228901b82d0a425c2d1410702044e7300edcb9cd05d70f2e8423142082848e56515b40554055303f69734a8cb7432e232ed193e0651032a833680ccc0cdf069d8e6d9175c0f2e42860e39c7b7c2eb86d7e8f2e452f8dbbc6df085e41c73824f81edeb9314d78a353d1aac86a806ab81c2185c4e5d41ffc397907b7ae63d0cbc8cbe464f819441a6e069905ef02eb8716c36bf47972118114b40a661b778e608717417f272bc0461446ba2eb81e5cb6ef1b7c217f10bc8390b020426bd00894239a197c8cbf43288329819cc0652020421048103e1356112c0ae74230ae57c687ce5ad197e8ca6032902eb8716c0f2e42302285840da1f02175c0f2e450b014300f808f6f446bae57808c2846042248114047344e38663c235e143c36ef184d06bc4d90c2eb81e5cb8b61c7683dbd0a1836ef1b7c217f10bc80bda1c7a8e4ad196e865c465d232ed193e0651065381954193c0cda03330337c19fe0d3b049f0187114be39314d78a353d1aac86a806ab81c200de813621c4b8fda891c048f8088288561c4c882183d141181113c390b020421038104c081f040da1a991a9e86a946ab235380d5006aa06ab81b800dd00df60384037380de813620d9203f692980298b0967216440ad08d07484c3897846ba1949194c0cbf1c79a6bc51a9e8d5643540355c0e1006f409b10e3e40f44b84a5c4f26bd0a43c1891414285ea06470c6e841b86c952470123e0220a21587132389e0f4538e70e13a6c95193c8c9f0687b017846ba32dd0cb88cbb5c598327c0ca2065503e0232780cbc06720677034ec142c0408430e2dbbc081c0a5a052f829980bf889d744eb22f680892049c04732206d0d488d4f46ab21a940d500d57036281c200de809764d9204d88094c07ac4db10fda82fa07ac864f019787144102211ae848e048f38a5865ba32ed193e0655064f019e41a760408430e2114814b413e66dde05fc45f3134b8533823995ec2dafe11ae9af40230a11244734327971268c9f052f834ddb5fc21684b22828608109b25054b015182ab432790ca48c9f06530199419bc0cdb049f20869c442e2140f24e21a1ffe07ee089e3350889e0e20166a08e461c3f073987ff03f999a84193815be387a47f533509c3c21d559a84e18c70da3350446ba311d0b0c0b0e02c403bfc1f5e2c6c0fd10b464312216d00b6a0bc6031a818d80b5c32261b7836f8850b0143070be0f7a66a1385d07b32b18846ba311d56308b0f602f36ef1b7c217f10bc80bda042f02b190ad08b1702c8816811bb6923c1bbd050c180b8f668623a3ff81ffe37a71c11217800bc2062c062d039381fec87fc07f7239dd1fac8f3f432702b7c09c80ada1c198deb46cee1e5211ae88570204232790ca08652464f81944194c0cb70342032fc11cc848e02302243c090c2b3e11ae8c4747ff03ffc6fac8bfb062b0315c1cae075e03c481f441f7e0feb07fd01694169e062607fda1fe51cf68fda43d12193815be04e4056d0dbed0ba20bae1b412de5110ae0408464f219410ca48654464f81944194c0655065b833781a6e0cbf066d81a406d7e88e6452d0297c14cc0a67024201181113c0450024301f01142c37135b77817900bf88bda1335812f80f5884c644ad817c80a4c049c04bb24cfdac543ff81ffe37b142b602b680e420fdb03f523e380fd00f3b439c21fb109c8064e1bd80df0c6f5a36766d050abb055d01021193c86504329253a1193e06510653033ec1a6e06a2067d034fc155eb35e05c7054e9bd7a6f9c89e46f9c6ec6deb20968de626f50368302acada18b2f4d9f43f44235d110c088703ac03ae80ea488bf456d032dd19748c9f06538346c19fe113c3e61379403d103cfc6cfc3cee188eb6e145df81790179c05e61ba421270188e8ffe07ff8dd9517fc0600072b81d780f120fbf07fda1fe51cf6864e056f8dbed0ba20bfa5b7c21bf11bf68a16035281aa00f8086a406c706bc408108977464f21941094c0c9f0328834dc0cf436bf452d04f89bb00dd896cfa3e3a0810b71122070ffe07ff815b015b4072107ed81fa91f1e07e9075303f5c1f1c07e8039c23bec0faa07ec43270dcb46df085d105db8c28c6552a12a1ffc0fff1b5c8dc990ad80ada039083f6c0fd48f8f03f483a981fae0fda03f401ce11df607d503f6219386e5a36f842e882edc614632a91375284a850b01ef108108654554ca19540ba44b1a188e8408464f21951193e0655033b034dc0d2037075b89a14306e220b5a42ff018006d7e8f6f452f89d69b8802d690ba4dbfa1ffc0fff072b81d780f120fbf07fda1fe50c9cdc161cf6367c0e710ffe1b7f217440ba40b5a47fda2b7db7c4dbec6cf807e853cf0c4742ff02ff9a1dc2fe90df88dfb435281aa00d480d8e0d7891ee9375284c837e237ed0d4a06a8035201bc41b1c1af124250ffe070f22b7c394c2d190932049a12ed36bc13260311d6da885e21322813210a5c263a1af6923843540353cd78c299861dc1021193c8652432a2327c194c0655066f01a441a6e0cdb069f81a40410c8a5f02a30dafc6bb20b5a42e90d6859a84311d0bfc0bfe0c3936991b5ba3e5c1f3e367e1f1d0c475b57217841fac8ada0d87a327c0d0205460ac135a10623ada9517fe05a50d88019941a1e3017127d0408464f219490ca88c9f0653019541a6e0d3f034802d690ba8cd42169c0b4f1b3f03e380fd005d21b478408865b834dc28d01186193c8652432a2327c194c0655069b834fc0d20cd420810855845c714e88d880cfb83c8a3a1c0f280f2e056d010210ca89f36432a817480ba84b1a175c09be6aa904b402ec817f117b436074352835fc0d8406c5025e225d9106e049c0252ad9486cc6b6614207212d871f83e99b1ec235d6cb8085e1b2b221392fcc15000a82054203ea22b682146155a6ca0850903b60d90439743979084284b66c86364a442b08d1c35e236490e63263e6ba90734039c839dc1cf60738456d363e83ac039696bd09af1442b234782a3359f83b423ce91cde8ef703f201f140ea007e147a726bc50a1209bb11a3a21586c2e84311b0e840e10cbc8cbe43302327c0ca20ca7065b8337819cc066e10432135514bc041208c11af442470227c196e8488464f8cc79adca10c82070865e465f21981193e06510653832dc19bc0cb603370821908aa0a5e08c106a406af0367c1b4e09ff44e72206d081c043c4d78848f8240c844143632217810ac08fe06a70369809e8849c130e898f86b8435e8071f83ce90f8a075003f109755adcc97e46ba88530052d8d7606ba284c9466f219c1193e0ca6068d8349816b48a8e02ea27be8623a315818ae0eba4bab35d25adc87a29adc81e680f3c079853092175016b4868e468f21944194c066806730336c0958097b09ad054002a0815081f4c87d442b4a2b681a0e90a90ac135b6475d0d6a43d64235d6b5688de046f81d411d1c89bb1335a98490ba80651236f35a507a7226ec4cd68651032804089ad1a17508824d6844c98971e0fd08ada4ca7359c42ea082345ad46f9d2d3cc5685a34216c483c16500be2811a168c85cc02e705fc8312216850b44859521730b46436101b4809e289e642e1094785a3218910d7806c803670367c1b4e06f10707023d912fc04dc44fda16e117ce09ce4637228e80c1805e862b1065e465fa327c194c066903290347994dc16483174235d6ace8669464f832780cbc333d081108d744b7a81f0657e040844ab0104835e80b5a423023479123c4e46196e8cba464f8329c193c0d1b066bb29b846bad15d158e3539420302038110c0887046f0237c0eb00eba045fa32dd19748cbb464f8329c0caa0d1b066b833fc1a76096f503e02d69171ecec211aeb4e242a0015040a8405ac03e101f581f6c07de0403016a0155e8cfb433f233f919fe8680464f81944194c0ca7032a81978199e0cda033901a600d3c0cdf0341033dc19740d3a0336025bd0970b506426102618098204be42b1213446a1408e6448f34178623a12380a688638294d08d747ff0d3e069d0885704c382399091c34f2023022f78090c0450048734e9846ba311d179c04c403172accd11ae8c4742470149408c085344228012180c8404d412b5098f42b12297814be046142b9061e846bad1b469828496049783bb80efc040202d4812e10cd2866a466ba19b1193e06510653819540cbc067c066f832e80d0034c304732c5280a9c05584557a15701574263a10ae0a36098b34891a5e2311d18b60fdf673d08d74623ad2ad0a240f9719948cc696964096f503e34858334a19a9193e065117792337c0bcc429a188eb39e45df81690693eb48504b7a19a5193e0c9e032f0d1802044d229193e0c9e032f01021692c8cba4653833fd98d4235d35e808e6442b828d8123c098f42302337d082406510335096f867db31a846ba311d0a2805e2673d08d74623a1720104e1be7020422d6920a60c9e432821949177e05e2064f81944194c0cb7066f033e8197e054e58a50239910aecc66188e8b5702ff02ff81cf6b465464f834dc61d432780810b4580e6b810e03d64235d104c082704b7a335d194e0cba0d7a343e88c40cd78623ad0e916ac0b5702ff02ff818ac0c57075d03f6915b408d75a1e0156119f68cff43402327c194e0655064f019781974066c1990840884732247823042a58389430ea67f4342f1a18a19b10caa06801a1922b69a02c3be99fec25bd125cd04611ae854002a0815080f8407d603ea22abd15b40cfb433f233fd193e06510653819781a0e0682065d0d05811cc8857048f02afd11f6118611ae848e023021218121e159a188eb3fd456d0ca910bc005e11a022209c08108c9e464f833ec0a8c15660ab08cfb464f832781a0e040842080ace87c703f580fd0cbca11ae8406040702218110e075803a9222fd15b40cb7465d2327c194e0d1b066b833fc12dea07c02ac217205ad4235d1ffc339e4427010a008e2070e4713038ec0e50840019cfa1078675acf5e0a921562676433c4468da1a391a3c8c9f0328832980cd20cfb069b833e81a7e096f59cd22e3c0a8c0aaf5016855985ad2cedc67728cfb43402327c0caa069e03360ce69171e25be67608b8e66350d3a46538335c19fe336012df119e19d4b31c99cd21a79193ecd920bcc093b103e24d684c74346d1a3c8c9f0653033781a6e0d3f08a7228dc179c263e66be1c42665233986723054e45c70311d28ee30ee1a369be7464f820ec0cd2096f4413b31a846ba311d1ffc3358458702c3c1dfe0faf07f321ce566be076a420f0cd91193e0c9e033a019e41a2e040859ba8cdcd1a748ca702a30335c155ea07c5de508a602a60aee82a302abd5de48a9a0413820980bcc093b0607877fc1874861e52df2139414b427be0cd2207c04b7a2d690b90cc6a160e67be5a40914e42f3028dc0c0a064a18ed33494884a32790ca48c9f0653034dc1a7e0c474a74250e40c5c8641060f330793ab8ddb9997219a519ae8c9f0653834e80a8c14390557a6035181ebbca160e39fe35e8acce61d0c1fa1d0c077903c00397d0b2805a146eda1a940d78086f11ed0ffe07f3a67bc39d481f012de8b5a44ab0cafc204433ed0d008c9f032a832781a36066c0884b29b84b7a104808c0848e048f08e685ad22a5c0a8c2abe146c263e576c3310435281af011ec916e484b845b42d142ad81ab606b1035c0376c08829233085d122a4a0e846a95b58b5a87ff03ffc1e7c8731594507a187ff03ffc656a32f203ce01dc81c5e0f3e4398a1e851e8c0f3b424a013900c9cca361ffc0fff04df0ca900e420ea6077d81f541fb607e907c781fa91fae073843f62125009c8064e1953214e00a6a32a91955aca9596841af11af68d7e435281aa01aae06fc0703837980e144c7a0c48b2c003d9228e8147631c2435e235f90d4a0d5706f701bf00e143192463721918a1ecc9e4623c32790ca894e8464f819540cd20690103e025bd171e2d6a1ffe32b044df0ca90606a1faa1ffc0fff079f21cc515be1e860ed2b18d6421048404738c50976ec10a994bcba1502742b683e6c3298467da1a01193e0655068d819b040f8096f48750b5a8dac040887ff03ffc6512079c03b903cf90e6287a147a303ced15b41f3618ba0c7343b1426f864c2b266193f22b6862ec3277553d01d8164dc0a1a1dd50c4758c72c6340a1407b24d83a18958b642b6862ec2a7a18242c9b864de319142850ec7850bb26c8b4121798ff9c3ff81ffe318d03df23dfd0f82c7360faab17618c683b3d142e3dda1ffe3241191823a7c0f8807d543ec01f691cdc8ada18bb0c63454f40ecf47bb21e99160e045a04370149814fc8db746dd21b790d4a06a806ab81af00d7406f0047b248c8234c2d1909340937077da2b6862ec318d153d01d810eec8ee7422d0149814fc89fb46dba1a946d3cc80064560738439922b6953d4c83c1e9eaf13643b3224043d2121011cec1fa1abc8d5f4352835380d620ddb06bd106382a301021258a1cd74557a19a519ae8a9a064f8329c5de48d3a049da35f8583997e87ff03ffc15b43176153d03b191eb407a958e68f57820a842f5425a86a4448bae0086db8a7e87ff03ffc09a031f558f2a3abd0eb88ebe07532c5d8639a39fe1ffe0e76439c2c5d80e5cb18d0733a149808b40a7e46dd21aa01ab406ba13dfa1054423c3ff8086a086e18e00611031980a7e44db81498631c8ada18bb0c645638631cc18ea0c6347bfc18911ffe3192462f831bc639a166a0f7d0b073349062447ff81bf9248486aa02c4816281fbc8ddf0b4112eb1bdd07e907c788f698df0c6ed8c742b6862ec31b942930c62c53f41891632290bd43522353d0d5286a5035401aa80d8406d206db837b80df8070803688633014fc89b702948c65918be063006378273c63308bf742f2017a06282168204a3813c98afc3ff82cd43dfe0c488ffe18c901ff8800c43898c84c6343b242d19156c441e0f78b125409d315c0ec51bc31b6f0b4642f502fdd17f485ca18c0021e917d486b046ab8df784db8136014fc899e436e2353836642399091c0460444f8408856d07cd85ee4966b4247033fd08108ca7044f832e823047235360e8669466ba60350c920c9f0653818201a360d3a05ad2307861dc1ec91eb68ada2cd50f3b57f7079985fba17285fd429f91b6e86dc4352835380d780e17047b2163863fc32fd4046065e464f819a4fccc123808a21182196e8cba464f8329c193c0cd73f3330e862230b46431222ad889d43ff86234073c073d2c4c50b2c050502840399d0e608a4e1880a51d8a1ecc445165e312d5dc331253feb0528052701cc91cceb1250ffa81cc15e54412a188e8669466ba327c194e0d1b034f034e84094062e4308149b848bb10087ff0404d0c9c0708473d23b6d0d500d4f217b30fc5877214a01234310b588210bd839c21cc915b430e903982108810368b070352252302d0c108840dc42f50d4886a50246143d87ff03b681db6872e43b4a2b680c4885961877214a00a540ec658748c2bc3b0c165985ec285c143e0a1a02871724826f2a7a845d0c278619230c74281029d8619e0738420a8123010dc0f4f497521a941bb630d403c8a14305f042f980f652e8703de214280f6495295f310b2f1866221bc39e421bc5ed6bd220d4a1ab21ffc064e614130a142cb0c2f909c809c7039c21054084aaf140d590917020ab0bb84e709fb831222ad85dbc4baa0de84d8a0c488ab606db837580df80a7e42c8218f85fd46bc5614606a446a7a1a940d500ddb037e01c202bbe168209e806090f191af14813116787ff0b9d873d428f82c842b683e6c27924284b094835221a940df810e235e10a1602860f5b846ba33ed19fe8c9f0653819781974acce188eb0851513a19280c72187a1a748ca7067fa7928623a1798179c2a1954f614a38966857802d0418911ffc0ab6183a23fdd0c60073c432702b7c09c858565e508502053b014f00a6c302842b60c0ac606ab06257b90c0b9142c3064456f8bfb8733c3ff85fdc3dfe1ffc305c1817214381db68adf0e5d0c4747ff0c12115be0edb450b828681efe8f6e4b3aa442510762a994810218940c940c0e1526014681636a122188e872e450b828681cce8e664b3aa4425193caa994ae02327c0c4a064a06070a9300a340a8e0add284887ff0c0c41cf48adb0e710ffe056f815b83f643ff80e608adf0f2d0ffe07f322b7c39cc165811ae8c4757b88bfe9161c0b0f02c4018a00fd08ada1809214380a18076a47b32c0500a8c089603048ae78687a9e5834441e49601e2f5d0ed50ffe020f07cd82cd68cfb467fa1a01193e0ca7032a819641a0e0698065d019b03f322c77043301599159e854a17bf2f9617e6a22e85fa82fe44286028585fdaafee039c2be683d944acc6edc2b697f64bf94733cbf99193c95c0554ca327c0c0aa0fe5af6311e5f343d6e0f228730456d010d05fb80f1a42850be643c64311d53fe2b2f467da890d193e0625064f2d4697b901ce15f3407b2428501ef15d0ebe0e1ffc2f9f425a0bd745ebc8769476da2b68188e861917db03b1d0a14076457dda890d0c4a061029611b5802042a4c8193c934d563104e817cc2376d1bbc8ddf435281aa00d540dbf03720373c1c1c0e1a06d701bf80a2088b7021a0ac2129800c6f096721838a584be410a1c050c039723b1d0868148902d022c5d744cbe2c5f1e2f90428701da515b4a74e5eba1d8609682f5d03b4a2b69692cbdf85f040791420f0bda00f78850a0a9487b284370f4f8286028580f64af3a0f790ada503f2cb311cd08d7464f21949193e0ca6065b832fc11cc891e022488be856d2cd9843781ce45e9084b417af210785eb8af600733abd44184c08a70230253a014ce2f3040e9134d0cbd050a0a948e66839722868ce44bd4c1cce850a0733215185eaaaf141bb705a0458bae889743821d8399432ed42a086550324818401a7630ee0cca0669049f896e87ff01ce41cf48730428701430142c072e47332399d5e5405a0458b8ba2511aeaebb06130229c364a2f2e16598118111cc8a67032f24d3461dc32ed42a08655069d914986edabb9c6efc3ff85cea2edd039c839e90e70864e059782b6c5e38abb60284872e9776a26e8236c84e0027101cc90e62af0943529447864f21951193e0655033481a4037d2207c16b50c6e45f3288a86ed81681162e2f035777a510c884caed80e5c841e02a305d81181e12c50557abbc9193e06690e6b86fa40810854e43282194467d432781a361573081105460962aeb6848baee1854f881b85a3217f117ee85be506506a5035501bc41c1c06fe28cf14970e110624455b0511d0d4aa04a5cfc2e77432702b7c09c812e402cb021bc0ed287e8175e01e452558146c048b829f95d902ec543528376c5d621682156c0a3b156bae9d83788484922ce06c646c7235380d5006d806fd92e0820f2eb5864f24d59193e064a0607143e8a18aeb482a32eae89ac06fa440f844120c488db70c7390d7843703d3d5d0c07bc4527010d05d1e044157488ba600f648609044b05d81243a058c0c069f9986db8376c14fc85a0451d90d7855b0206d0d4886a506ad836dc566010ba233c14432857062446b3a4b650d540dbb06efa92882a301824bb0410783fea8669466ba327c194e0c9e032f032e903a414200a1211b6173ba2b7c254e086f0ed30ffe043787ec87ff02b1c15b42cdd07f3039e95c928a7b0809a38391c1e87084352835380d5006b8036281b100dd00d4f03730b951168c8ffe172503b6d59b2079656dfa165816fe04ba4902ae4c87ff0b9281db6acd903cb24818097885961002ad1c82a32e2d85839fe487ff0b7cd5c562df507ff02c1c1db6acd9140f846d80f2c854616ff03db95c5a0f7f495921a940d8a097a425e21288815c38390e1086a5035401b141a9e481a188e95995c270ffe02cb0b7d85c4cacd95be90b464623a3ff8236c079656dfa2d6c0b720b7f058383b6d503e054616ff03db95c1e8a4e07bfa5700364a2d4642aca1895121c12245c0412b3031221b1409748434043708f6c18dc881b54b4a30b9697428ec25648a7e43528db78304822582ec0921d058d06c9421a4938f0ab30ffe028482c1c76dcb5d10b2cb7ba168c8b7e02df0c7f831223ff85aea2da0429a814a00914052a052703d5d1efeadc303cb2b364140e04de04a703b6d08d4aa7a435c21ae50d7491094352835380d500c9e46cf838381b4c0dde064f8273c18dc8b3f4334818f0096c849c02a3013c827b83dba09682dbf42ee014156dec9ba8524ca3ee0c48adb90637231bd6acc3ff81c1c8e0f438421a941a9c06a8035c01b140d8806e8070301b9808d40edb54ff8b69c4dd4a3ee168c8b5b05bf81860097492ce441b096785a3218911ffc2d78076dab3640f2c8489095921a940d8a0db706ed829f9167e8c7e021a021b8239886a646a7a35591a9c06a806ab81b100dc006e8038401bd040108c6e45cb030b80b70896705bf84ba96a32189444869e4a115e046a495986b887ff2d7187ff0b4645ada91b6566c83b6d10feaeda0b2c062447ff0b51518bc0c6f16ac8b5690d500d4f035d036383fc80edb566c814240f2c920614ff0f7f9663062485a323ff809140a4e07bfa141455322d46076da11a90d7086a503720373c0e040571057b22bdd173c18623fb88b2a168c862447ff04ac90d4a06b8036287f901db6acd903cb212f10912043404370206d1a9ead2e435402e7c0e10296946170c6e835321aa51a9c06aa037001ba01b9c12ce55dd055082a48467822c4949a45470195129d08655030892c6821a021b85774259e1ffc2cfa076dab364236c079642460245c5a1e92b31c0f0ab603112311959f22d01435281bc4597086c646c7235380d500dd706ef27fb85a321b1412f4acb842e10b30540d247320b2cb3ca0c48863c063d02cfd14fc86f046ab86de966e018910c448c465672218f0182e0b3f4377237791a9c06a8035b01ae8ffc4189159c086a507071af2855b037581bb69fee0c9cb2660e0c8d5706bb9fe4846ba1078141e1f360b35a33ed0cfc8cff43402327c0ca20ca7032a819780ccc0682065d019b05964239a1b740dde053f231f859fc1aa837f418910de28de6435281aa01b6e0708053f231e863742d1912f484bc45cf817082dc41411037c247808c084614224823ec08f8040842092ca98453040884b7a25b9137c093f454702ddc56341ac51acc86b4435281aa01aae06f1070701c101bfc4c7a11ae8c47562e21618161c0588046d01ce515be04e4097201da90a122c6c467da19f919fe8680464f81944194e0655064f019781a0e0d1b0341032e80cd81b251638a48f80f248408454b015990820081f04b7a14c82304110510bc085602b32417855fc9e49193c86504f9b2327c0ca2041e034081a100f24923e0220a217810ac056642a88abf846baaa7055de2b8615fb01cb9503e2b6108db01cc1583e2792464f219410ca486544f9b253a1193e065106530195410740cb70332833781a6e0cb6065f8336c0d2008e6558c024781cce84550527022f908900449047d823e808f80e665407a2a3816b4893e14f3a3078410c064a142421cc50c0804a0028e013d114fc8da646a706dc846ba33ed0cfc8cff464f81944194e0c9e032f033681a360666066f832e81a741b2504732af5c123c0e674230a2938089208fb047d011f01ccca80f4547024f8410c0731428e029f91b6e8dba435281aa00d4806f106c7145f95eaa33ed19fe8c9f06538346c1a7405960583822bc4f7e86b8435d21a940d500e0e06dd03778167eabd70733a293857b689ba08d921380258a1cca0c48aa65453f230b8cc34890d40948b22168cabb108db01cc10b2c08af13dfa1ae11aec86a5035501a900dc80dcf037881be81b1e1167025e225e9577405b842e08206d53b484ae041b298785a321740173e4b3a193e1a160b2c0b070457811a92420168611ae84b40a5281021193c8652432a253a1193e0ca6032a8183819bc0d37065f8336c0d202b1804732399d149c08ae13dfa1ae154ca86a50270013881b0e0da703720373c0e628500451b0215c410c893b05ad22e1c0964883602cb12ce856f81390560412e4159faad8456c614a5149901021193c86504a742327c0ca20d370342034681a6c2b180575021b81d8cab6a05ad2309d0c920c0f0c3d0fff02a502f6c183c055545938217882d421b83b8c3b1a11aea81f020f07cd82cd68cfb433f233fd0d008c9f03288329c0caa065a032f019980d040cba03360239940e8091e02302118508aa8449047d811f008240ac644b7a25b9151c09be127f08d743b0aa07c565e8cfb467fa327c194e0c9e032f032e8364a08e6448f01128230c147053f4235d52642792464f219410ca49f364a742327c0ca20ca6041d032dc0d020d37065b01a101a340cbf047322478562e0f1a50252a99846ba3ffc13d40455045f223ec08f80ac645470154416b4885e02e303078164e416a0c488c6e46170a229259c85f00aa10624455b012d0247c146c0220a245c09180a7e556721a940de212124363236391a9c06a806eb8377896d4296c0a100a0e028281424236c2aca46378aaa10c488ab6056f84a9c0ec88761452704ab0247c146c06372110514fc8598156721a940de212124363236391a9c06a806eb8377894f4356c2404a3c405dba8fb8623a189155508adf095381d910ec28ec7452704ab0247c0441421a0215828d80a7e451d8147018dc87624320018b90d3c86a0464f8329c19bc066e10432127025d486a5090122edd426c399d0e60872e445709efd0d708d76435281aa80d4806f106c7945f82f20245d54b4a968a584311d0ca4a2c329d10b46549d0a9e1137411b2427001420549807325501852c10c1c2a5a0733aa9e40e5ca7bf435c21a941b4e0dbf03720373c0a008596096721740083215423e6ca4e2258aa866188eaa3e03982142054062a4c0a582183854b40e67553289efc546a872e42f30a86519f68c9f149929e9835c21ae90d4a06a806af0367c1b4e0e0e070d036e854aa29fa188e86100b35218b9404844260c48850044ff227391476041806372a22917ce21de188e85e5031c819280c3c8d37469d2327c194e0c9e068d833fc22121bea16b529f942600a834546a850502848399d0e5c88ae4f7f0c47550189efc0e5caa27431c819280c3c8d3a4e252329c152c083a067f85588623a3ff854328cfb433f233fd193e0651065381a781a5e0d3a03172a8385e7ca859152c083a0ab10c474e25010210ca48ca6069f8a79d0c5c8b762f2306b846bb21a940d5406f106c78459c12f484bc4250a0b1845781cb9116e0e6754fe08b29152c8b1e188e862502f2a1968398a2f380bcc296554e2aa72053a029da14f6aa725116e29dd1ccf29df538f0cfb464f8346c0d3c1cbe16b50c47420426f9c44a2865245ad23298183c8b064f7e072e516521528152c44120d7086ba435281aa00de20dfb08b38bf682a4846780a8c155617de0439040da1a910d4a06c504db04bc8457872e82828399d0872517a53368bb708b3a2fbc0de286f246f321bd10d4a0d4e03540355c0d7006c20362836dc1c36070806ab029f9534c8a0e0282814241ccc8e674397222b8119e902b04ef84ba840da10380b2c0624420c012e9094a8a3b0637219210c1c8946530486a506af01b901b9e06fa02448123010ee8419020c012f11b1c86a806fd8a61c5fb42d190c488c8705cd0bea85a32a60c17d48b9a259d29270c490b464362836bc1b6e06fc04bd212f114fc8bf642e70a5d41cce850552dd06244815a257c0944081b42902a5983534399d52d2840e0df387f95128c206d12cea0d10d4d0c5e228f294d14ae21a940d4806f108b382fe91bf686a844330624455b037581bb606fc05fba2fe922ce85d90379235381bec0bea462f0166094f412300872294708b382fe925d61bf20c4886f146f321a940d500db706ed81bf00e100a7e42d022fdd18fc6c8a15be04e4526d12c52cd712b30df90624455b04ac90d4aa04e1a368690464f8195419f60654020425294152c27210ec3123414fd0c87259d0ffe07ff83fec0e500eb703c301f381f3c0fba07f303f9c1fee07f853ac01fb1522886190959a8959487aa2d051608535030ca90e941c270285a323ff815b42895547101a9428402761141c01af01db685b8447b21424170e08f713a828bcc16ee44121ffc0fff1403a1258509a0ffb039403adc0f9c0f9e07dd03f981fce0ff607fb81fe1510e856e137621fb1512028b41458214d40c320b46431222ad8512a86a50352035780d7806c806cf8369c0db206f10707023d90b708b9602e6012e90d8c8d8e46a701aa00d8006cc06f78385c2042097f043d210f8081c082f04cd02f5c516e89ff45278273921780c6e4483a277863fc3ff81efe850545371013464d838390d4aa2560c320b4647ff0a2550d4a06a4035e01bc411ec85b8447b82e1c0b9804ba46c72363d0d5006aa06dd035d814fc8a3a047f844e01edc8edb4507246585a321b141bd604ba42e60bbb85a3290540b7085cc025d24acc362c189118dc90790c910b46431223ff8156c142013b083b6d1eaea75803f62a1b911ce271902dc21bc51bcc86a50354036dc1bac0ddb03840404c122e048c4f3b0b4647ff0a0e04e0485b8456d01424170e05cc025d21b151b1c86a5035401af00db20e0e06b3036e811ec90130220a23dc0902085a042b0217845e60a7e43d0a8a6d137609ea505f2837141da84a93ab86fc88b3a9d6141c4311d0c3c8d37434e2327c0ca2069e06a3031d831741928a1f43ffc1fbc8adf4ecf0fff07f7a2b7d3c649d6d37a423b811de08e7141289055275c1891156c063e0bd91c4a0df38102116b48c9e4547016f0193e061e452d2673856f819380c488ab6140ca18c0b0ac1524233c23e042ac2184429d06c960c488ab608b3a1bc50d4a09170246036dc1bac0ddb4f3b117d456322a59326c2d69127c8d1b464f86658393280387ff09ffd0e4c072848b3a1bd14ec227584f31270453cfa15b04e009fea0b202cfe168c8ffe1245893ad0adc0adf07fd83adc0f0c07ce07cf03ee81fcc0ff607fb81fb10b708b8702e502e580b9804ba4362a1b191b1c86a506a701aa00d480d5e035e01b201c1c0e1a0366036e81bbc101313de8408412fe0f5753dc823d9087c087a4207099144f8a8a2f028f01e85137613261ffc099a03d0a26ec09928a5b49690b0708d50c0f16f7085613dc8408412fe9eb20c488ffe02420245c09180a7e4324028bc18dc8a3b063f03db947d82cfe1ffc08f6443d210384f4a07a1428f099a8204232793e6c8c9f06570932041f49e710c329e4225b429fa49d686f453ad848801aae24134de90c9f0328832780cfc1b250a52040887ff09dec4f088ff74327043890df88dfb435281aa00d480d8e44510b4647ff09d604ec2273002dc2459c170e0fe64ea10b464378a37990de8a75b035281aa01aae06c506f581bf00e100d56025d2404c0b980bbb4817043884e609bd21ffc0fe75245a19380de2948c4def0b4653ad816e10b9804ba481186c5837a2355c1aac40864eaa86a50352102e85a321b14097485cc091005b885a323ff84de8248b02dc2459c0b980ffb075b81e180f9c0f9e07dd03fd80fd884ba4a1002b680d8a8d8e476da1a940d500509035e0359811ec8441447b8216845e624b40f430b464312223b811de271902dc21bc51bcc86a50354036dc1bb6070808098245d382c6c942ac43ffc1a0e068c034a015a10b928611164f0b46431221728172c05cc025d21b151b1c86a50354038381c340dba06ef0404c122e048c053f216810c90661a09189bea0fca270007ff0459c3f341bc50de886a506ab81b141aac88a214fc85a0463f10d78312216240b1416820de286f24352835380d8a0d5f025d2106043d43ff815be1f9a168c8c47431223ffc156c049c025c893ed178c05e412d2217e422ce923e02fc01bc50de48de7437a211050d4a0d4e03550355c10ac0997042f0356c0d7006c20369036dc1bb60dee036d01ba01b9c0d56040da1295085c98cc02f62103808320436021a020bc086a0a3a112f823ac11ee08fe02410317818de0c77053f2295913cc852104f5013f04c3a263e133c83f1d1f4c07c503a801f881f9c0e3f03b423ce90fc28f4e4887a41a50a1209bb02c8815f815d4268845ed897704d188c9f034f0351c0c5c8649190d0cde069b8132514be30ee361e8c9f066f034dc09928a5f061da1879181e0b5a4347219440cd00ce6069b25c187ff897e44ce8857e02d11fda931b2665867d81a040aaa840842b0219410ac80651033403398095813560a940bdb0aaa055587ff899781fb407e807c701fa94c8698c2188e8ada13260994c4c8885fe05ff03ae80edc9c4a02848c3a846ba311d0b0c058807538158536201a0611ae8c474289014501d2c079a426426c4066f4990931849900887c15c415f68591057526018623a17800bc40f3f43d5226ec09a89126131d0fff03eca1f51221e8ada02c8a61787ff898b44c521faa15b40fff131323ab9221e85910575261287ff8987d0a120ed74887a164415d497564b8ea3e04b71092e049783b990ee289bb09ac898e82a0015040a840555484c8566846ba97b1110c0887073f23a390e8a850902a3026ec4b4e8d1b464f832dc19bc08be452f04c985a7016a00b5225ec43a923a390a8c0ada491d08d74214010a40e408e2e438c2151815b409bb02b0226391a0c86550ce325d512e3a978115b4054a1128a311d0b8c0c1e02b4218b92ec21a121e768f4f44dd88945188e8b8f02e30307809aa862e4bb08ce6846ba14c00a620a5b028481d8909928cde464f819680cbc0cc7022a012204734894538941be705ad22a38181e96fa095804d542f70c2785bda18790d228649064f81a68613c3b190ec4854604dd8969d1a36868e464f8194419f606810334033980aaa856042560159026ac2d6949188c0f373f0ffe07ff83fec0e500eb703c301f381f3c0fba07f303f9c1fec07f8528101f991ffc25041285896403f64245c47b42d190c488ffe055b018644aaa86a506bf836dc1bd60dee128422eed17ac8bd7421f02e1c172c0c5e031f031ec09400a7e47b72245c4ad408f649e9035e91af6a12d46a701aa0105e06d4036d01b4045e8295a120e844802a30182415d4255c05bd82d691a368d1f464f8329c1a1e0d0e4aad06914693a327c194e06850345015c0573c2d191ffc06a4035e0369c0db206e406e781bc40b708b8705cb02e5c4a46843e129e83db9141c250f076da2c1c0ae2081b4417857c87ff02ad809400bd7440da37bd0df2840e0417810d408680d4e0355023d90d7206dc0360828e8452a0a7e476da142445368a4f04ffa8d311a043ff8156c1420076da14244a1e84a005eba206d1bde840e021a0353838941be7047b21ac816b484414547236287ff03db9400688f748cb056e021b04bac156c06b106f7093f0220c3ff80b001f9a156c1013464d0383917ac86a51bdd099717af2433435281a900d7806c806cf8369c0db206e106e301bc41c1c10131245893ad10bc939e1ffc0fff07f78459c3fc42d191ffc248842500206d081c0436021a810d049600ffb039403adc0f0c07ce07cf03ee81fcc0ff607fb81e8511ec85b8451d02e1c0bb407e642c003ff8498e0edb4284a4b4895e28a550898043e035ca1ae91a9c06a80360036980e000dba0483a29f92178858e052783068139e279a38941be705ad22a391afc2d190c489167456f82ef8178e0636039301d641e0e07cc07db81fc01ff407e547ab23f5d0f408bf74a1002b680dfc9100076d21aa80a120b060e2506f9c1bbe05a042c8815184918854a05ed958591af8b5a87ff01fc822ce3f9e168c8ffe055b0911022ce05b847fd81ca01d6e078603e703e781f740fe607f383fd81edc8b8702e502e58172e09ce02ad01f99141c05801001a239c11ee0ffe122b83b6d48ca07ec42b723708623a2b6845e61c4a0df382d690c10061e4324819280c5c8d3f46530194820444af1087c2295435ca1ae91a9c06a806c3036e8488e8535040da129524280435100d0a5691d78a7e86530d3f82cb05a185a3218911ffc0bc7031a818d81fee8adf05fba37e91bfc8d4e06ab836180d680441500d84a587ff03ffc1ab606b1035c035fc0d840d9706db81ba81bb60deb037e0385848408ff747f7a193815be438a1ffc0fff11e1223b811de048404738904847fa07f848b3a1bd11aae0d5623990b464312247310d4c8d4f46ab2245c09180d4e03540355c1c360708037a0404c0b708a7e42e502e581476064818dd0ffe11efa15f847bc8a2f11e2011050ad80adf039403adc0f0c07ce07dd03f981edc87e647ff02838160e0edb42a3022580c12121d04ed26c9419dc917a0ab32163467f23da11ee0245c53f4404d25161c22168c8624429d014d40868048c059fa31f8103686a646a7a35591a9c06a806ab8386c0e1006f40637216e10b940b960c910ab60265042e87ff03ffc45200ffb039403adc0f0c07ce07cf03ee81fcc0fe707fb01fe145d288f703f3216011d74113046b41478252c2d191ffc061905dda2e1c0b940b9605cb88e75141c0505028483db91efe8edb422601168467c3ff847140edb4944a15b8160e08d64235223f811fe044c0252a60d5105e099e46a7a84b50d5009af23790ffe055b022e846fe856c056d01fb1086c081b435328dd46a7c3ff8156c236f420708bcc103687ec43532353d0adc0d4e03540371c0dc4055a02ca0ad78e2506f9c16b48a8e11b1011050adc23184250028e8464c230411ad8a7e87ff021680f42943906078311d23c05e4a0c488441518c28ce846768a4f11a60241d09e009db063f827fd18dc86d446a70e0f82cf0167021788afa435406e983532353d1a9c06a8036a042f013fe89db120f119e097121021151c440e465e8a6e0c48843502948206d1a9e86a80384042f018dc890742780c7f836d236d91a9c06a8037281ba4259c8b3a02b8857c84178206d0d4c8d4f46a701aa01abe0d6f06cf01b2810f4845c44bf0149826e412950a3c099e5183220bc103686a64354a35380d540d5f06b781b500da2087a422e22738135e13fa45fc0a7e4809a2cec167c0e0f46a701ba057d426bc12fe86c94365235380d5006d4036d01b40453689ce13ff0a96041d0156119f68cff464f8329c0cbc0cba0d7a10d285a323ff811ec8d7a46bda1af91afc8d4e035401aa81aae06d4036d01ba01c360d4f0368037981b2c070a02dc2404c0b940b9605cb81f9945282295076da14244580206e448ea243430814a38623a102144a286524308032981a7e18ba0c48840e09e9020bc12fe22a20220a8aad455c8535114da293c13fe8c6e4277031fd0b3c059c15f50624453f228ed15241891139c04a544ff8267945360a3e06372165432442ad8085c84a002650273814fc89ff0623a3ff814ac8f7f43200818820442c1cc1ac3ff80afc0b060ff30edb831223ffc177405d908b3a1bc91bcc86f446a701aa01aae06e806ed037d81af606ca038403558202618cc113b023d90b12058a07ef22b7c2d0423ac44e4851e1006a24287ff8894008828ade056f83fb80ff20e47075701e040f9407d903f703f1d0b000fff112f03b5d094a844c227108ba02848206d081c041904178129514740a7e498d089450c1c058415f514e808110481040da29f9449086244647040b8086a2faa087c2fde0ab085554d92a2a38ae048158623c21684cf41bf142b837ee10368571020c8afb82740889d22ce8bb70378a37990de886a503540355c0d8406c506db835ec1aac0a7e4d78888a50a3c800e094a102c09750a0e07ff887c81dae884611020832944300a7e46dba36e90d4a06a80352036388f742d19441e097a425e21704205a86a506d781bf109941b150d8c8d8f4352835380d5406a4036c035d80a4088ff227121f34250817a412f486c54363236390d4a0d4e035401b200d980dfb05fb22f9c12fe043e099d217b168d0b4647ff886dd106e1af14f9b01a910d4c86a946ab21a941a9c06aa06ab81b141b5e0db7037e01b500da206f4053f22738439ea1d102dc217c017ec899604bb240ac0f7ca15042b704a102f4a0db846ba3ffc4194852042dc823dc432c20ee03df22d690810854a02ac233ed185c0c9f027f227f90cac065e0253022780828843011cd0fff10bea16e442fe219603df286b043480a7e46dba48286dd42f9c12b604bc4362a1a940d9006ce04bf04dc87ff81ea5432604bc44af8206d0d4886a64352835381b5e0d5f02902239c43d485402b801b2542b70fff0362a1b190d4a0d4e06af0367c1b4e06d804e70148111ce08f7043d21060105e09fb03df25700364a8522094205e941d50b4650652857814fc851e10b7a17c00b7086f1437a21a941aae06c506ab11ee85a32858812f486c5435281af00de20e1a047b216e1091806160c910549241f20cd44cb01a940df82fda1b6e8dba4352a0d0846ba7cd840de0408454b011480ab08460467da1238193e5222188e8cb7465da327c0caa0d1b034f034ed027c70fc16b4840842a502f6c12ae061202ac2172519f68c9f0d290b465094a1a940d8a0daf06db81bf012f484bc453f217040a408bf6447382f9c0830081b443d21a991a9c357e168c86a406af0367c1b4e09ce1086217041036a11005fb2846c14fca10f1b75210d43632363d1a9c06aa036c035d80a4088e7047b823fd07dc37ed0d500d8e020c04bc87ff8827812f48a7e43632363d1a9c06aa036c035d80a4088f7047f8206d0830082f04fda0f3831223ffc17ce0c87043d21060105e0500046781ef91dae8a0608ca21a41387e8655032a1b2584bd21b150d8c8d8e4352835380d5006a4036401b301bf60bf645f3825fc4058133a08801af143522353d0d4a06a806cb81bf00d942016099d0d4e0d8906a806c7082c425e4265817eca0b128d520ac106106bc412f484bc5061a1a95058c1b08252c2d19156c825e188e8d1b468f2327c194c0665066f032fc19b60d3f049f0405d0c5c885705e7208685a321a900de2081b425885b885a322ad80d8a86c646c721a941a9c06a80378837bc1bf682420a3804a0053f236dd1b7486a5035401a901b1c1af112f506a446ab21a941aae0dee037e01bd00bd805b842f80bf6868da1a41193e0655067d819503fb8155a099284c844dd84be820d081b8623a4425193c8652464f83298ac9426f8127612e21a36a06c464f8cb787ff81ed10a0c816211ae841e10378239908a06bce123c0460422904088e1fa247808921186168c86a446ab21a941aae0e07037a200a864f219490ca88c9f0653019541a6e0d3f0348204f8ffb88f687ff87f603da433ed19fe8c9f06538346c0d3c0d3a1025062e84df012e112de893b2ae5064a061da18790c24454e168c8ab60370837180de2055a056ba2a782dc442f414340441497204ba41acc88f64354011300d74235a0858158a0d5035ee0c48852a0647823d92e0c168615b4153a0d78806e0d780e1a0fed88f6864f0195808108a96229f0d3f4653065287ff032781a0e0698020422f7c152c15a210b4800e1b340dba04cf2802c53f42fd917ce25fe11ac86b8435d21a940d5006c806dd025fd135e29fa0a5225fe0b7086140c450afa421a12c8835286f1845b081b835e0473047b41aa01af6569a1b2e86cc4352835380d4806b93fed06a803840c6e822708d6822b081b885e88d6826f025384b7c1460137c093a0e46a5a092ada866c42af019543fc6068005ad21528817c58d0235418485ad422bc2354346d0d208c9f032a833ec0ca8102f454b040882cd064885830ed782948c6e87ff872f41dae89260f86215b015bc07ea47e3a7c50391a0f3e4f9b0726d19f6867e467fa327c0ca20ca7032f0341c1a36069e0349034e83f1c1dc603d4a10f8fdcc473447b47ea03f6c853a3e591fa1451f0311d0c48886e047b235f91aae070a0637219000c5c864a0607061e8e1a235ed1afc86a806ab837980e147d3e1ffe1f9846cba1a940d7808f6443701ea539ae10221ffe099f424e012e109bc07a94fc7a1a940d7870d21b6e7cf211ae88f7042d0147811cc8fff0f9607dc83ede8bda02fb0700416b49be902a501ea517ce0c4743122217809b0056844cf22c981b2e862e4352831bc82dc1bd11aae0d563e7b0fff0fad21bf11bf486fe4352835380d5406c8070701b301b761f4f04cfa26790938097f44b7226bc081084a93bb51f400fa782fd93eaa86a53ea10b4643610365c133e8b7f094906a43e7b0b464623a18910bc805e902f5016e118dc8b87032002d690c5c849e0547018285bdc1c210d500d4f0da6840887ff82679135e0a7e4b8a0285c3df432790ca88c9f032a833ec0d20055942ac22a380a942d6a1ffe0a6f029e0404d0bf40e0e4707a1c210e1286a506a701aa00d54171406cb81b500da00d9603df22679139c097f44d7011684fdc19a50cd88c9f032a832780d00726e11fc196d119f1dd80f40a239c11ee1efe429e0404d1c1c8708435281aa01a9e10bd0918922d8d73a7b283d821ef3437e237f90d4a0d57035201ad0217a7b0a168c862447ff87a9c0bf88bf742f2016f81f8e85b845c3877fc1e7c851e02f507b59217a88ce03522353d0d4a06a803610365c1b6e0dee036501c203b4e29fa088286b1435921a941a9c06a40364036180d98081b421a812908bcc1bc50de892af43528355c084006b106ab048b89e847a883d748dfe49212355c118e06b427a10b46431223ffc3d4e04414358a1ac90d4a0d4e070701b3036960f3e4a4aa2d190b940beb02dc22dfcda643ffc36c2885a079f26d24e46c18911ffe10bd4467011940d488d4f47e3a1a940d500d7f06db81bf01c2c07080d14029f9191c0c6e463787a14120e96c60db0a3cf90bc81c8d463fa1810c06c2c5c0c1205460575176087ff878813cb090bd421001a910d4c8d4f4354a35591f8e86a506a701aa00d540d5706cb836bc0df806c4036a037d81af606ca038401b440de808f64809827383cc21b4b1e7d0b4647ff84f4810de097f03f5278cd3c5a85ca09650fff055b074450d4a0d5b03588365c1b5e06fc0220a774d0d500d4f036801b541bcc09ce0f0a078851af486be46bf235380d540d5706fb036580e14081b421a81060086c042e44bf81fa93c669e2d1f8f0b46431224b8017f4962e02f5149285a3218911ffe05ca02dc22fa92e28162e4643832380f7c853809fd1d0d318b1dfd0e88a1a940df81dd343540353c0da006d506f3027383c1e853c0809a63150e148d571afd0b4647ff817f117ee85be07e3a16e10b980b96040da10d8105e07ea4b8a01ef9142e27fe137c093a36af0b4647ff842f50d4886a646a7a1aa51aac8fc74352835380d5006aa06ab81bf00da80d7b038401b440de808f64809827380bf88bf742df016e10b980b96043781224122e07ea428085c503df41ef9142e29fa081c1d9c0ee28774423aa0d7b03841d0f87ff842f51a9e8fc74354035ec11ec8fff0e6b24f480f5284de258b062447ff8239c11ee0fc74ed3242f50d488d4f435281aa01afe06c206cb836dc1bdc06fc036501c2020261ae745fba233808ca05e40db0868a0120e8a7e463d868d463744bac0d6206fc0220a6d85103685e406a7a2fdd0d504a36168c8fff05ed0755111ee12af0ebb0723439ae1c01079f21ea510b4051e02f9017d00b7087ea42f48760c383c0b5a468da327c19f67272168c8fff05f702dfc1f8e9b4c4b8a01b310f7c8d4e050b814980db829fa11ae8b4647ff819a50cd88c9f032a819780ce40d1b0340023993aba05b842dc82d6912ac1d5e03f5217d00f5284de05238217c26ac6d609dc43ffc0be405f103d4a1fa909bc094f02188291c26ac3ffc39c086694335219b1193e0651032a8197819b40672068d81a500d3c0cdf03400742c1e7c851804df024e83a668de6437a21aa01aae0d7b03840355811ec9013085e874349724235d168c8fff0e9082d690b7205e602dc21319099285f1025f2215c0fd4894f021881355148e239a170e09560e8ea740485ec311d3a2286a503588110510bc08560ab6a132509aa8bce0292062e835e03838318a9013050f8285cb08c2d19098012af04bd873a00b7085b905ad2255810368fff03532353d0d528d4e035401aa80d8806d406bd81b4411ec89ce07e3a2a6836b005c943f5218380c2405f403df212c8142e0a4e09fd0fff02f9017c40f5287ea426f0253c0862269e1ffe1cd409578700416b48d1b464f833ec393e84de257b0fff04379c9d87ff86fa412ac07a945f3817d00fd48fc7454d86fc9193e0694034f0172510368c4743122353d0d5007080637231bc183c18ba1ffe08ba0e188722d0a320449048f01185196e865c465d2327c0ca20ca7064f019d01a360cee066b833fc391a0f3e4e4d872590810840e09578700416b49be903d4a17d00fd49b581f8f0fff02b602b780fd4966b1f8f0408420704abc38de0b5a424f025b909d484a909cd09be049d04b887ff86db437c01b0e079f270fc38921c664207071fc16b492af38df049e025c225b90a64052e02548104808c08cb7432e2327c0ca20674067701398182c275a168c8b8702dc217a425d606fc05fba404d23aa1c22168c9c4f05ad22e1c081086524653032fc202e8484047b21af11af68d7e435281aa01aae06fc06f301c280b70901302f48bf7824f012e114cc0608030f26c4069bc3ffc38780b5a424f0700509708de6426f01aa0386a1ea611ae8d1e4e109be787ff86fa40f5285f403f5270cd38043f1e1af6086e11ed0fff0df98fc787ff823dc09221b6d079f2216837c01bda4dfa070307e3c2258230c327c0ca2067406770139827546e71194c048e27210b4647ff82e1c12ac1be902dc225b90f5285e9024e06d311b2e86cc4352835381c1c0dfa08099b2487ff86fe5361c1c010dbb825bd09bc07a942fa01fa915b46ee6168c8fff02dc812780b7084b842f9013783d4c2d1937ca1bf302dc216e488246f04da3c6c401ffe0669067d86fa40f5285f403f522b680a94156209bc04a812df107b0d21065408110fff05c3817c436fc8ada0fd50fff02b602b780fd48fc74ddc9bbe8de8a404d1c1c8708435281aa00d620d4f0d7b844187ff86f1c368e0441435a2355c1bfc0bf742fe26ebc7e3c6f04376c05fc437e21a940d486bde0de88d5706ab1af78dbf210210a940c9e484c05588a52a33ed36ce33fe1ffe0fc74dd782fdd1bf686a806ad1af885a3217900b7c05b845c386e1d361c1b9442990299837380b5a430401278151c061e45bda1a710ca21a4a1a368d1e464f83298196e0cbf02302227c80bc6d5d12de849e020902d691a368d1e464f83298196e0cbf02302123880bc3ffc36fc8ada03f5210e00f5284de0daba127888241021193c8654464f8195419f606902cbf0fff04ab0253c16b487a9468da17d0193e07ea467d9b5884df024e8369684b84334a335d193e0ca7032f032e8d7ac1460dacc10c826ac3ffc10ac085a079f21460137c093a09ad84b8849d04c9856d14a5825c219a50cd48c9f03288346c0d240b5a430402a385bdc103840dc14784cfc26f812746c4a179c0609301b0fff0378a1bd10d4a0d5703588355808828856042d03cf91036851804df024e8081c043503d4a1021193c8654464f819540cd20cde0348012d9099284a802f30b5a85a322fe912ee85c1094b083a081106244aa902f9c63742ee8143c1af002fe22fe910368418025e21b151b1e86a5035501bc41c1c070522c904b84334a327c193c10220cd28cd7464f8329c193c065e065d1af68623a1460137c093a025c219a50cd48c9f0328819d00d3c0cee0273018b9181c275a082a1092082a206e08109017444f81238230418546374108440dc1a911a9e8d56435281aa01aae0e07038401bd098f46b1d162e0480024106b5c088297670d630caf0340810b056342d190bf88bf74324216f80c2c16e21ffe0837042303c9d1f8e854602c0018242ec0919e0a3e85881155e8aeb15cd06fc4bbc11008d5221a940d4806ec085e86aed1bf68dfe43540355c0d7406b4224b0fff07e3a6aac262c9aad046b21ae90d500d6606dd040b80882931a02408a7e847f04bd8220c3ffc142e07be440da10380b00159908110b46431223ffc0d6206b806bf81b081b2e0db706f701bf01c2c1a6e0220a508010ac085a047f0120410bc0f27479f2235908d0851804df024e80a6c0a170917248c426e886a646a7a355909a00d4e03540355c2ada0d9e036501bd0096c897e02530137117ce05f20637216e12aa48b7e02f40c7f846ba311d0c488fff041b82118217a8f2747e3a353d1aac86a806ab81b280e1006f40d140684c14fc9a350290831b918de16c6079f21460137c093a025c219a50cd48cd6466ba327c0ca20ca60653819780ce80679068d81a7819dc0cf7069d0405d0c5c8649029a21214347204e6030489d68308027d9186e84aa22fd0b46431222ad818bc0c8e0294817f117ee897f02df012900bd8885a13350c47431223ffc147e051e063723cf90c8009be049d012e10cd28cd7464f8329c0d3c0d3a031721928181c05800c3d08d74623a3ffc0a700a17023201ef9175c17c90483a215810b40f3e428c026f8127404b84334a19a92ada8c9f0328813400a44094e032f019e40d3c0cdf09ba2405d0992848605e7027d90c2018ba188e99db0cd2217800eb40f9a03f88647c32a690bd43f221a910d4a0ddb02d0a168920940591058b82178ac2418910ba219c6423d014540a2c0e9a07cd823a8323e19ce4423058d83c7451cd096819c8053f236dd319236ea142e0a1f2c8f06244cdea16240eac05a24c88a14381e4c8bae1f8d06244cd48647c32a68846085ea1a911a9e86a503540376c0df80d7b02d0a168921c405fc4caf2191811ce42f231cc84e80c38a2eb83a8c61343124653432fc844604470223c08f00479075b0102408ec074a450b811a50d7086ba435281aa01abc0da70707036e81bbc0dfb02d0a1689330a062444ff229f90c880c7e18dd062446478149818dc887a463d82b585fbc1891323e19580cb6214540a2c07b9450b829f91b6e8dba435281aa00d4806ba085e811a908b0206e32a68846085ea1a911a9e86a503540376c0df80d7b02d0a168921c41922047b263e912340538050b8287cb92418910b120f7b42d12285cc88c50802efc6542090463ee31f48a17050f961d84f5064cd0a80054102a103a781f0e0fae07db8647c32428837085ea3e990d4886a506ed81bf00b4285a2482501644162e07d4456d042cc817c633431cc191f07b381ed81ebc19214423042f50d488d4f435281aa01bb605a142d125ff111ce5db62840177e2b850624455b02868322205a142d121628321e88ea0318863310db88d4e06eb859086eda60e86ef4189131f49732051d016850b44848202c7063ed217a86a446a7a1a940d500db7037e01c2014fc90e206478c6e88dd12338b01016850b4498f5085e9803831221a911a9e86a50354036dc0df80d7b03840438811ec8598048d031b918fc29fa0c48844604470223c08f00479075b01d2514340469435c21ae50d7486a506a701aa01c1c0da606ef016850b4497d54312231f80c78279a09d063120c488515028b0a7e835281aa00d4806ba306b12e411ed0624430c862c50b1207560475816891bb686ee46ef21a941a9c06a8035201ad80d7410bd040da113889146235092c092e03a103bbc0efc0f070787862982840177e30190c47441b82118217a8edf477ba1a911a9e896e435281aa00cd28cd746ed8327c194e05a142d121a781a7417fc4473842f10c8005802b2118510c388621d1f36078e442314738c3ba5cc80b448b170bbf221181e5c0e8703c901e410c12058002a305d81233c104a2917160202d0a168930e488462ff91420301904460447011e01d6c0409023a011d80e88850e0423046bc11ac86b8435ca1ae91aec86a506a701aa00d540d5e0378838380db00dba06c78459c25c01362053f212f109b221ea096817ed0c2181d44c22c1ae10d7486a50354038381bbc0dfb085c05a183e3180c89758db78312260d10a2a0516074d05c9014fc8db746dd21a940d5006a4035d042f4245c11aa0c48980c422101118111c0e1f03aa83ad80ebc060902c0015182fa88b1702c6016891bb686ee46ef2377d0d4a0d4e035401aa80de20e0e070d0385c0d7406fe0234a14d80a70180d0ac781d192d8c0c6e42ca97908bcc0c478c05058082d0c60202c04168a2ff810de0871060050a7012e4097488f68bfe823d925d285362e4909162acf0624455b020dc084010bd43522353d0d4a06a806eb035ec0b2088f6463f02468b82c239c08e808ea0b99016850b44890602c705de92fbc06244be9a4378191e10e221ef0624485ea1a911a9e86a5035401bf00e1010e202ca8c6e830497c68bbf039680e6c0739039e039ec0e1c17b142ca85f15162e060902c001518bbfc311d0c4885a246eda1bb91bbe86a506a701aa80de20e0e070b81bf818dc8c6f0b6301cc50c12058002a3179982d0a376d0ddc8ddf4352835380d5406f10707038681c2e06fe0623a18910c12058002a305dfd162e058c0bc8031b92d8c07314ac7a19a519ae8c9f065381a781a74062e4324861e85a32311d0c80062e434f234fd193e0ca6069b834781874860e03090192116b485f002dc85b88b2e97608b99016850b44858e2ed90e6f4b991776835281a9085ec16850b44858e07e785db1217a87e506a7a1aa00b2a42f221bc10d7487101a940d78425e0d4a0d66435201aa00d74163408d106511a7d0c474baa050e40c3c8649031721a791a7e8c9f06530343c0d0c566a1a6e959e0d390ffe07fd81ca01d6e078603e703ee81fcc0e7a47bfa1f992e68883b0204232790ca48c9f065301a441a7e05800623a570129d08608024f02a3816f6861002f2862e858385ca11bb68dde46efa1a940d5006aa035201ae81ace10bd224b0ffe02c0041282e281fb21ffc0fff0b23a20dc119c171307cf01fe11cf490bd43522353d0d4a06a806ed835ecb7442b68b3ac18911ffe0ab60b83a317c0ff4873e485ea1a910d4a0dd606ed9621820a9705885f0ddb87ff85971217a86a443532353d1aac86a506a701aa01aae0d9706ed81bf01abe06c406cf035ec0e1006f4087105bb01e4e878e2dd105d117f50fff0b7381ed11ebc16480b430fff0b5f83fb81c8e0eae03c081f281f2c07ee03df23f1d11ec8bae02420235d1ffe085e09e901ea509bc094e0291025bd0cd28c9f032f033680ce408e64269225ed0980085726e90b4642f5031fd17ee8bfa45bf017282dc418910b4285a242c882c5c2d6685d102fe22fe90c8c0c7b0b1b0c6e8b5605ac11f3459222d5c8eef2c911070471b16aa87d324128abd42d190c4896484288828b80fa208ee03e3241281f1e8ada042f021ec10f484d00b45259dc09b885f205f5816e1133c05b9079b226f8127404b84334a327c1a0e0d1b08288b5a85a3217f117f485f202f2016e12c5c0f36428c026f8127404b84334a19a9193e0651066d0337c097c131a168c85cc12cd166a4325030380c3c8d37469d2327c194e0c9e067f852942044311d296086100309018b90d3c8d3f464f8329819f60d1e02aca2a385ad43098b1043ffc1cb40e5e039a01cd40e6c0739073b239dc1cf6070e03982399d1ccc8e6f45d704bac1bb605a14ae70165847b418911ffe161d4288838d81d2e0eef07c383e591f340631039aa1e391ebc87b94583858d5175c1f1a2c6658aa08b2206e105e148902d124ba90d4a435e168c85e905fd22dfc4cdc2178b13c1650086c522a2a4406a4040da1038086a15d10f4b05900b45060902a3050dc61d418911ffc0fff055b058451fee863007f7a43891bf486fe483992a287ff03ffc2c1607f8473d25704a9342d190c488fff0af8a2d780b62063203fd257fc39f4376d0d4a06bc2a490b070a9221af11af486a506a70376c1bd606fc06fb017780bf893d208250bea87ff857081cb40e5e039a01cd80e720e76473b839ec0e1c07304733a39991cde8bae2bbd091611ed0c7b0b21108517f50b070ae7023d90b2c05a146eda1a940d48085e040da103808720732426f025380a4452f60d7886a506ed8168920940b17039c22b680a8c0580030485664ad2456f0ab3c122488fc195129d08655030912c684578116488f4311d19f606910a52815550810854a03292195129d08ca6032a818401a7e0690031722d69181c063a024f0b7b845788f686ab8dfe820422a58294a918e067da19f9193e0651034281a200ae02b9a188e8c9e4329253a1193e0ca60308034dc1a7e14390c5d09be049d012d9095204084ab9232790bcc0b7b464f869188a185688623a2efc0bc20fd642a302b68157c90aa159f0d16432a867882a0015040a8407d442c002b682166155615342d6a095204aa2209040846572327c64f419a50cd48c9f03288336819be43e21ffe152c42bf054981fdc0e47075701e040f9407d90793a1ef90f68951007ff83f1d2a5c08f64959954e884c856889c7066985a3217f117f485f222a30fff035881bf00882885e0437810d010dc048c042b01ea526e8881b426f025380a4404c00353253e01a9c0408437001ba0107614c004b7a2be90cd2860e064f853c019b445e21ffe0ab62a170fff0a93a54983c0c18240a8c52162a388b070a918547847b41af10d4a06b5035c01138234412300868522a1ffe0fee03fc8391c1d5c07ca03ec81fb81e4e87be43da2543d175c3f1e1ffe0ab60a79023d90d788d7b435281aa01ab606b106a78110510bc081b421724f48081c04c003d4a1378129c05220204219410ca4865106530339819b645e21ffe14e61f8f06724673a327c194c0669067b025bd103c27da193c9451295b0b46431223ffc256486a5035881bf00882942a042f021bc091804340437021580fd49374456d0206d0d4c8d4f46ab235380d500d57037001ba00e1006f40a6002be90c1c14b04637831b9190e061609678bf785a324b20290c154208108c9e432821949193e06510653019a419cc0cdb025b21349127425ee294614a502042311d193c8652464f832981a6e0d3f293906490c5d083b054b05588623a33ed19fe8c9f065381a781a74062e43248c3b856d01524221215620d50379a0bf88bfa42f5017a418dc85f00b710669464f833680ce445e20d4a376e25c41e460b4292eb1bb7065e11cd085711cd0b9b0bf908d74a27051f428fc08e6444301114573c2c68a3ac343d0d108c9f032881a780d3851220c9248ae0d4a1a920c1208970ae90624428a814580fa4078e4287029f91b6e923c1b750dfb485284bc85338c3b88b39362835e235ed0d4a06a803628353c1bcc1167240d081b435221a991aac86a506a70355c0d8a0d5f037a021dd22ce095b09790c9f0325034dc61dc19790cc28c9f032a834dc0d421439229d06a4035e0206d087423da193c9356464f819280c0c0d370c3d0db706eb0376c25b829fa0c9406060c3d0d37469d2327c194e0c9e067f942b8334a19b1193e0655064f01a0026b01022277293bb02a302c1c1ffe07fa07cb039d9283e0f27428712bc85d701420a0e442f835c43ffc156c0fee03fc81fe81c8e0eae07cb01f641cec844149f901ed1143412e4047b2490823b01227035e235e91af68d7e4352835380d500d5706ad836dc0db406e806ed037d81a9e06e603850404c085c93d2040da147008324c8209d013e9450b84b9011ec86bc435281ad40d7049fe1ffe07be49f2221bc086c447a1ffe07ea456d04e7027a407a9426f0253812de84b6441d81278081092c5032a215550caa054a258d086e021a911e87ff8239c11d4134e42810285c1434050e029e04d40271a8441442d04e2c10ac137749dca4eec160e0f2745d713b787ff82c1c3c0c2c1c1ffe3f1e1ffe0546058383fb81c8e0eae03e501f640fd48f3e43df22b68137c0518049d04e70097084b6441d8253808108c9e43292327c194c0cde066d90f88334a19b1193e0655064f01a002212156623248b5a467da327c68dc3298197e239a19f68c9f0cbd0fff05838e768220a2168086c043809100217810ac081b43522353d0d4a06a8037e01c2026c485d107ff84ddd26ea0b071e4f0fff058387b4858383ffc1e7c87a943df21460137c093a029102538096c866943352327c0ca20672066f8135521561326168c862445fd217f10be20be622a51359098b04c9499f066a889304d2841d81530557c32790ca48c9f0653034dc1a7e453a1ffe0b070ff50b0726730c9f1a6f0b870b710b4643122459c17f485fc42f8816e10bd005c10637225e91c1c86a50d8b065119bf1167025e248188e7436e853f43ffc0ff40e764220a490823b0122d4913823f8090211d343528233d08320435036c81b901b9e06ec037d038380d7490130354036e814fc931a2637115005fd245902fe44c6096741891191e2cda168c92fd0c490b4643122446825d208f6497b0110525e211d802408474d08d4922d420c810d40d7486a5035401b641b9e06fa0707036e815f48a7e4322831b914ac8c2f02dc22fa80bd02fde1acc92ec4354011640d7411aa0882922e447f01a91239e235a0d6286a50352081b835e21a940d70046a4417911d8473822bc96b42b680a921556168c862445fd24b4c2fe41891156c12a60b410ab6035924a886b3c2ad8256486a52539063e0637214810be005e90b71057115f70624448d0191814fc863e18dd0b4645cb855083480b5a867da1a01193e0655064f019b00810883b04a7896f87ff03ffc251288e7095383fbc0ff084340958a1a940d48473224049167437a2206d1aae355a1c1c8708435281aa0246a480a09124a9618fc16422518129d4352927d86a701aa81bae0ddf02c805a0855b0356c0d6206b5035c036dc088288cf421a0245c085c881b42272353d0a3806a82379070820270d7b43540353c8e64490824d61227093d249f90d4a06b5035c048b42396044e119f06bc07070404c160e48aa1ffc0fff07f781fe1247008f64916a1a94247c12124220a363d11fc06aa06bb08cf85a323ff81ffe12310809849541fde07f8491721a911aac86a506ab81b140de8116704bd212f117f485fc42e0817382dc4492c11ec924846b32359d0d5006aa035d0377c160e48ce0d7886a5035881105105e0b07088e845d52462404e0df891af435281a9091741ac51acc86a5035401bc41b1c484a1af691f44354037988b3c31f82d0423590900168a0e1086a806a7820bc40dc1ac40d70467e0c9418ba08d486ba435411778378a37990d4a06a8035881ae01af646820de88d5706ab102e846ba32790ca48c9f06530343c197e0574458d08e6822c0257c4ffc459c205a12f2228a377a0a12083a08cf05588358a35990d4a06a80352036380978895f1037083a04530460855b0356c0d6206c506db811050978897a448b840b11a9e842e4354013288de41af11af686a5035401b141a9e102c0979119e0557a20e808108c9e432921951193e0ca6032a834dc1a7e069022b1069e469fa327c194c0691068f02d690bcc2dee0882843608e9911e83540353c40dc23f8103688cf435221a9435c412b852b414a053f410d040dc2ad81ab606b1035c01b14088288cf447f023d9085c8d7b425001aa009748d4f2059070808098a7e8220a1ae90d50359a0d1c2d6a1ffc11b244e3013903cb43ff81cf489c70e610dfb435401ae8119e8446021501bf11bf68dfe435281aa01aae06bc035d01ad011ec9120119f0c47467da33fd193e0ca7068d81a781a74114e4313115782e90b5a82c6062e82aaa15590bac083b22090c4748b1215550bfc0bfe067fa30e9194e34ea088286b1435921a941a9c06bc03600241c47b418205ad42b190aaa86824328867e84bf899a84bd84d286b303778831c23d920c488fe06ef2451446b4376d217c23da0b428dde46efa1aa00d5406ba06b3912185a321764176e16e2168c91370c490bae02840155519f68cff464f8329c1a36069e069d045390c940c3b430f218440c0a2d6a18dc85e80b71112a168d04a908290c4748a4818b90bfc0bfe18750649060f8c3b86a7037d85f541aa035d417a06374341d0d088c9f0328833ec0d1c055542e9017505ad431dc0b8017b22256206e226205b845cd017c00c408c7718dd0b464312217000bd0062046438c6e841788cf85db017602dc4119811fe29fa2148337a088288fe040da20bc2344235911fc1106105e08f6440da35ed0d50353e0de28de6435281aa00d6206b806bd8110511ac88fe11ed0c9f19bd06f146f321a940d500ddb085e05a0841d8408842d08f685fba17f10b7c17b208108b5a432a2195434841bf11bfc86a506ab81af00d6808f642410441825f04c583122417086bc40ec207c10480836241bc213c10a108692139021ca43661376135212ac10220d7806fa047b221b85f54235d0f9807f011cd0b46431222f18178e2fde1bfc907346ab812080d681106219c0b070b430ab6035883758088284820b2108d747ff01f381fcc239a11ae90ca0473238dc864c3918160e059602ca81689217886a806a7842f421509097437e21a9435e4108040dc18911af607082081058e18dd05a245fd217f118f6064618dd0cfb433f2327c0ca20d07034101595157c8bda20e90d07464f8681858390a283288684849d84c683540d8e864f8672884c8565884d85a2846ba1de01dfe239a11ae8f8607d788e688471097830487ae8683a327c67dc18910b2c0595047b2163809040c6e4220a4090707435e91af68d7e46a701aa01aae0df606a781c28842431ec63742d190c4885950637231ec17f48bf742e5040845f5410210caa19520c4886bc0707023d90b3031ba0bc82fde0df886a5035e0123047b4235d0e98075511cd08d7439a01ce447341bc51bcc86a5035401ac41af6044142d0a16890918048211ed0a8e02a51058835283838637415a1156e15a611ae9053047323f7c0fe82d6a1f2e0f9f16b50b4645c3815280b70856842df02f685fbc2c1c0b28168611ae858503e408e683122168115ae8be60437831b90b1c23da11ae87d007f508e6846ba14440f92239a11ae87e203e288e6846ba3e380fd0239a11ae87c203eb08e6856d0aae821b081b83520106040dc2d1912be04b0040da16e11aac8d570de906a50d6306a50352010d440dc235d1ffc07ce07dd03f98081088e643292329865fc235d1ffe07ca03f708e6831223ff81ffe100807f781fe10ff40f9607ef032580c9831ba0c488ffe064b832680c9c07fe07cf03f9c1fee31ba

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19207 23302 == neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19207 23302 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [2, 14, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [9, 12, 0] (by decide)), ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 26, 42] (by decide)), ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 3] (by decide)), ⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 27, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 54] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 25 (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 17, 57] (by decide)), ⟨(m.upC 25 1 [24, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩⟩, ⟨(m.upC 26 0 [24, 10, 58] (by decide)), ⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 30, 58] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [27, 15] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩, ⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 0 [40, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), ⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [40, 34, 58] (by decide))⟩⟩, ⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [42, 62, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩, ⟨(m.upC 48 0 [49, 32] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩, ⟨(m.upC 48 0 [52, 56] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 52] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩, ⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 63] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), ⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 25] (by decide)), ⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [61, 49, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 26] (by decide)), ⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 1 [62, 50, 42] (by decide)), ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 58 1 [50, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 43] (by decide)), ⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩, ⟨(m.upC 60 1 [62, 56] (by decide)), ⟨(m.upC 60 1 [62, 44] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩, ⟨(m.upC 60 1 [52, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 53, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.conC 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 3 0 0 (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩, ⟨(m.bitC 10 0 0 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 1 (by decide)), (m.bitC 17 0 0 (by decide))⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 0 2 (by decide)), (m.bitC 21 0 4 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 4 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 26 0 2 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 37 0 0 (by decide))⟩, ⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 37 0 4 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 40 0 0 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩, ⟨(m.bitC 41 0 3 (by decide)), ⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 49 0 2 (by decide)), (m.bitC 49 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 0 0 (by decide)), (m.bitC 51 0 0 (by decide))⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 0 0 (by decide)), (m.bitC 54 0 1 (by decide))⟩, ⟨(m.bitC 58 0 0 (by decide)), ⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 3 (by decide)), (m.bitC 60 0 4 (by decide))⟩, ⟨(m.bitC 61 0 0 (by decide)), ⟨(m.bitC 61 0 1 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩, ⟨(m.bitC 5 1 1 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 6 1 4 (by decide)), (m.bitC 7 1 0 (by decide))⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩, ⟨(m.bitC 11 1 2 (by decide)), ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 11 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩, ⟨(m.bitC 12 1 3 (by decide)), ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 3 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 1 (by decide))⟩, ⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 2 (by decide)), (m.bitC 21 1 3 (by decide))⟩⟩, ⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩, ⟨(m.bitC 27 1 0 (by decide)), ⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 34 1 1 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 1 (by decide))⟩, ⟨(m.bitC 40 1 2 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 42 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩, ⟨(m.bitC 43 1 0 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩, ⟨(m.bitC 51 1 2 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 2 (by decide)), (m.bitC 53 1 3 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 54 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩, ⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩, ⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 3 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩, ⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩, ⟨(m.pairC 8 1 21 0 (by decide)), ⟨(m.pairC 8 0 22 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 26 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩, ⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩, ⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩, ⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 52 1 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩, ⟨(m.pairC 25 0 52 1 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩, ⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩, ⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩, ⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b8 : f 8 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b49 : f 49 = true) (b60 : f 60 = true) (b65 : f 65 = true) (b66 : f 66 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 16, 65, 77, 85, 99, 121, 131, 132, 143, 155, 193, 200, 212, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b49 : assign p 49 = true := by
    rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b65 : assign p 65 = true := by
    rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : assign p 106 = false := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b2 b8 b32 b38 b42 b49 b60 b65 b66 b71 b77 b96 b100 b106 b107
