import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 25840603766799) (leaf 25840603750407)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059469) (leaf 120899075936032527735685256)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186381) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)) (.fork (leaf 103915460059277) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 105015105904807) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458746023)) (.fork (leaf 131403384938639) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 34638307581975)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 17248559293) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 55530236715013) (leaf 97926681115943860034904130)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747289221) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768226848834) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 48933166964805) (.fork (leaf 57730333745221) (leaf 48933166948361)))))) (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 51132458639373) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 130305886871749) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 131405666967755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405666967751) (leaf 114912858267791)) (.fork (leaf 122609573945487) (leaf 131405666967695))) (.fork (.fork (leaf 131405532684431) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858316945) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 1744981) (leaf 64327672045637)) (.fork (leaf 51132995510293) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 117112149942421)) (.fork (leaf 134704470319253) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026649))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 140202699514015)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105)))) (.fork (.fork (leaf 53332690018385) (leaf 53332555800657)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915945) (leaf 136904835899561)))))) (.fork (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438643) (leaf 2007157)) (.fork (leaf 68727597867061) (.fork (leaf 68727329300565) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582258228) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 2023543) (.fork (leaf 69826975162423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956300021) (leaf 141303956300009)) (.fork (leaf 141303956283625) (leaf 141303956283609))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980598971)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084829)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889919) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4276501) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (leaf 4243749))) (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4227417)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4325727) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4227433) (.fork (leaf 4211055) (leaf 4260207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309359) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4276599) (.fork (leaf 4276601) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (leaf 4424077)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4440517) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4440525) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4424157) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (leaf 1204235))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 942091) (leaf 1138803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 942099) (leaf 1204339)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1335411) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543666732)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 14698315828) (leaf 12080537652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 942147))))) (.fork (.fork (.fork (leaf 1597555) (leaf 112163608428616)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422714952)))) (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 13691150412) (.fork (leaf 942171) (leaf 1794163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37716295688) (leaf 37850546188)) (.fork (leaf 37984780302) (leaf 38119047188))) (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434))))) (.fork (.fork (.fork (leaf 39864483934) (leaf 40133034092)) (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 4964915)))) (.fork (.fork (leaf 5046837) (leaf 5046879)) (.fork (leaf 5128809) (.fork (leaf 42149421623) (leaf 5210739)))))) (.fork (.fork (.fork (.fork (leaf 5227125) (leaf 42954826297)) (.fork (leaf 5292669) (.fork (leaf 5309055) (leaf 5325441)))) (.fork (.fork (leaf 5374599) (leaf 5390985)) (.fork (leaf 5407371) (.fork (leaf 5456529) (leaf 5472915))))) (.fork (.fork (.fork (leaf 5489301) (leaf 5538459)) (.fork (leaf 5554845) (.fork (leaf 5571231) (leaf 5620389)))) (.fork (.fork (leaf 5636775) (leaf 5653161)) (.fork (leaf 5702319) (.fork (leaf 46847615557) (leaf 5718705))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46981849669) (leaf 5735091)) (.fork (leaf 5784249) (.fork (leaf 47518786119) (leaf 5800635)))) (.fork (.fork (leaf 47653020231) (leaf 47787254343)) (.fork (leaf 5866179) (.fork (leaf 48189956681) (leaf 5882565))))) (.fork (.fork (.fork (leaf 5898951) (leaf 5915337)) (.fork (leaf 48861127243) (.fork (leaf 48995361355) (leaf 49129595467)))) (.fork (.fork (leaf 49263829579) (leaf 6046425)) (.fork (leaf 6062811) (.fork (leaf 49935000141) (leaf 6095583)))))) (.fork (.fork (.fork (.fork (leaf 6128355) (leaf 6144741)) (.fork (leaf 6177513) (.fork (leaf 6210285) (leaf 6226671)))) (.fork (.fork (leaf 6259443) (leaf 51680043603)) (.fork (leaf 51814277715) (.fork (leaf 6341373) (leaf 6390531))))) (.fork (.fork (.fork (leaf 6406917) (leaf 6423303)) (.fork (leaf 53156618839) (.fork (leaf 6488847) (leaf 6505233)))) (.fork (.fork (leaf 6570777) (leaf 6587163)) (.fork (leaf 54633194075) (.fork (leaf 6595163) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf9055e821ec14f60ceb0f2d85d6c14660b3b0f3d8271c140e0acb0b3a85f94102a082f0567834d46dd208f5066a82b54180a3ee984b4824c4522136e98549820cc3fa60a529574c2004156a0d3905dc820bc2fca1675056585b2c3d960a33049982ccc18660d4b05c5823cc14560965054485e0415c20cc906e085b0417820d0506a68cf242d1d3669855a828f4178a17c5052785a3c755217b90fdc8dc246d52165113f882f6c3fb61e5b0bad85e1c14f6388095d4c7d643e4933a98fe4828f410f60b7b0bfc826142d0a0a7d0f6a85af412d22e0104234daa675020c009354cce243cd53aa998948d2a413f20bf90f6c85e0c745134a9860087f2410f60a7b0f2d85d6c2cb609db059d823ec3fb60b410518836c43f622bf104a8825a4105a164906304c4a62db2165104fc829ec2eb61fdb13f84e8a6147a16bd16048f0a244531e5b05ed4f0a63f920a3d0b5e8dc243f0e084705188356c2eb60db1067d87cec12a20c851f084cf2610020c01061e82c0c3e060a830f4182af419d60aeb04f5828cc126608b30bb9835ac16960c9b0f99820f4153a304905fc821ec18f60a7b0f2d8356c2eb6165b04ed82cec11f616bb0fed8992416820921051885e043f622bf10570823243e122ff09324c20043f9217410b2885e041b620d6104988332412d21f711df84c1261a720bb904178798c1ac93789860e885c24f13396112f84ee265da21f0495c4c24cc17153389849982baa47130c3d12f0896241579358994e882d024b130801067582bac14660933061582ecc3f163a509344c36c415a216451cb085e2a45131f7b0bad87b6a59131fc905ed85f6c3cb60d5b059d85dec12d21ed50b424dc2618020a3d0b6c87b6466130b411184c5af411b60cdb05234d42618021fc904fc821ec14f61e5b0bad8596c13b60b3b047d87f6c6fe20b4105188902258130bdb1a04c796c2f0d240986d887ec457e2095104b4836245fe3082d06304dfc62ca227f18598836c277e31ed506f44afc63f920db106e2825443e6a09689af8c28042f2125f18400830f418660ceb0bc08d3c4157a0c2310e88386c10fa0b330515829343e420d4c9a78c7ae44bc124f1861e897842e8617fd0411829341c360b33051549dc6157a3b718519833aa56e30c3d06c582e2c1466093306758286c157a082304fe8978242e30c3d1b9882c0c3e060a83055e833ac15d60a3304998362c17661f8b05a58fec417f2207196708d0c27f630ab5069c8cec4124217b905e88898267630ab5051e8d0c4626217f9062c89ac4149e1fb90b5e87b642d1e17c5058249ac610020ab5051e82f142c8a0bd1045082c142d1e1ed9056c85af4159e0c7912e8820ba6e630ab5051e8e6444da2168f0be28d744686217f904fc8280c526328811898c30043f92178704238291c3cb6175b066d82f6c14761f3b046d8cf4268630c010fe4821ec14f6167b0f2d85d6c3eb6165b059d87f6c127633d185a08372417921fc11ec84d74618b221d092e8c379412c939d1843d82fe253a3165b18e8c796c10f521d185828308c5da30b8b04998286a4da30c01051e8a18470a221510b6c87b6415b20b410b5e82b3c2cb61e5b051d8372417921f090fb889644156a0d39063c820bc1bca096516508352c1466164a90a8c28f42ff209f905018b6442d793a518b2282f4415420d2104a64f14612d20a05045d87d6c1af53851860087f242f0e084705238796c2eb60cdb05ed828ec3e7608db1ad04f6463fe221a096c8c28f43cfa2ea092c8c5e0c17f139918fe482ad4147a092116708d84444220bc50be28293c2d1e17b90518827e417f20db10f6c82544190a29110f2d828ec1b920d8904b485cec3e760d5b0bad833ec108e1ec50ffe85af252231fc9059d823ec7c2309690f9a85b126c231fdb0bad878ec5423084906e44c84614660d4a9108cfb8470223ce09608c2f242f0e24118f2d828ea70230c01061e828f41a721fa10bdc829e41b920a4f051d8796c2f0e16bd0f5e8d786157a25e18ba18208c3c8a0c1b051985e2a7dc30aeb049982ecc3f160bd11e70834e42f722a609e70cfc8417f12ce1843d8c1043cb60b3a9c70c362412d128e185fc830843f420b409fb0c29e42d792f619cb0833aa6ec30801061e83534129a25610f7e85e04121a0abc9ab0c5ab46601256186198e58614662961860d8308a62c33e61041148586183608229f30c30f41a9a094d070687bf415792a618b228293a64c317b905fc48986149e0bc50b224b1863cb6165a9a30c30f42e060c83055e4a18618021fc9043d829ec2cf61e5b0bad87d6c2cb60b3b0fed824ec608235a186e482f2416821ff10b288868612d2091906d84ba867e4217f91b20831ec2ca20e0906ad85b6c1c412ca1862c82b643e4a0ace9c50c5f2419260d1d058e85f727e431fc9051e87a543f2e1677045782ebc2f061f830b5e85e1c108e1e5b0bad828ec3e763e2186e482f242f120c0904b44e8862f920c930bc987e4c1b513c218be482bbc2d5e0da89210c28f412fa16389410c28cc185530218600828f41b920a3b0f1d824ec3cb6175b0fad8596c130e17870fed859ec168217f905fc8208417b2087106d885af412060d03051682bb245831fc9043887ec41aa20c3104b44e30618020bdb051d87ec417420dc897a0c596c16b61e5b0bad82f6c14761f3b1ea0c372417921fc9043887ec43dd2091904b448506115a0c229f20c32b41b061e4c9b20c3004147a39810f2d8596c1676178705a08c1042ff238418fc185e0c2d793041860087f2414f6167b0bad87d6c3fb6093b06e482f2417420d8906d887ba412d139818600828ec10f60dc90bfc827e42f061fa11d40c2d0455030a3d0b2d8236c3cb60cdb043d8291c710317f91440c7e0c2d79308186008596c3cf608fb05a0830142cf20a310b624cc0618021fc90fd8821c41c620d310f288354462030b4104b482d6c5c03175b0f9d4d80618021fc90488834441b613201859987bca440317c90b4787e3c1b513401840085f2418660af30bc0825bc1b51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7515a28cad4104536b58f2485b924d6b2cb5040e888d2556b0a330bb94cad660f20af2915acb2e43fb93cb584a8825a2596b1fc9054987c74193a24950600828f42ff20bf91b8485b641c060d0305a08256c1ab608870b964d4d618020bdb0fed8796c2eb6165b053d8c0525c6b0a3d1b8485af42ff231d10bc34c8d6137a0d52911ac3004156a0a3d194a82d042cb6095b05ad8796c1ab6175b05ed828ec10f608c7044382c1c2ff20bf91e4a831646e120ad9069c831e412060e030681882e42e261e950b3385e5c14ee0caf0bd7821bc2c9e16cf06178348c178a17d506f2836c43f62171105a887cb41b5e174d154a87abc64aa08990fda8ad142c6e0af305e4828cc3ee2164b0b524c9566d2a0d9d1eca8915414663794922ac324c2d16178b0f4d87fe410a62f958fa1879126f2b08ab06b58306c2d9a1fdd0bc68308a7b2b0c9305a6834ac3e560a330b998306c17363e958fe187d0c10a53695974285f724d2b0b4d0519834aa552b095d0b964ca562db224950bfc4f2562ff20bf90fdc8dc22492b0c01043d829ec3cb6175b0b2d87f6c7029371586ad8361a4e2b1ecd1f4282daa562b0b41198ac596c16b608db0f2d85d6c19b608c705e38291c4c2921159a3085fb419d62cb9041e49856147a0a93105c8dba415c608e3044985af413460a529c0ac2d042ca20db0980ace314168120158f2d85d6c10f60b5b042385fe457cb0b4105ec85af247cb17870b5e4f7961ab60cc696f2c7dac2e66091b0fe14e7962f920c9306ce82e745f493ee58bdc82d025dcb0ab505da85ad42ec93ae5867e8374a55cb0801061e87c0c15060abd0675827ac146608b30bd987ccc156216b10fa089d963cc217809db2c5d5416092b6598e8823ea66cb17c9041e8f5963ed20cc896b2c5f2419260af30f4d893141b513165859a823d242cb247906e44f9964ac229a49732c27b45f8a083d0f4e8a9967b4a1fdc9932c2ad4182a3c659cb08d71258cb2c6105a04d19613da3aa49232c796c2eb6165b059d87f6c45820b4097d2c36a410a60df3045985e6a574b39b904004ce96640216ea91d2c299414493da58be48324c15e61e9b1cd2cef141b5129a58400859843ec217809f52ce38416812ea5840085d8414c217809d52c5f2419260c330699828cc16660d6b0f798366c5f8a083d0fee8fc964f8a0da89792c7a746e4b16d3042949c961b520af106644ac961ab6163a9992c200413da0cc9046487bc4111217809c92c5dec1ab60c7a9892c35ac14660ceb18c28a0926c4b0b3304794989614f60bf89d12c202417912a258464820643fb92225860085fe417f209d9043c82d02704b09090f644a09670b21f6a9812c29cc11660d1b06114bf1613da099d041e49f163d3a3bc586ae8214a578b0a730b5887ac411220a911e424d71610020c3d0619833ac18460e1b05998222c2df20af90b2c879642f0222c5855c82af2798b318506114b31613da083c9a62c7d74163124c58bce8214a718b16d90bfc4a316187a0c930ba187d0c5e8b0abd1ba2c214c2dd60b3306cd4ad162f920ab50b8c87c641b512d459cb082bca6a8b0b4304294951614320b5c9ca2c200452c20a33061985e0416c23645861185be41c360b3304454c9161466170b0b7c4f11613423e409622c2ad43caa0a591822859d2508b0de904b44c11615961ecb051982ccc19d6088b18c2823e2570b3885070d4ce162cea09330b654f61676e20aca96c2c28cc1266168b05c58a616100a0d0498c2c30f411063d789f42c24cc19552e8586b582dac146609330695832ac169a1ecc9e42c36a42da217809a42cb2e419d52485856a837a2710b0b330b4d4a216571208849842c246c2e661f6a9f82c2ccc2ed52f05847c85c842df127058f6a83612760b1f6b0fee4ac1618020a3b0b1d834ec3cb60d5b066d8596c1bf61ec705a082c4c141217750bd2498161c120e209d02c30cc2f012a0585498dba411261f1304d18d01619c60a529202c28ec1a761e5b066d8271c3d8e2b3897fcc2004187a0cb9045c82af42f0223f984f58f7e611661f3296fcc5d6c178e36e892fcc28f411b628f9066d8291c2d793ef98400830f42f020c330f99828cc11660ab30b85827ac2fc20abd0f2c85be251f30a930b2d82d6c41721e5b0bad8338c118e0bc705298268c11253d798b4182af25af30bc91abcc382416812579983c87f0a72f30a3b069d8796c19b609c70f638dba43dc61f129d3cc7f241b920bc905c487fc412d12c79851d8372268f32b890f85491e62f1209689c3cc2be4637208f8983cc28cc1835207985a8821c27f730b310fd84bee610020ab5044c859d415961ecb051982ccc1866088b057c8e6e612c20ce10bc04c6e61982178090dcc200418360e1b051982ccc1866088b0bc08330415f13cb99dc48850259730a3306b54d2e664220aca925cc376413b228b98b5e829e4168120b98b2d82d6c3cb6175b046382f1c567336e90f894cce648220dc8919ccdba411253d398528825a25a730c3d0bc5833ac157a08fd057e8791242730ab5061e85abc195a3789051b8226417da36691a4c8293c57b21f03054182af460730ceb05758ff661466093306b5879ac77b30b5d0fee4af6618020ab5051e891642cea17e5040a820bc159e38d90b478fe6415b20d39043c831e45502238905a087af42ca216bd160489a2271b30801061e8c96456e231590519830ac183608230ba182af447120aeb049982c2c13720d6104d08253262b30801061e833ac4be20abd127885f0413820d04992cc308c43a20c1b0bac828cc4be1245984e58e1662e66091b06114c1661ac20ae10bc04fe663f920ab50bf282054105e0acf056c8335413f2087b063d829ec3cb60d5b0bad82cec3cf609c70bbd8281c140a36e90b42823d412a22c99859a825a269332ae91b0c8eaa42d1e3f191ae8827e27e33087b0f2d879ec11f60c05059888c62663336e9047a48c66156a16c50f62834d41a86082f041185f944233091b0b3a8b8662e6609ca9b0cc7f24156a0c3d058187c0c1506) (ReplayFast.packedGroup 6 0xd5b059d85aec12d2095106f44ce0e1ab6163b05e44f60e156a1f0b0445824cc16661f4b0f6588b7243070d390b9c822e4119e172f062487b8c1a6a1ee51886895f25907172f1a41c242410c620829c41c359416ca08b90f444820e18921ee31fee4bc0e121208631cae82f22760709550b3a4ac0e797a17809981c8bf412d123038b5085e027a07098905a44b40e18c20b409a81c37ec564a1ec89c81cd80c16c20cd904a6832943dda0bf09b01cbc141001260385e48372414123203842482d0244070b03143e4f00e19361e629601ca7341879340385298368c162538038fa4820f460073f0504794800e2e920cc90bf2826226ffb0af1067885a8a77fb0cf10f924aff611c617d299fec2ad42fca08010be482ad4187a1e9906cc831dc19ee0da90fea8322412c926fd958e8c61448b12afd9e9e8fdf469f922fd8f7182cd43c921ee49a7ec3004147a17f905fc87ee42f722be49fbec5e1c6d9a1e5b041988ab276fb1fc906ba85cd4166a372d04b44b5f6167609689abec5a745989257d857d85fec1c4a0ae498bec2a4c3d8e1fc71c164b9f64cfa0a3c9b3ec32443d61267d8b2d8236c603a20b90f2d8336c3fa61f6304638291c6c99287d851e8e6f42f1234dd06e485e8c1b460a3b069d8db343cb60cdb0b5e8271c3d8e3a2c9cdec7f24147a34dd0bd18368c7cda36cd04b485af418120ae3120282f22797b165904ac82352697b0de50f2a859d2717b0c490f71834d417721ee50bfd87fec3cb60d5b043d87e1c6eba236c9e9ec21ec2cf62d6d0f2d87d6c2f4609c70b6388ce27c7b0a3d0b2d82d6c11b61e5b0bad8336c118e0bc705238dba46eba1f13180e8224c3ec6264c9feecb7b43d912fdd99068231a6fbb1fbd0f9249f76187a0a3d05498348c2f460da305298271c178e1e5b0bad821ec108e375d0b5e87df4157a0c0d063e831642ff122dd846a859d279bb2ded05e44b3763e7609689a6ecce745422205c9c6ec28f410f608c70bfc85c4c3db2242c9baece1041479275d854985e1c108e1e5b0bad8231c178e36e9182e8294a72bb0a3d051d8ce743cb61f830bc188f926cbb165b05a04997611721739049a4a97618020a3d1b2085fe43f0229309a2ec2ad4176a1fe50b518f27260bb08e30589481761802331519ce8b5e26f3b269d0f6649e7664c23c949dceced9415692b9d8b4a822da673b0a3b069d8796c19b609c70f6388ce2733b0ab5052c8f5b2633b29a50b584867617923e9d9592837ea5d3b175b0fed4da763d5a1fac934ecfa1414353a9d86008cc547e3a0a0905a04f27619260c1b050d828cc12661e9b042d882761aa608529f8ec312447d92f1d8400830f415ea1ef506664ac762f920ab50649826541b2a16749a8ec2004199a09c10f664a476138e0a52988ec2ad411460d5506524b876100217c90408838443d992a1d865c87ce41269221d855a835543e492c1d856a8d076124a17a4920ec79b411263de505434c0761526165b05ad8796c2eb608c705e38afb614a636e9125648fb672f209c89ef6c7b8c4a592ded851d834ec3cb60cdb04e387b1c43db36e905894fbb62f920d9105b48aea24ddb08010b7c823e42e4222ed8b7085e0279db2ba50b7c4b3b618021fc904b8835c413920c169876c28f41476093b0f2d87d6c2f0e167b0b5e8cdb63f720bf891b6c2ee417f13d6d8f2a82c125adb0a3d043d894b43cb60ae311f24c5b6120616bc90b6c26442e093e6d851e82cec3e760cbb0f2d85d6c19b608c7042387f1c4c59346d861e82af417060ceb051982faa40db1fc90bc387e1c108e1e5b06ad85d6c17b60dbb0f9d8d8b412d21649058c4e6b62fa60a5294d6c30043f92165b059d82d0412d21651068485a1445120e209156c368c118e08929656c5fe4724a16849256c368c112538ad84718294a515b17871b668796c106608c70f894dcb615260b3b065d8796c19b608c70fe38e5341225352d9b16825a24a5b087b1fc6859ea525b36011896c7f6c449a175b0fdc898926c5b095106d8498b62d7a3a2d9b748e932545b1e5b04c34c8b62c861ed90bfc8e4943d09342d860d87f0a485b0ae30b5e4e0b614a636e90fb187c4a405b0a3d0b5e8b8d47c9a178693e6c796c138d3bcd8fe482a4c10aa0a55060789ad42f720bf915b285b12539b0a830f8182af2439b318511fc8a6925d9b320d043d4db361526178704238796c2eb608c705e38dba414a608e30f894e3363fb6224d1a9a85d6c14f2262497a6c28f416761f3b1efa8796c2eb6087b042385fe417f21ed91fb04e5361b460a5294a6c2d441b61314d859d8f7d47c9b1e5b0bdc8e7426c9b08931326c5e8c2d793a4d857187c4a549b1e5b05ed8afd2449b0a3d05ed87f6c3cb6175b0bc3829ec6e1a16bc9026c22d414a53f8d8f2d87d6c138e16c7159c4ee362eb61fdb15fa4ce3610ba175291c6c28f4192609c306a782814501a168506c28214c1afa165304a14da36187a09e50b4a82a54162a0895069b8243c125e0dcf15d282be42df20cb906ac82af25e1b09a1067c4dc363db217f89386c31ac1ad6250c9586c286c123609330b99829ac3ed6250d8fce85f72721b176305f14a4362ff6310d8ffd8796c1ab6080706e38cc624c1b0c1b11ba828cc5ac9320d8f2d85fea441b1695060482f241bd2163b06ad85aea501b0ab50fa1828d412893ff58fe482d4412a20def06d7825a257eb0cef0b7787abc6ac13df5860082cec3e761e5b0bad821ec16b6301490fac30f4646a0c22977ac32bc1ade35610b374ebd619260c1b11ba828cc1b3a2cf58f4d8214a69eb2b450fee493d62da61fdc9c7ac2ad419260bc5053a87f742da6377584618214c3fd6093304cd4cdd67d0a0ccc91bac306c12360a330b9982bcc3ed62b45041e4c5d64cea1fdd041e82e741b3a2474933ac30f41ad61f6b051985ccc19d6091b11da82af248eb17c9061e8324c7b4a0a33060d88ed4157a16eb059987bcc1b3639a491dac2a0c17853db585ce8f6925b6b0d9d041e8c214178539b585988353a536b0a8306114c6d6156a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c90f76837b43c9a0ca30be085e04161a0a710f388233479720ca5066c49b6e100217c90bc0836a412b2099d0f518bc6a69b70da904ce87fb271b73beb1e4e824d43d3a37eb1ab54bd6e100217c9055a830f42d323125055e85f7419d60aeb0b75827ac173a0a33049982ccc1166170b0ba582b2c18161ef30f9982be42cea0da91e5e85e04194216a1070c4816e10020c3d060d8386c14660b3306758222c157a16990b7c4b66e2f920ab5061e8308c18360a1b070d8246c14660933059985ccc1a561f4b06558222c13960b4d0b7c859d410fa0d590b66823a411a92f1b85f187fb26e3709ad0fce49c6e3f921ec9051d858ec3cb60d5b059d85aec5089251b840082ad4187a0c93055e82d6410fa0d590fde8308c2f02091b045c826842e663e4104e5859d412a61f5511ba837c46d3a37eb9c8687fb24fd70e1b06114efae19260ceb0f4d89bf410a53deb93b88a5825bd70a330f4d4d7ae1b3a0c23134e8bc7253d70c3d06498c49471422f61055e8308c4dfa0c1b050d8386c146609330599834ac3d360cab044582d3410a616f906ce821f419993b6b8400879cc3c9626d291b5c20043e160a1b18394d5ae2f9222b317354e5ae3dc616e505898218c1c493e6b850185af25cd70a190fee4d9ae6896287d05818d8ac6eba1f0f04d687f24156a352b051d8796c167609bb04e38a58414660d7305798352c2fd63aab1d10835a412d217891de587d747c960b190b97822c4710617d504674eaae2f921fc9055a82fa410520969060489cac2e5e1fd51e958b72c103208c315868208a4e570a931f258820c2e6a394c9195c34d47c953d2b855a87f5416c9352b860087f2417920dc90704830242f12084918804d8ae18021fc90bc38211c148e1e5b0bad8336c14761f3b046d82f241b92178904248bf2e5e9609689be5c36242e620b189de5c2f543e6a0b35046785cbc5b970b3906b24d72e18021fc9051e8b9f45b160bc906e48382418120b4106c48912a55970a3d051d834ec3cb60cdb0bc38271c3d8e36e90f898a8142dc616bc97a5c7fc41681374b85798ff642de53b4b8fe482f6c3fb61e5b0bad82cec3c763a2504b44e52e3f4616bc94a5c23d413aa0a5290a5c7dc458953e4b862487b8c69060dc9051d8796c15f617fb071285b9258970ca50fe74d12e4406268a9225c25a416761f3b065d8796c2eb60cdb04638211c3f8e2b8b9b748224c2f460da31b454b62e147a0a3b069d8ce743cb60cdb0bd18368c2f0e368b98be85af24d17273316f982e747e1639a31d1082bcc2de60a33049985c2c18361feb1f994fc2e156a0be911f985ad4186a1fd50b978d82c42820c1b050d828cc1266168b05c582014733a34830fe74d82e72c23a0a9305c26843d193a0b84008342c2fd608c304118286c1c3609330599879cc1c161e4b0445828ac15f20db905008268472061eee91f9cf38c7ca60c4e96f9c5f24156a25b30414893cc4de608eb1159822cc1b9616749379c5f24156a17dd050c859d415960a3306a58eeca49e70801055a859542d6a3ce310b9828cc2e16174b06b585be415f208d51dd98f2f41a4a0b4b04998860c1c66178090b9c200418660d4b0bf58eecc16d6176b0fb5824cc166617330fa58222c123608d51839c5be415f2082304ac8230c2e7217809dd9c5f242fba081905b285cbc690633e29ad9c5ce4560525b39cd188acc2fba3eb305ae486ce194217809f59c59ac12d60a330b9985c2c1836081b1f9948ace1ad6176b0fb5828cc166617330bf58222c12363f33857c8208c148a08c29399c2ad43e1e32d31cd182f542d6a2dd318198313c64861fc913a9825a415260d311419836241b920a3b1cae8796c1b4609bb04e38294c70670cdd058c4a0ce584622349819c850418360a1b0519824cc15e60d2b06558e884169a0d910f664b74e1002169d05ce8e8845e060af30fe7828cc2ce6164b1369c229475a70ca506e082fc265a70ab505f48834c189e3ce3061a87f54119e38bd0b974834e3f92324313a9825a26ea70a33061949d4e147a0c0905e4828ec1a76395d0f2d8336c2f460da30bc385af46eba317c9f29c30043f920a3d054e8d64c3e1e3e3d1921825a43daa0c09110682f242ea20a3b049d8e57416821e5b0fad85e8c2f0e167b0b5e8dd7414f20bf89ac9c2004156a37130b3a82b2c3d9609cb051982ccc2e660c330bf58222c123616f9057c8208c118617390bc0825643f9e0cd504848e10a6e2716551cb0830cc2fd608011d09824cc3e160a1b0b7c82be4104608c30b9c85e0470860959048487f3a74271e4b0fa58235470860801060087f243ee20e09060482a9412d23cbd0f9d85e042eb6092105ad82d0267c717c905498206416ca172f062487b8c1b920a3b16f68796c1b460afb0bfd8271c14a60e250b9a85b9279c70ab510a08306c14360e1b048d828cc12660b330b99830cc1a960d2b06558222c13961f6b05a6859d42caa1e550fe78a18c153a2f030431824243e1e16f9062c8241410ca16cd05fd87fd419b61e8706b64a18e100217c90f6685f746a3a0905040c85e042df20b65049087c3c2e5e3a9d18988dd7273470ab51e518313c42820c1b048d828cc2e660af304e58e88416aa16749e51c381469452ca385b088bb2694717c9055a8d08c444617dd06b582dac2ed608eb0519824cc166608b30579834ac1c160cab04458372c74420b4d0b3a823a412aa0acd0fe78cf0c2df22f030f874888e173a2d451d104b08e70a2375c9a11caf0c3e1e3a43055a85bcc74423bc30b3a825545e061fce9de1cd90c15952bc39b218f70a678708010be0833627b8708010be482ad41416170b0ba582b2c11560c1b0b7c82be42cea082310618e884173a08e904aa833642f820acd05a68e90c165520c3840085bcc3de609f3049982ccc2e661feb069987cac11860b4d0b9c85e042f821ec11e5e82e7415992e438499838ca6c870a331321c59ac16b93a438499879ac16b932438f9d85d6c108e375d17a64d10e10020cc10fac4e10e3f920bc9051d858ec3cb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8630bd2480be1aee08f7126785ddc4f9f0c231de7c2004187a0c1b070d828cc16660c3306758222c14562b17057c8ccdc157a0ab90bfe85e04141a3e409967cd80c2f0122cf9bce8308a799f0c23134e85b32699f0a5d06f44933e1b0617769c67c20042f9221cd18ce87ac46cfa16911e4249d3e3e9a0c1d180782c0c1b0609830b418220c749d254f859d87cec19761e5b0bad8336c118e08470fe38ec3a749f384f060087f243c82097106b885a545b161ec89c27cb23c409e1695143e4813e2f920ab5061e8324c2cee0d770b7b82af419d616eb051982ccc15961fab0635835ac3de60d9b0ff6820f43fba3d0f0fce8ca3e1b520953050c859d2591f0c3d1a87859dc1aee16f7055e8ce9456893f0f861e831bc784233a5055e4ec3e147a169515c54cc3e3d76175b0b434f43e685a179d1bfb4d43e2d2a35ca9287c7ff414060dc49487c32d414a5310f8f6a8302418ba0de89707c7d7412d1360f85498271c184e39ac9507c5f24156a091b158685ccc13961f6b10fb859d2501f1e5b148e4c03e69ee26f71dfb89584562d37f786498f7dc10a53bf78bbb8355c6dee23f78b4a8d4aa7bef17c9055a8324c3da616d30b3a89c3443ef0ae90bee4fbde1b9e090905e44dbde771a1e3a937bc595c1aee1695197bcd4ac3c76175b0fed8bbd269ef0801061e8eadc6eee0af50b7a831bc75ce3e409bbbcaddc184527778fe88368276ef348304174adde18360e1b051982ccc1866088b051585be415f20801143b89cdc40b6177706ac82d641b9e17810f8a85ce41172092f1cda85ab4647528778400830f43efa17fd055c832e42f0209590be08f9042eee092f06e782d441a2a090905e4828ec2c761e5b06ad85e1c2ef622d69d5bc2004187a165706ab89cdc7c6e0a3306198bcdc1c360b330445828ac58ad2f37861e8a4dc1045273797cb8ccdc18452b379fd382bca666f0c1b070d828cc16660c330445828ac60ad293784fe8c4de15f2213795738222a7c6f0c3d0b858306c15f209fd04114a8de156a0c930b498264c18460c1b050d8386c146609330599830cc15e60d0b04258332c2d560ceb044d87a6c3ce617f3070582eac11160a2b043585a6c568a16f9057c8946c2d6a3346996bcbe1c2ce922d78400830f4147a0c1b070d828cc16660c330445828ac2df20af9062c85ff41572178104ac85f047c820dcf066a85af42c860b8498abc2004187a0c1b070d828cc16660c3305798222c14563c21162bc9bb415f217fd055c8ec5c7c81305793768de5c15f13f978f6a825a25f2f205b06114de5e10020c3d05ac821f4788a178091cbcfc5c6a553d978bad87f6c6ac135978fe4824c4116a09690f6a823d2432f237506114fa5e2f920ab506498254c1846091b130685ccc13961f6b1735859d2492f25450be44e25e4c1a0c22944bc2d7417b930978f2d8321a412f0c251c414fc5e5af63560978bc3534129a09a11d8bc5f042f012b17965182002662f0933050d8308a7a2f17c90649820f43fba261707148264c563a1f9d0b65824cc14d526178be482ad419262961051987a6c402e169304a98b59418460a19108c4805e2f920ab506498214c7b4a16d304e982ba4423208229ef3ce5843d360c93041e87f7449ce3ce704294879e10020c3d057a85bd4149a3ae785158ab9e166627ea9973cb514568922e78be08353279cf1e5313f58e2143fc524e7864985b4c19a6082315c285f8a7ecf0bcd0fe685f326ecf0c01051e82f6c2fb61e5b06ad8596c3cf617870bbd82d04140a16bd0fa8820e42c8609849b33c796c4ccf0a3b05e44e99e1476352a9533c7e7414660c6a9133c5ab416a217b09633c2ad43fca0be506674e19e2f121ec89433c7eec11f60d7906e24fe9e1466170a97d3c30f45e8a0c9293d3c2ccc2dd53ba784648c00c3fb933a7840085f24187a0c1b050d8386c12360a33049982ccc2e660c3306b982bcc1a16168b04258332c19d6089b0f4d879cc2fe60e0b0f2585f2c2e3608f30445828ac10d6169b0fb585be415f238a10b4c8316472f62c071ce38eeec5f0e2427045b8889c14321fdd1913c2fb43ddd22278be4836a44cba1f691abd4909e100217c9061e8324c10a62d650bce87a7414321fe90fee88d1c16920dc116e3c5fc42f020d5911624e71e2f920d49184385bb44b0e33470bcb8235c1a522a1d102d879641ab21f170b4b87c5419aa090904318219413f60dfb0f2d8356c138e0c07198c4cd1e5f0e2347840082ad4187a0c9304298d7145aca179d0f2987a74186a1fd505128edac488e163d043e836e413421e4d1c6d4911e187a0abd19e185ff417fa1e4d178d4be1e100217c90bee828641b52265d0bc0837043d8216e89ac3c921c10012587861e8324c14460e23049187f9c2dae1ed704fb821bc11de1fef0f1e82cf43d262b9d1b354921e3d6216b10f60886ca610f17c9061e8324c3fba083d050c8a874740e0a2307118248c3fce16d70f6b827dc10de08ef0ff7878f43d262b9d070e8d9aa740f0c3d16b28816c10fa0d4d04ab4b01e100217c9061e8324c15021f270b3382d9c13ce17e7070085c0414520b2904298a8742ca60abd0f5e8796410fa0d590fde87a9c793a17a70f4e833542fe2357b0693824243e2a38fb06a68239a71f70a3d0b768218c10ca275d04fd837ec2d7a1e5b06ad82b8c46f709c70663887b25af72e9d0f1d4d5ee16921e6504c44e5ee156a0c9306c985a4c15a609d3071a828d4106a17dd0fee85bb451763bbb143d8349c17da08e6943dc30f4100a29bb055e85ff415722bdb16dd4eeee100217c90538859c41692081696ddc5f241b5226db0fb48f40a537708010be4830f42c7a087d0fde836e417c61f0104d085a841b523e4104ce87da416921fec945dc20042f920c3d06a4894ec157a0db9043e87ef42e021f0104d08f90417c634da929dc30f42c7a17fd055c8df6c1c4e1f270b338279c10ce0d151f254c8ee18022f410fd882f6c3fb61e5b0bad82cec3c76203b86e48e9e43f120b409bedc201457b60957136d4af6e1002) (ReplayFast.packedGroup 6 0xc930b5a8254c10a61f9d06ae9ea842fd265a105a452e86155a16b0b9d0c7de4474a1f24b1d0c2ad419121fd505a4859d4164a16f117fc82592cb4369a10b9285bc443661f78b4d0c20042fe208d505008370442da17d1062287f0add430b2504b253a862f920ddd1eb255a862e260aed15168231af5430801055a8324c2cea0e1904a982224191208530bc082d8c797a0dd30fbc8a3141b7144a1843d88ffc112558a18bfd87fec3cb60d5b04638371c567140a1867b97a02fe437ac12fe0998841ad60b6b0bb587dac14660933059985ccc18661fcb0675879cc11e60a2b063985ac43d625e212290831dc58054521840085f24156a0da936c085fa4774e1749040a85b042fe15e21840085f241c524bc1044088d7acc4308010be487f74107a6221071492f0411026680b110c5f2419266421063b85ca417262c031d2182baac84317c906d4830642d6217b30fd9821cc146609330599835ccd3815fc1857985bcc146609330bd9835ac18361e6b0b5894c043fb94bc18be4820a493821fdd041e833a43d6217b30fd9821cc146609330599835cc15e669c18fe59c902938317c9055a835ac2ed61f6b051982ccc2e660d730479831cc3d620b6910015eb06100217c9055a830f4cc8216990f4c8266418ee0d0104409d5041ad60b6b0bb587dac14660933059985ccc1ae60af30fe5826cc171608f30515831cc2d621eb12da0820a415e22002ada0c5f24156a0da9060c85fa4774e1e8d05da85934101a0b0506285d5062f920c930fee8bf145cca0a330bd985ac418320da90b798dd2c126616d304e982ecc3f161e450418599062f920c93334085ca41726303916015c9063ce617cb0479828acef017c41854a8f8f2b8832c03067582bac2dd633bf0519824cc166616730bb982f2c18560d6b05b9820ac3de60d9b041e98604ef0308010be482ad4db02082905ce87da466ca17490bf28262414021ea1058685932db0308010be482ad41b520819046485d24102a17f1050082f043d1a164cb0c0c5f2419262fc51f9257a0612de0aef1c508d214580556818f8199a06100217c906498ab9458060ceb057585bac13d60a33049982ccc116617b30635835ac18361e6b0ff587bcc3e661eb12d80820a4183216d104e887f742fba17810f768d9f43f3a1fc30b498230ab60317c906d4833a42fba530194af87f0ac6030a370b9b8ad12fa03090f05078b00ada03168304418360c3dde08e705bb8255c7e1d59018f4e88b7ad2030b3111335240619aa0ad905d25440611923365040c836a2fc030ab50fe28d9badc030c01051e9c8044ffe36e904198271c6d9a1e5b043d8defae4030c01051e8231c62fe16c6be00c2cc417615c0196ff8dba471fe36ff051e828ec118e32ff044987cec19761fa305d185d6c19b608471b454bffe16b62df91c7f49ffe112631af19ff4affe11b60b4099ffcadfc147923ff8f2d8271c6dd12dff84e382f1c3f8e1e5b0bad8336c14760b5b065d8cbfa6dff1e5b059d85e1c777e32ff860087f241b920bc90504820247d4938ff851e8596c11b61e5b066d8231c148e39ef04494edfe7afe17ce95bfc7c4c11260ae31ca54f5fe18020a3d133f8d9fc1476093b18bfc796c3eb617870b3d8defa6cff26030600499fe147a165b046d8796c19b60a3b043d8231c148e0bc90bfc83764134a16bd057185c4a6f7f17f9125c82fe2777f0d3b066d8d7ba677f0ceb0b75828cc16660d6b0f798d3d2737f1e971676828ec1a761e5b066d85e1c6bdd26bf861e823f475c92abf861e82ef4160922bf8400830f42d3209990582492fe16d20cc89c5fc20042f920c3d04c08360414e21671055e87d24556a0cea999fc796c3eb6165b0b3d888926a7f0bdb0fed8796c2eb6165b0bc3829ec69f92e3f9c668d5826c7f0ceb0b75828cc16660d6b1a168366c695d2c3f8b918354a687f2c091bae490fe66da202c9c1fc2a4c10f60a7b0f2d85d6c138e0a071b748a52a77bf39df06118306c12362375051985ccc173a3b2e9cefc324c2d263af506114877e7486099a9f6fc3074164d2edf860e858da6dbf0c1b048d828cc2e661f6b173248b7e187a0c931f5787f7451be2e649c6fc38741a6d28df8519830ac18360d4d04a68208c1c1a1efd0b698be9a66bf0a1d069b48d7e100217c90f8882da42f0208a10ba44a57e2f920c930b698306416b92e5f840085f2419263b9f0b4985e7418460a1b070d8983412660b33040c879cc11e60a2b0ba483534178217f09dcfc20042f920c23060d8386c14660b3306b98f69411e60a2b041487da4129a17490f5082622753f0a930bfd8271c680a16e49e4fc30043f921e4104a0825c41ae20b710bb8821a418d208411412820f4153a081d055a8907c102a0c150f4b85c5c4c3e375d0bc38796c190e08630f364987e583e08631a0f85e946dd227cd04fd4b07e2eea341f843189072483f0c17157787b241476163b069d8796c1ab60cdb0bc385eec1bf631ef18b787a5c6bdf0a3d19ce8e7be17461fa31b454c7be156a375d0b8b890843fca1e971d77c218c3f492aef8f64828ec2c760d3b0f2d8356c19b6178706fd8adbc156a375d0b8b87f943d2e0cd518174adbe147a316f0f4b833542f4a0da50fec85af41746317c98b7c2ad41bca306e9f37c7a6c402d2e6f8f7e825326cdf31251ef3499be2ee608f3051982ccc2ed62e649e37c2ad419261e9b122a828d410a5286f856c8369260df2acb06cb481be190e0a870f2d8356c138e0cc71b7487c4c112617a31b174b6be192616931f4b496be2d8217809cd7c5f24664a272498d7c2e8c6d9921af9ba5836a27d5f0d6b0bb587dac14660b330b99833ac1456091b18b04b2be16fa316c9a57c324c107a2f250fee4a2be1836091b11ba828cc2e661e9d04ce8ecbe3ed62a649597c796c13f5332f86ec831e42d793d2f86118b4be100217c9060d8346c146608b3061982bcc57892e2f9410825326c5f0a3d1fbe890b2745f08e113b24a8be187a0c93055e8be9c19d616d3115a490be11261f13048189932605f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b49b8088ae94624a4948b1a4c85041b220c1b2ea4c9a54459d6d498600821c43f621651061882d028a931e5105a05e526166a1e491cb55a526a1a21fc8a4a4c2e74c2e217dd371882d7453d655090b355b926156a0e1538445d926bb1209e504ba87f24156a1eef0bbb829bc2dde0ce706ab87abc16ee0a95044a82c54121e0dcf04979c04419e2095515d28c49484e20cef1ab082f6c3cb60b3b04b487d741a625f610f8482d242ee60cf3051985ccc19d60c8b18c28da3287130a95065b5f626152a170eaec4c2ad4ff6217e50f7792622ab130c01051e85fe417f21ed90b6c8a2e29313081d3384829bc3d5e16ef0bbb8339c1aae0ab504878cc547efa3d3d37008d3f41b9e0d4f04aa85f542cea0acb04e58372c146617330459859ac123608eb0fe187d0ca4c22d650bee5c2262fda770906b59874414662d65130688454184577098bf693744e5a1670985bb95244e0222ba51892945c42eee0a6f0b778339c1aae1eaf198a8fdf4b2126508aa84c28cc7c6d6509840f920241b3e1e9eac84c200418020c3d051e83234131a0d8d0b5e82d043d7a17410bc08bfe415125c0918c282af4ace208230ba18f8dc14660cb306d989ddab8130ceb0b75828cc16661773056582c6c3f360d9b3e3082d2290136ff105ce985c42fba31850675828ccbf616ff184008300419de16ad0b8f935c4630a16830441833ac15d616eb0f75828cc12660b330b9985dcc2e16164b056582f2c16361f9b05d9820ac1b360a4b04d5834342d1a7c610f568347c16920a890bc082f442e82417105a09a7841c620dcf050f8218c2f3e0a9f042f85ffc2cbe0dff06af87bfc3ebe0cff056f85dfc13be097f0fef829fc127e1fbf045f826fc3d7e0cbf0bdf834fc3e3e0c3f041f8377c123e16df06368237c1c3e0b5f0f2f8317a9ae3567104118350c549a45718fe482cec3e0e09690fae834c4165951718bf692b42c2e356710611505c6156a0ca30b5187d5412b273a10b3a559c610020e1b05998222c15f23ced065c822e440b60b590bc0509c6156a0c3d064982e742fba5fb10519833ac4c8631850b49820d464ca2fb916cd832e415794071843182e92ff63081d33d857ec618360c230fe18c614af6326a9293059ec62dde1eaf2dd85eec63d5e55b0add8c2ad419264cd106c985a4c87a20b7726d883054ab616db1862d89afa9b6349b11892956c6125e090f0bbb829bc19ce0d5728d8526c65f8a6ab12f58546c63dc633151456894b4a9a15eb184978243c2eee0a6f06738355c5cfa3d3d1fbe99542d56317c938088ae94dc6217dd054e87da415d20b9d2c58828cc896154b18f2885c241c4144b186738355c816158b186758c614184670b1950782f54674e2a0ea058c3004156a17730b2582b2c18360b1b1efb82d242cea082318c285a0c15d616eb0f75824cc1666173305b98366c149609892f3082484f5c27291198a881bc16820dcf06778218c2e12170d06b65b8c6100217c9055a8324c13a616d33818828cc2ee60a0b0b8582b2c18361675041185da412aa0b5518c285a0c16920aeb28b0824cc14020b7304c45c0c6100217c9055a835cc19d6318504118386c12360b330b99823cc111609cb057c859d42ed20b490b508262287a30ab50bf68385416ee4dd18be482ad4192661d10fee820f47bce09d305748d1847b0a1674b0e8c324c1ad6176b0fb5828cc16661733067585a6c123634610bf18234c10454ad184c19f802e5a30ab5064985fb41c2a083d253085e746e894cd186f187bbc81a154d18600828f489a317f905fc831e410f22be4a468c231c667e16c6a868c2cec2ff63302a068c3004156a0a3d1fbe90d4415321799042c8329c1a2e08770f71992442f6e081534709c94286a37a5105378cc547a7a0ce706ab824bccaa30a3d0f718edf4c2a217130bd185af418f20bf8b0a8c7f24118e1e5b059d82bec2ff609690f2485b94e4020e24bd28c2ad416ee7251060a8243ae4a3689139489eb841aae090f18928cc547efa206f222887b8c125d445184978339cbf21585186498214c3d360d9b051982ccc183616eb1e6257e4676fa0dcf060087f24147a0a93043185c4c118e0cc70f2d8356c167609bb0fdd85fec2c8e09690f2488bf49d2256a104308340c168216bd04bc87c342e120c3906b685df416a65d6137f053a4612ba17dd0bce8b59414660c1b36b08308c2d062fa6b948c3004147a1799042c8329c1a2e17b7043b87b8cc921549198928bf12c9233b7d043182b945fba1712b448c3004156a0a3d0692833c412aa6a11358885e6410b20ca7068b821dc3dc63b7d2c5082b92d6231fc904978243c14de0ce706ab87b8c8fc23f7d1dbe85e74624a17dd04ae950443f920a3d0b8987c4c2f4617751b7485af47cda290d06e3825a41ab61e49117e8361c1a060aecb508c324c5f8a0d6b05b5828cc1266084b0f4d8792c144a311d042955046118e1e5b059d82bec2ff6096907128dad2e0230d330f9982ccc116609eb18c289faadfc3171304638796c138e36e91b0751f86156a0c93042987a6c1b360a33059985c2c2c960acb058d834cc1896167515d282894e7420ca506ac8328ad3c30ab5067882554194a61e185a4859942ce97ee18f718dd742f0e08630f2d89d74106646e1846382c4af5c30c010fe4828f41bea17f50fb38795c139e0e2f043187b8c2e2608c70f2d82cec130e09690f24833b2d1c30c01051e82e642f3208771ef6837e2fec30a2b06a657d863f920b3b04dd82c6412d157618fe482cec2ff60969059a87b92d6c3087b0b3d8796c3eb609c70b638dba41a255d61856282c62dac30c3d0fe1823f4184555619b218306acac3087b063d8796c1ab60afb06fd8249492015161840085e0419b216a10fbc57986156a0c9304298328c106a0a250652519861926083d0fee85e746e494a618bf68d1847bcd5261864985b4c16b94261ac3082ad2f8c317c9055a8324c3ed217691bfe85f742cea09d3104e561862fca0815066752186100208c90664822844b5d4061840085f24156a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x206f06b6503e619262daf2c289fb647b494f7998928e282eef317c9055a820a41c52092906b49676413ca0c150ff282f94793e081d299c95ae4186e083706eb858dc126e1f370593830043f920a3d0f718218c80f25c790f2d82cec13761fbb04c39a524d37209690fc082cd43c921f5d057682c641a0608b104bc571e63f9209fb046382c4c2e260d750bba93724521a086504b48316445fa0d39067c501e618021fc90b849a6e43cb608c7058985c4c1aea17751b7493724521a0dc705e3825a41ab6175b0f2488bf41b760b5b05a085e841632095d2cdcca0943fb969b9860087f242cb60b3b04dd9a524168209690b2485e84166a34c4ab5cc7f24152674b90b8e87c74113a0b2f0be787b8c189208ed043182424130e30970f365d2e63f920a933b9c912e63f2a0855062a9a2e6185e48b98b678218c121217a504fd8796c2ff66f398f71831242dc97739a81c8a094187a083d0bce8308c4c1a46390b1e99f62a673170b0445828cc16661e9b0bb58386c8cc20822aa9cc30043f920a3d05cc82164194e1e77043b85edc10c609090fd2827ec1bf64e398f2d8356c1676163b312c518e6ebb20b4304118286c1c362375049982ccc173a099d0be58222c145640392c1c550e610ee34830bdb510e61c5e348304e7560e62dde1eaf281c520e618ce34830fd3540e61b9e34830497500e610020c3d06a682534161a17fd0be0833e2cfb30801061e8308c18360e1b051982ccc3f96088b051583534129a087d178687a32ebb30c3d151782af41046307906755676619263125041e87f742f3a3e6f2c289fb66146616d310b05bb66187a0c930f9e822f414460e23049185e4c3f261fe70b6b87b5c13ee086f047787fbc3c7a0b3d0f498364c89324a592bac85bb481b260d9050e9c664116d60d9afac82ad281b30ab537ac97d66182a7758b7acdb564f0b27759850e822daaeb345592dac82794a6b22b9cadacc2ad4a2b25559045b94d66dab20d6938cc832c417da7d28b6acc5f249ab32d4506d45d56618362140aaacc3524d93165598f71937228ab317c9041493964156a5e593f2c94566182a4c99045b5056618ba0d6cbf2cde164d9315e5984f29e16457394e59bd2c91a62ecb30ab505ea85ad4674e0c22bd2cc35242d2a4c99364c529664ac25258b92cc35a4fa515259958b87bbac4b3096905c487b22f8b36459045b5716611160a2b262cc5be415f22f17040059166573a0e1d1ae55e166100217c9055a93aa4b3320a33061985facbb320b33046587b2c2ed60e1b0b3a87f741046081904618232419e61733064585be46b660af8aeccc200411e6088b0664823242df20af906e088c0ab33317c90bb9835ac54497199840089fac16660d3304798222c199208c9057c823c4460566998658972628d333227045b5ea663f920d6905ce825a42fba17890f9a824c412ba0b18ae4cc35a4ec916c999b35822da99330ab50ff282f9459061fcea24cc7c3cc7d208b7064a942629133350f384ccd8ac6eb95099ae0c9e862c1330a3b1a049fc66147a0a3b049d834ec673a1e5b0fad8336c138e167b0f638dba42ff20bf9165787c4a86330ab51ab099f24c9d20bdb1c668d4fc2ff20bf90f2d8313c119e0d390b2d953442e5e17d5330c87f3c3caa0de50b3a8d2e41ac966198600892e414797a19850e8d43ab43308010f9087a3294330801056082c32a433096906e482f241b123578ae0ccdd743f0617830bc38211c148e1e5b0bad8336c17b60a3b05dd821ec3e7608db37f45ffa640760c00aff4ce8bc10016fe9860087f24143a32ff05e48372462622a5d0610836241742352d049c58fa6156a746904f285f94102a172f0fe78c89c85d20be90f719a7a2b3d3173505295a7a683d248d10431820742e2561e9b674828f283d31fc91bae85e1c3f0e08470f2d8356c2eb60bdb04038231c144e1f3b05e3825a46dd255a8a174c5f24d6d244e910d75b3a6cf9264e90bfc8ccbc17f164e99ecb829ea89d31fc90549835a410c641691112821ec14f66b610f2d85d6c19c60b3b04e38281c14a609691b7485b5462c96b699bae85e1c3f0e084706238796c1ab6175b0fad8231c3ff61f3b05e387bec6dd217c910d787f241ad20969040e95d2282d31fc905498596c16b608db0f2d85d6c19b60807046387cec178e0a4704b48dba46eba0b350689971a611ea0ce30b6a8294ae8d346a92234551a63d62486125d0511a6644e17c925d496ea43dde47a9040c822243fba0d6b0bb5828cc16661fcb051599ea63d1a094ca3d4c2324f7532ae7047956ea63dde6ba992b099aa2975317c906d482bcc2de643a98519824cc1ad60c1b0f359ed243fb955a98fe482a4c103a1ee305898368c14a6175d0b9a823d42fa609e90438838b41b614ea98be4828643fd23ba6b354cc164100146a98be4820a41ad20cb13e9482fb4f9520bef05ce8865af9530a953054572a6147a67c91bae8cc0417b61fdb0f2d85d6c138e0a7b05638dba4485e0bf8b054c20747c7a57c9379457ca62f7216c4b794c2ad4dc023d3d1fbe9954469fa1fcf0b978233c19e20955065285f54670a1e4abe94dd92416061eef2694c7f242eee0a6f0b778339c1aae1eaf05bb9b9249f920cef05ce9e0a4121e63491bae85e0c171e17870fc38211c148e1e5b06ad85d6c19b60bdb044387d1c3e760b07046d825a42e9a0d310fae9a0a41b617829855a830549691682986008270c2ca20b41103683634ff931f35065a87b0c2e594fc9ade48243caf93375d33e4c5e1c8f931e5b05ed8d582b7930ab5060a9c044574a3265040e8c494171e0b510b5694b229b930a3d05498270c1676173b0f9d832ec3cb60d5b0bad8336c3c8e08c70ffd85bec3f8e36e905898218c2cfa0da307128210c14a60a030b9a82b92a5937cc90f2d90b2617b60870be64c7f242cb60b3b057d85fec2f0e09c704b48dba41a6217b10fed85d6c158e57490497959c4b212082306a1915c2ee93175d052955d26162a7948b3a4c2ad4182a08f8bda4d498410455b49843888b048a91) (ReplayFast.packedGroup 6 0x1651216457b5618020b3b0f9d8796c2eb60bdb05ad933543f615ad5871a835745b360abd17ad8c91419d542d58ff88c80af9ab0af906ac825645ff14cd5871882d02e9ab0ccf0f2c859645ff144d58600828f41a820b99042c8329c1a2e1e772daa827948eaa1eb71932935541bae1f150bdb51d568aaa0d492eaa56d56156a55550bdb87f948aaa0d4926aa87adcbaab09ad13a7880ba9aab0a591b225d556166217b0aaaac3494d2aa455586eb82fb42eed595584a885a12d2ab0d49232a85e2482a95155951b832e4626d41558fe4824244cce1e5b059d825a415aa219d06d25195694aa0ad504048d40c1b494a55b12a8242410c63fdcb12ac5f243f920ab505498298c3dc608e3043b82f9458f21e5b059d8271c12d20a5305f48594c1b5258510b7987bcc106a0933059982dcc16960c4b104b56e562f920ab50414835a4ff8a09e5060a87f9417ca7994b6cac28f41526178704e385af418c60a52bccac7f2415264de5109b9da542e3a089d0f9b85f3c10c609093902879b2ed2b6695068b90a92cd2b1fc9394a821a43d2e0d971a418305ae52b6c953e4a93f94b92a16cebe4ac20dcb92b08633a4a5b256155e4fe5049b5d2563f920a93284a87e5418aa16370b6782424433a17a4a84ad3f94164e0837061b97c568c2a17090400830043f921ee3248a8796c118e0b130b89835d42eea36e932ac8a434178e0969117e85d6c1a720b5b067c82d042cb209213b0a5245610020c010b2d9a52416820d390490833e42cb27615861185e046ea60c1aa30ac7f2415261ee32e3c8796c1676098704e38309cd29209691b74834e4166a1e490589833e4198e0c5906ad837ec10ca16d50529823742fa65f61049682bb29fcb6de5221c93094ef4a0ccf048492f94d7cb1e5b1d3352f961526165b04e39f4946cfe16d51c568b7b2dbcb4fa52e5253796cf4a71e5215299b94186e0c2f06338333c10c65f24b8f2c30043f92097106b882dc43d2e0c17044b8335410c66524b372c7f24152642a5317287e5410aa0c55245c858dac5cb0c010fe4828f491ca09f50fb38273c126e0863048491494190e4e3905435239680ca0b270beb820dc10c60cd50f7193d92decb1e43389253d96824a5625060087f24147a6e650f2d827ec118e0b130b89835d4106636e926e48a4344eba0bc704b488bf42eb60a0305ad85af43fb20a7d043287a142e120a050b3c82d02dccb0c010fe48596c1676178704e39a52412d236e9059a8792488ca0b1306638356c1bf608650b8482d042f421f5d2fb05119618020a3d0fec85f642d7a0b410524879e4aec14065bbd293e9410c60da32a5253e9610c61fa6bbd2c7b8c18927ca4b3d2c30043f920a3d054985c74113a0be7056b87bdc2ede1f370be782cbc109e0863066a824243cda0c87054387a1c3cb60d5b066d8596c2ff61787066382fec10ca1fd90bec85af4168216e30fc4879e4ba094aa58fca8215418aa68b90b1b50a96aa720dd6be52cb7b41b915ca584318368c58ce09cf2a52c7f243dc60c492052825a4166a2c793852c796c15f60e251d4f502969b92254ebf92cd20c179d5f258fe482a3c199e0cd504849f4943cb60a3b04fd85e94124a16fb0bad87cec70ce0968be92c7f2416760afb04b4824942f1265259a8185e928a4b0c01051e85fd4139e090904b65c496152636e919c68294a824b1e7b06bd8796c3eb608c70be3887b2ac4b0b7b0bbd8796c1ab6237aad12c5dec1ab617db11335c8963f2216e8a912c796c8dc1622586778353c14de16ad05988c8ea984b1fc90534920e2a84b1fc9054983154155e16cf06178218c3dc60c4904848ac143d917fc598928c094135a0ab5064989fac16660d3304858222c1456086b0b7587c6c2d3616f9057c8d61c18460c1b050d8246c146609330b9982bcc19961e9b1ae285fcc139658c50bee9db142d261f55196b5db16156a0c3d06498214c19a609d30b3a82554858a0be30fde87a8a858b6cc5199b9f4a43fd96cc5861e82af4678617fd065c87934dc621fecac62c5f242dba0ae90bce82e74e16160c5840093d1418797f458400830f48e8a4f458b4c87a64426e0cf8b3a2c2344621d4745bbbc94d1413ca169527bc90d14cbf15345a14282074ca894345855a8324c13260b93051b83054e8095545862185d4aca8b504538a2824742dee17af05b792212e28b41450f4a82ebc880941458fe482ad4152665f90ff282f94c48a1f1d044e85f3c165e1ee30624823b4908a0986b122c3004b88a0d4125c2571163f920a9336428215418aa16cf06179bce4189217fb2422c796c14763824a822d3de48f0a7785364282ad42cee6b8506eb5de16156a1e9535c2858da8f0b0ab505d787cdcd70b0c1532fc52e163f920ab5054996614123a1f1d044e82ebccbf20be50597996163dc60c493d02823b2b30b0ab52f42859dc3cee16f732fc87f9417ca5438af42c7f24156a0a93244287a5410aa0c550bd7997e417ca4a85861783124de7233390bfd50a163f2e0cd71e4f997e2d90b0ab52442822bc16de65f9060a87f9417ca4439049b52216eff273051c50835ac2ed61f6b051982ccc2e660ceb0445828ac12360823057783534a40a094cb982c2ad4880a65f90ff282f949a095d058589835d43dc94d0586118386c12362375059985ccc153a0a2b0fb587f7412ba583906a6825343fea0c8d2d028b19c3dc60c4905769e81666720986ad02c218c12120d6d3902cce0c150d52058400830f46ec21efd04d082af410fa0cf8ba02cac7415960a331df5510162d5e4005158e82b2c3d960a330599830ccb8b14005855a87f9417ca3b77056753fe6af623e60bbfcc2ad49ef243f9051b83054563a0acb0f65828cc16660c332ecc50fe6156a65f9060a87f94164e08370431967e2cbf33125041e903e43fb959f9941282ad4107a1fdd054e903e43fca0be5041b830dc1a6e1ee3061185f2418360e1b051982ccc15e63da50515836a473be0d4d05f482cdc3fea68f9056a82c241aa20d6d1987837a2d1f31fc904b49372480f2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f591a2188b9aa63b0c3d04b78e284690a0abcae8ec5c2c18564c58a68ec7ccc562d751d958e916b41596451d9ba98ac5af23b0cad0b57564766eba16af0bc38211c195a0bed0f2d85d6c10f609fb040382f1c6dd24a1d0567884e4156a082521b652876156a6c1d04fc8316415b2168f0be288742d83b0ab5069c87be417720a4f05e289784187a601d066a85a3c64b23deab00ec2a4c11ea17350fb28294c17460ba4bbf6c2ad4147a706d0b57832b4a5da0d39043c831e417720a4f05e293bb48dda0a37044c9a9b410f6167b0f2d87d6c2f0e16c70b5e87af4af5a0a3305658ac74102a6aed056753bb618020a3d04e388054178d46ed9b74838744bf27bacb576cdba43f461ee3068954bb6156a0a3d054982fe410f60c7b053d859ec3cb60d5b0bad87d6c2cb617fb0bc38271c1bf60a07049d884e41932082525b68dba4bcda0ce30b718294c2d7a6d9528b652db6159e436d051b83874ffd1436d855a82fb43dc20815158e82b2c3d9609cb051982ccc2e660c330479831cca8d1516d8b6a83764174a08e5047a579b615266b6105d18294c2e6a08f50f5282b92f4db0c2336b08d1b2d4db0ab50bfc88db417f25bad062c8293c10f20c79056782f146e120815158e85a3c2d96093305c582c12e0db0c01051e82cec3e761e5b0bad821ec16b60847226855eb6187a0ceb169c8d782f75b2acb3ff456eb6147a17f905fc888941bb20c79118450eb6bfd22138bed6c21ec46d95dad855a956b42fca0815172f556b6a20217c8b2d6c2de48b5b17c906499fd142dda56ad04d487a5418ee0baf04c982e4c868a740504f290012ad5b60c527bc87f2415265b95291685c74113a562d0f9b85a542f920ab5359685f3c3fca4d5518928b5141b525535385687bb42ddd70ad8400940d42fba0d5d109b961442df20af9151b89fac12b20ab90599834cc2f016b2d86929d4b4165e0c490431824243cda0a8706ad858ec1391752d8be482ad417ca31251e328b5141b521fd528aa820047b0616f9057c832e411722f9705ac9d852ac5b17c9055a8305464ca312516a2836a4aa6a4a34a916c2ad489aa76b504f282ed4142a0c150ff282f949d1a1f4d3f268305c126e16370593830dc106e1ee3043185f243f925b4d22e69af343cb60b3b04b482fa49ab16bcd860082b7413f60c8705c38231c16261775041982194969a1e5d0510835b28b9b0c01051e82b54d99a1e5b04fd8231c10ca0b130b89831641aea08331b74825f49c9a290d13ae82f1c2d7a17d70bad8280c2fb20b5b0f728252416816ccd860082a4c2cb6098704e38dba416260cc706ad837ec120e0a870432831649c9a17d70bec87f641682088d06c682524bc9a0d6cada6c5c2416124b4d860087f24d3721e5b046382c4c2e260d751b74995641b8e0bc704b48356c2eb61e490fae836ec16b60b190b9882d02fc9b5e8d26265793614ba77490576539361002213710a08874419f20c1b050d828cc12660c330b4582e2c100a08850b9c826442f014c4dbdc68b19c1b2e0c6707178242410c67f8cb426c28ec2c761e5b06ad82bec1bf6341cbfc6c2f241476163b0f2d8356c15f64be506fd8b072f71b4c2530c6910e41892438d060497294ef49438d85498820c3d920da3051d834ec55961e5b066d8284c15f617fb04e387b1cb3d2396ab0c6cd20c3d2d418d862487b8c19d95e8d8fe4912e415254e8d8be487f24152657f50702884dc5a8a0da905f498434f91a0855062a92a12f91b4c25060087f24de1a094104b8835c416e2084106cb87a5c3d92163b15658356c2f760dfb12108ebbade1b1fc9221c9d434199e0bcf062487b8c814a096906a88302418ba20830f6489c6c1b460a3b0f3a9c292ea1b650d1a41834baca1b348304848218c921a366725f2524361aa20ad5062e88832c21b0c17049b858dc164e0b37061b820dc3dc608632d0683174be295a0d8fe4990342e260b1332ac85dd46dd2096904e38354416121e5b055d837a2c81b1fc904638331c3cb60d5b059d85aec12d20d5122ba5003617b61fdb0f2d85d6c138e0ac710f655fd62f924d590fe482a4c17d2627525529c79487ea4c252ada50fd6126e0b27059b830dc106e17d7069b87bb43dc60863065882d443f920c93054985ab41846171f060d8286c12362b0d0519824cc2e6616930b29834ac113609b30fb589d74169a0d63042885f742d3e0c1f054e8794c3ffe099f054f82e7c17fe1f9f04ff8297c2dfe095f047f85d7c19be1edf05ef828fc167e0abf06df821fc2cfe7975044f85d7414a609c70fe38796c19b60abb065d825a48aeb0b0912425e5d6147a0d7f05bf87dfc3cfe0aff063f8327c177e16430b5f85af43e7e173f04c6878fc2c7e0b1f0bef8347c139a0b8d048f589d62dba0d5d23da834dc3dda0c230400830f418360a1b070d828cc12660b330fe585c6c11160a2b1e4e8d1742c7a1fbd0bde833e44c161e4ca3dadc794984a1fc90549956d410aa0c5506d7830bcde7216ad0bfd95094eb6b1e5b1c60556d6887259b506478d20c151d59b5a4da9fc941a5d49b58b56947546ac22f410fed8ed2c2eb60ccf275ac78ecffd176b5840085f24187a0c9318928f1945a8a0da92a9a928d4ba6a169326ea85f74143227eb0599834cc12e6088b051587aac2f56086b0b7582a6c2d3616f9057c8946c2ffa0ab90f9c832e42f0217c104ac8f9041b9e0d3706738355c3d5e092f0f8a98892ba6b585106ae85f74135a5034aa9ac2ad4187a0c93249a8a7ac2d265ad4a49ac2004187a163d1f1b828cc18660d2b05a69ff54156a16dd26ea961441c6a7bd5351ac2d0c10454a35840085f24187a09ed281a85f74103221373dd489fac2df20af905a482ccc1b820d3304b985bac5b8d50358b6e93754561a0c22bfeac9fac166622cf044585be415f21ec1055c85e02f7ab0c3d060d8386c40b60a33059982d0c18b6088b06e982ff415f14dd5855a8324c12a67659108c8308af3ab0839071056756161217a4b4eacdc541b8d49d586008c4043f9151d5859d97b543cb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1b0b75859d494c21fc336b082114557e346cb851c5f241aba69bcb051cb00c47f266a8bf91c5f24156a0c930bce8ca3aee470801061e82e042d321e9904cc83664114e0d01044085cf4ab067f43349182ad413ca09150b8a87edc176e33fd04aa8eff2d2470ab505499270c2ca679830b5b9908c178a09b717a68e3344f3a087b053d8796c2eb609c705038294c6dd23597045a892546c5a0db1047a85ee4150a2910b211c2ad4fb861eb5040a85f94176e1fb7066a82b643f920cb12a218c90ca77a09b70b2282b4417a20be904b482544b2aa0a050f3d8796c17b60db0bee1c32c416ee0b4d2ae18b8fc3eed55c38be4836745d0a0ccd05c882134497d49c386498214c3ea644c3055a95b0c178a17c504db9f90c2d6d56c3be6185adc3f860ab506498234c3da61f4306b2859d49a8609b6be61cc90c99861f433a615330ea98674c3af21826daa9870ab5051a8791289870ab5043a87ad4102a17e505db87edca77a2f9504db5fd0e156a0c9335218214c3ea6714304db90e24f2860ab506499050c2d6e17c504119a60c3da60d650b3a9350e3f6e1e55069a82ee4877a0bb6bca1c20542fca0bb729de87edae2870ab505e287d0c1045414384db9f90e64865e4393ce821ec14f6383f0f2d85d6c1aea09c705039080ad4870c930b499e60c2d6e5b8321c482ad43cc67443043a8308ae887704306115510e16f6177b0f2d8356c2cb61787063d95622e0870ab505e2826d4136e0d650fdb834d417721ee321de895f43cb6087b13ce56e0e156a0e150bf187f8c16460d2305db85c5415b217630632995842ff1558385819c60caf921f76bcc1c2ad42f8a3b9cb4c1c324c11a60bc2b8c1c324c152643891bae85e1c108e1e5b0bad8231c178e36e93e4182e741b3a33fd042987edc103a1f530f718d00af9076c8337815720e745209f8b641c2d34a1061f4304db82cc46eba17870f2d82f6c1b6217110f665420e156a0c9304298230c178a39deb781c2ad410460bc50be282a542f061f83398156c0e18660a33060d82f0ae6070a3d054c8229c122e0a7704bb82bdc136e16b70b5e99c74648617870fc38211c148e1e5b06ad85d6c19b60807044387d1c160e0bc7046d8dba4effa1f770ba68b6d484060a3306b59000c3fb942038fe48324c15260af306a587a6c10a61f5305298275411ea1f35069a825a43f6e0d6919fe5000e3f92095d059895c74fe7a0db0bbfec2d444fe157fd855a828f410460c1b070d8246c46ea0a33059985ccc18660a2b0fb587f74c6fa54fd060a9b3f48dfa17830fc193bf4cd520a9904538245c14ee0977057b973f43eed4efd8400830f415ea16f5052651bf62dde0a3d0bc187e0c1aae0a6f0bbb87abc19ce0cef2e7ed9f242d796cfd865b8283ccd52090eaa7ecb6bc7cdd64fd855a926f413ca0875060a820542fca2de5041e87f74ecfa0b0304118306c1c360a33059987f2c1456517d0b7782074121e447d21be58df61b3a3db4a1bec28f42f061f832bde8373c2eee1eaf067385af410c667c913ae833bc2ca63db4a8bec2004187a094d362e981f41102173d0f465d9f6f4fa0cb70507981f4121d7a7db93e82a641aee607d0bbb5c9f6f8fa08a70bb3981f419cd7c7dba3e829dc195e607d0f575d1f6af7a447d243e901f288fb09170b2b8f27c90ba0d56a43ec2bdc1ade16ef303eddef49f79407d840e9fef6662a51b13700909829f7b485d172f5def64af22e64abdec33d412ee6bbd05375eef62f920829334c5aef690ba08231b6f8b97aa77b0d3505dc90ef615265bad043d829ec3cb6175b0bfd8271c140e36e92e34979b2d37b669906d4526f6b93a5b3d0637829bc2eee0b770f578355c2dde0ce7355e8243c103a64bd058182f0ad57b5f3d19df82ad43f8a5f3d1892833ac2dd60a33059985dcc3de655acb25ec2ad4152a3e3d1fbe8f4f469fa0d4f05e287f0ac17b0cef205ec5ab4b9517f3db414825a2be7b0ab505bc87f14630a45acab9ec2cc47799673d8487833bc5c7e0b8ead9ec2004c87a0af30b7987bcc14660933059985dcc17960c2b06b59666416e60b4b0415834cc199208c9362e820f43fba563d242e978f61a9a094d05e087a842f01563d8400830f419261e9906cc8340411020d3d0b9e87a342c9a0bad05868e79413a60cd32a1ec35941311643d8400830f49b3a6c5d322e82a643d32099904538245c14ee0977057b8340411020d3d0b9e90374e5ba4bdd29ee832da97bb0ab50fe29f272a7bb0a9536ee9777488ba55acaeeede1742ee56ddd84a68593416065edd2ad68332411920d6b067887c2414660bb70bc58352cfcba415caf6ec5dcc3ee608f30519824cc166617cb0bb5820f45cca0b9d05865cb762f920da92ccc82064146608c90fe58f6943ee608f30f46824cc1666164d0be585dac107a2e6506ce82c3281bb1fdd1dd3835ac2ed61f09051982ccc2f160d4b0fe5823cc199267a905818360c196e43890be49f974a2ba0da919fe919749d5217e90fdb85fec168a1e5b3ed6826daa2bb0cf105db90576103a6e00bf2ec256c1ab61ffb232e833c4176e081d17ff519762f920da919fe93aa42fd21fb705a2826dc3dc60d3505dc87b92d8bb0801061e82bd42dea164cb22ed21741785445d86b59e17614661fcb0f465a176a0ba485d854187c0cb881505d861e8324c1a9a094d0f7e96e742da608c30bf5828cc2ee60d6b2ad656e7610020c3d0fee8cefc774e0d6b055e87a841466090d1d025367614560e2b059985ccc2ed60cf3344e566761802353f13ce821ec3cb6165b1bf882d04146217b906d88d8b46a120c85148851a7610021f41056085b32d53b0a332ccc52a76562e429cb94ec31641609529d869c82fe2c53b0c2504b250a76195a7c9d86c1996b2b93b0c1b070d8246c14660b330b9982bcc11e61f6b344ed56b43fb9489db354956b2e13b0d83158b97162c13b0bf9330c85fe2fe3b47c90b2d57c761b520c350b3a53c7610527258bb8ed7fa49741571d85988d8b2ce3b0bdb1c669ec763cb617871bae5ac761002) (ReplayFast.packedGroup 6 0x758b97528f4baab1766a92c809042a8b17668b05c785ddc1aae518aa4c5cc4b4f801718bb27985f5aa3176e8b04bb97a2cc9e60936af45d9a2c14dd6e8bbc458229ca9160ce73345d10ccc215468b851e82ec417b61fdb0f2d85d6c3e0e1787053d8dd7417f2224d07018340c1a59548bb27982c9ac91741531a329742af1177ff32a059982c135a610b0f579f42c16f216ef2b8557c2e2f92082906b4934a4f779570b86118306c12362375051985ccc3ed646fd0fee99cf413ca54fcbe85c243cba170ab52d6983054cda60a33059982b2c1ad60c1b06cd820f4104672d31bfb5842ed752410b94128b514107a1fdd0611976b46c4a0e1ab305c58dc3e6e0b37250582a5497e54a0b85eb94ccc1a6d520b85a885ab41662671d05d85702ecd52094cb605c2cdc3fae740b854a923caa8170801061e85a643d320a77057b8275c3eee6749065b90e2497e57ff38400830f4c9e616990f4c829dc15ee1f77267994264a7e56bf399219cfca97e7671d1ab05cfce143a77d2a9f9c2ad4196e08f90ff282f94176e1fb7066a82a4c16a27af31ab082f6c2fb6083b0f2d8356c3eb61e7b04e385dec1c0e0a051b748361411ea1e432cf45ebce1a6a0a1d16ff8dba411ea080705038796c2eb6165b059d93ad299e709e5064a823e4196d64f3860e965ca89e70801069085f42b1e70def0fa7923cece3a6900b879c7f2415261e750f6a8275412d20a53066e85f4aeee70c010b2d823ec168217b906e256dce16f6177b0f2d8356c2f0e0c7b1bae85fe2fae70c010fe4825c41ae21757044b82a5cd2022d7b0564565ce18021fc921399c1cc148216410534859a4ece616a729998339aece736012b39c2f6c3fb60c3b0f2d85d6c19b6178704e382b1c6eba3b0ea139c30043f921e4104a0825c41ae20869063485a54139258330b8b94ccc1aad7073a3d9996cc3dee176f0427837bc2d2a0b513ed985c3ca66616eea3d9c79dc155e0daf0f4785a5487660c0f299987aba87670b513ed9d9c742d5a0870b6d9c5b3c12120bc91f4e9654acb670c01051e95acc13ea0bf50f378363c16a216ad043885f6c1ab6170706e682a74432d56b38600828f4ee660b990bcc87e6411ee1eb70b4a87f2416a26f3304fc821ec18f60a7b0b3d8796c1ab6175b0fad82cec2ef61fdb049d8a5342d0a0dc9048c8fe5ade670ab7299985ddaee6709ad31999eccc192a4e32bd99daccc2d2a7532b599c5a54a66636f71f7b54cce4ac24a9cb199c5a54156a4d330ff28c4947a2d4d33a7199d4ce18021fc906fb8343c2d5a330128ea8bd042fb61fdb06ad85d6c2d761e3b33a2948629c670c010fe48f8f4b066350f13a9837241792375d07048211c1682175b06c48b372b8670c1b048d828cc2e663b2eaa19c5a74c8672825041e510ce754a66a92419560ce14767b1d304c520ce3dda3eaf29e9540ce6eba34fcb019c2a4c2d0a0b85047a828143c86204cbbe9dc264c1320dc905e4830043f92178904248cc545f9553d38fee820f43d3a099d1cb08f692dba70c010fe4821c45e820bdb05a08796c3fe22d7cb4e9c30843c7149d393d38c612e3a7178924ea5474e2f920ab50649836a43faa167506aa8214ce146270cb369c34cc2dd64ad2bd69c5d541aa55ad38619833ac95a7318520a95cb4e156a0c15355e8b6bc574a23f918c25b34e2f920ab5060a8c6142d060883067582bac2dd609eb0519824cc166608b30b3985dcc2e160d8b0ba582b2c18d60c1b05d98302c16160c9b052d87bcc1b361f330b3a836a4574a4060a6a9c2fb495457553854a9554e103a33151e9e8fdf4ab1159538fe482a4c3f2a0c550f478a1bc2d9d415395d2916b2fca717c9055a8324ca8a64f9305818308c183636df051987a6c10a61f43051a9d14c2fda16dd262993c7456194c5385ce93d8ae8a757fd327e5514e17da4aa33f518b51418461fdd060d8386c6dbe0a330599830cc11e666a92ed653e4e156a60e331d19eef4d126169d36c98385477be098306419568c518a16b52409993f2db2708010be482ad4187a0c9337b18f6941466081d04558306c3f860c2336b08f6543e8628c51cf28214c1b7a1683061a8206413360d9b0b6685bbc12660b3304c882d2c19360d330bc08798c892658133dd85124e156a17e50b5c85d92d12717c9061e8324c982636df0fe18308cdac21f4314628214c19060dbd0b41826f4177a1e9b04cd8366c2f360a33049982ccc11661eb306c5836ac1ad60b4b064d87aac2dd60df30fee8798c3d5a0da90bd6820643de209f10bc885c14110a1f8517729604c2dde0d57067387abcfa020cef04978373c14de177730f45304ef0261f9d0fee829ac12660b6abc09ca99c7b495813858a82a543fed4813861e9bb8cafc61fdd19df835ac504a0abd05199b6c4cbc557e3adf18b514104670a3130656f8e10020c3d32f19c28c2de61ef3049982ccc17661f8b0b7582af415fa7ee2b2f1c2004187a0c9304298be9c13360afd049982ecc3f167ee386a297b8e1a420bd0b771c5f24187a0c9304149d38c14660d6b060d87f7418460c1906ae8214c5f4e099b057e824cc3f160d44ba71c30f419260ceb0f4d8316c7b4a0abd042987f744d7e2824b071c5fb413da16dd3dde9bd8ef7464f63840085f24156a0c932131828cc18660af3040585e2c1a56089b0f4d8316c1b5208530fa187f0c1ba60a1b070d8ac3412660b3305c5832ac11e60b4d353185fa41ba2178104c891a742d9a17c105e082214176a0b48b531c30f41c320d45064482ff416c542638400830f4192608ab060d89c343f860c231eca87d0c518a39e50429836f413360d9b0b66824cc166609910605834cc2f02088906e883862f7470ab5061a828d473ca2d65051989c32c7470c9305658272c146617330f4d8246c7d2955a38be482ad483465f1cbcd1c5b2c139609330b998216c123621f53d365068ee5462d44bf51c324c1ad61f6b051985ccc3d36091b38a18214af5470c010b2d8276c5a054aa3b05192172e5470ab5057987bcc14660b3306c582b2c1ad6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab518c283054d57a09eb213dcf7e457497c7ba68d834b2b8f70bdb1a049beea98f70cad06c18203c3e1e0cb705879354ab0f70cad06f092f7290f71eef06569bb62a0f70ab5059c85f545f717fbbb3e48cc04df770a3d05ed87f6c18761e5b0bad8336c138e0ac715c552eee152a40bcb9ddc3354d09953bb86c18283c152a71bb3add9faecaaa6098ebaddc2ad4178a17c50f278263c4f3a69bb840e8f4f293770bed30dd5c6ee156a089930ddc78dc83770e1d1a875faee156a081d198a8f4f47efa34fd0f279b8043d9e51b1205e828bc2cde17d5394d98e8c2d960d9d19ba5b2ee18027f193be982f241b920b3b04248796c1682087b385dc30842ff150bb841a8214ac1770a590f92502ee3f9216ad1ab09086c17520d51244d55cee58061eaeb39ddecec195e32f6bd9dd2cec14ee2396b59dd6d2418014b3b8fe482ad415266c3b05818a1f410aa0c550b3387abc1b062c030607833ac2dd60a3305998f5fc1b160acb0f4585b3c3caa4ddb271dc3004156a0bc906e48382410920c4905a0830bc2cb6729b0f2d85f5473020805394e5b0ee4ac22459321d8599c472d643b860087f24156a0a930b5695d6c10aa0c550bcb9526c953a0c0f1bae8f5fc2d9e4ddb05e4837241c120849062482d04185e165b394d8796c2faa0bdb362d8593a9bb70ab5051d878ec3cb6175b0bfd87f6cde726c5b06178593c2faa729aa0edc2f8412997edbaa4d9ec6cfa356edbb36d836bc9c665333068759b6e3f920a930b5695d6c3f2a0855062a829543d1e0b51043882f6c2fb61fdb338e8796c1ab6175b06078596c2ff6177b0f1d996b42dc26f390b428d9fc18b22c67380d8308aaeb7330116bd8d4aa8eb71fc9054985c743e3a089d064e87cdc2dde4c5b06f785a54cb0a0b2f232d8213c16a216ad2cad5e56e80b60c00acadc300410e20bdb0bed87f6c3cb60d5b0bad8596c2e0e1e3b06e6837242e1a3202a32dc958448b24a9d0b8782ad4bb36569b1bae85f543e9e353f362dc5ab47f714c5b9412830042d2a499b04279d26c2e1e5d9b1bae93e6c3cb6165b202dd56242cf61f5b049d9e66a9f370a3d051d821ec71ba0bc92ac485e8c1c12095b0b5e9c4ac1ab60ae306c385db2bb370c010bc38291c3cb60cdb051d8236cf3370bc906e4838246405499b92b0891644282562b254e8306c2e1e0a330f4d94a6cad37658505979ca6c2f9e3b7f04848b0446eb9729b9a5e82ad2a53717c9055a8324c14320e350bee8367410a5749bba8d89f3aa9371fc90bd49f46c2c6d789baf7182002b13717770b4a9ec6a913708710fed85d6c3c760bc906e482124dba56f1b8600960cc6eba0bc906e48cc5485a97b1b85378302417921e3b0bad87f6c57ea481b39355f46e19ce0d57368dc5bbc9c354d1b911487c1aea370ab50ff282f94cf49451b86008bc0c6eba17830fc1881c42f0e3131152e8796c3f020bbb049c5386e3d5e0a6f330d5586e2f121f6cb30dcd43c90360cef0b56833bc2d2a421b320d8794410e1421b8fe482f6c3fb61e5b0bad82cec3c762164b20dc3004fc560dc9051d891943c75481b8fa693faae0370801060d8386c14660b3306198222c659d4feb869b829bc2eee0d573735996b4f5d60c01051e9bbac2d2a362b1a95828ec3cb6165b04ed8271c16820849071883184140616bd363587af42cfa0c0937d589cacff1a2c66b775c30041b1a0b410b2d8796c147623f6bd75c7f24147a0e093875826342d2a362b1a9585af41476163b0f1d8796c1ab6175b059d85b6c3fb6716b28b58f4e2e1d716950fe48d8ac6a560a3b0b1d878ec3cb60d5b0bad82cec130e09c7061385b6c2d761fdb28b5825a414a208712eb5c28f414a20db105169c5ac2d7a0ae336958b7b42eda086d06f45c5ae8cd60a3ca8b5c2fa41a62562b06d885944171d6e6bad358356c2e76090f064a9df4a8cd7097d0f3e83882b4d7163b1a9583254121d726b86ab829bc2eee0ce70f578d43c1a6d6c6b860087f241386165b059d826ec1a0e1f070ba382d0412d2174d06c6838c43eba7fc91be55beae18021fc905d483024b95655ab05a08248410920d8d071885b2414761e5b3d51834e41002213712b08e1e2ab57165b05ad8796c2eb60bdb051d82dec12f6352b05ba87c541a2a0dcf04979eaac12a20b8f3e15832e4e4557aab851e836c4166239b5050282ce4f8560b8f211596552b9570c010fc085d043e1a0a512f9582b6c2db61e5b06ad879ec2c76352b068a99cac5ff2092eaf95c20041c420c59109b89584659d672b85ba87c541b9e7c2b05c7820e4ec5629ad0b6d828141ab617db2b8e5b4ae152617750f3a837541b6208710529828b41c5a09e30be95c4ae18020a3d06c68263466117e2b84249c74abc570c231e6789a541835762b8b289e752ac5717c916a2885041b520c1b05ce83644ba91722b909b829646c066c2aa115c35f41b097c2b909b8296411f16c2b840082ad442820a590f2a8fbe414361f4114425a0ae2ff2087b053d859ec3cb6175b0fad82cec3fb6093b1ea05df2e889616ed05f69b12c16f20cb12f8585bbcd4961f4d0bbb82a5419ce1eaf3b6582ad41aae0a6f198a8f4f4ff7a555320ae8fdf4171e0dcf1a7e885043caa0d4f048d8b864ab4576cb851e87e0c2f060d57053785af42f0e1f8704238311c3cb60d5b0bad87d6c17b60b7b04fd8201c168e08c7051387cec12f60bc70f7d8dba4aa960b8f1cb093d2abe9709690fae9a0a29e9717c90fe482bcc2d16178b0f4d836a43ff20be904b4825446c5a1ed52b8e82b4447196d4b8fe4821c4da923cb4aaa5c5f243f920ab516a2885041b52091b05f485ccc12d209cb2ad482494125e17e50fea859d42caa1e5506e78218cb3a96a4b8bbb8339c3d5e0cef054a829bc1aae40bcae25c355410a56c4bb2258243a98970a9305298368cdec9644b957399b4a889721371def9162c504a083d12b09562ceb164d8b06ab8339c14de17770b7787abc19de0a9533e48dd74156a7f1d32749534469fa092f06a785f945b5e7e52a6c5d922c121d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2141050d824cc3c9616951a879146c162e4f573fab85a5c3caa60babfabc242410c634833fc653d5e156a0be50ff28265c69061696bdabc7bb4a8655b578be48324c2d260d9d061185f7418360a1b0519824cc1a56166b04d9832ac169a0b5d11678d47410520b90b8abc3674459d5157860d8246c146617330b358272c492e1674bb2bdeb4c15695657840085f2410220c1105585695e2f920c9305ca85e54172e7c56b12bc2af43cb221d0be2bc5ca4172677ed04075315e88ae2b44ba2bc2ad42f8a1fc506fb5115e15e60a333aac5615e1c3a3482b42bc30f42e860a45042282af43cb20b051a3c823e2df2f0c930579837cc146608b3060d85e6c10a61f430be152e5e156a170b05658306cb40e08f8becbc5bb469055d97bf8e99f24c9d2356105ed87f6c3cb6175b059d878ec66be0c01055a8cbfcffd20dc905e48373c125e0de52d4b8243c6eba28e10bfc56a5e16f27296b54bc22b471be7edab94bdffa465fe092f344b8373af92f0c653c4b822b44f9e77cb1c6f834dc903635cabc4bdbdec19de68978b5682ad4982e77cb33a39d45c171e4dc7052c879549ef65a471cda8353c1ad20cf1198093f1c17b62ba50f2d830cc52220a33069c85c2c11f17517870282d44c2ce0be90fe48d584a3aa0bdb0bed820ec12d21e5b06ad87d6c3daa1e7b04e385aec2f76177b04138381c6dd27ce6a50bc2ad419260a5927bd9ca6c100a08353cc18214a982f356105ed85f6c3fb6083b0f2d8356c2eb61f5b059d826ec3f761e7b047d8271c184e16bb0bdd85dec104e1e3b07038dba4c3ce0c0526f3823d417aa0b8f055a87954880e729aa6f3c79d418020d3705c793dec1a9e39b538a385b143f420e1d06e45879e3f920a9305a8834dcf9ce1e7504ea87b5414a609690698833746f9662e71bb385b0c50cd62e7866187d8ce1e57ce7855a8324c152608f5301982f5418b2576705028353c1b0a0b390f21823e4608a0a530b85859d43ea60a3306aa8b3d2aecf0c010fe482a4c3e6a08b504b48294c2cba1e430ba9837a4134669d2aeb3c7dd412ea0b75044a82c542d2a596737bd834dab2cf77cb2c3d87cb4115a406722e35859e2f920ab506d4833c412aa6c6727e3825641ab22ff9057c8bee42e161f0b041a828cc12662d6504d985fcce4496c67855a8324c574a0ce10619834cc14660b330f5982fcc15960d9b0fc895a9a80cf17c9055a8324c19de0dcf0497829bcce8e4dc7070282d44c54e2ba506708cc0418660e33069982f6c1466093305998796c3d660bf3056582ecc18160d9b0f3d87e44140a178522799ea9c1b520cf104aa95a9e2dd216750bce942eaf54f0ab5064987f54b90e167506ae9712ac54f17c9055a9989c1ad20da90fea83224d14e17b105688e6d49f0e5906b453c2ad417b617db0f2d8356c3cf6178704e385dec140a1785329385be42e16088b064593e1c14660b330b99836cc1a961ecb067985f442cea0b49045c9ba82ca4f0ab5051e82a4c18b2095906ac82e145ff216430f218bee42d7a0a5306aa87df43ea62fa6b313c5f243f920ab5051e82a4ce40e43c705ed8796c16761e7b0bc38271c12d20a0505f4836a419e2095527e383164170a16430f2185af414a60ac3066e87d8c6c1d4fc7855a85be43e16088b0645824cc166617330f2587b2c19e661e10f9250f1e3f9217b13480834c478a14dc78602879ec3cb60bdb19805171ecc8e0cef06e7824bc14de6cc705c7829649ef65a4706a7833c4a58e2ba51980830cc17b60a330f2d85c2c980e0d3933a454b1e100216f935bd85c2ca28e0c8ab663c381416a2720706c28790c3f920a9319809475417b609690f2d82fa41a6208fb04e398d1c14a60d4f0b6182712ce8f0af30f79828cc1666170b06998f3b4574a7cd4b1a3c5f24156a0b39283d825541aaa0da91e3787bcc14660b330b85834cc574a0af8b8a3dd91c2d895147851985ccc3d220c33067985e0415120b48bb23c271415860d78b323c7f2417524a8721c35691e10020ab50f2a829649ef6584732839adec2e161f0b27c3828cc12660db304d98d7c42fa1584795d28338418660d33051982ccc3d660d8b0f4585e4453094f878be485c2c19160a330b9982bcc10160cf306d49721c191209dd046450e1e19de0dcf0497829bc1aa2458727bd9d41c171d4587851e82a4c1a9e39b53aaa82f6c2fb61e5b06ad823ec2f0e09c7041382714158616c30b5e8294c1346165d2aa252a1e18027c87067797c1c171d42878fea9ca6af90f09513a435721e156a1fd5064483862e90f0a3d06778317410e217db06ad85aec2f76177b06f489c141a120d7d0f1c57c1e1b9e092f06a893dec1a9e39b53aaa82f6c2fb61e5b06ad87eec11f617bb2dbd8271414720ac30fc0835e2ea0f09511644821c2ca0f0af90b7c82964e9a95907859c82be2d20f0c01051e8350417320859070b859dc1aee16f704fb9efec1c3a0ab525038375af40f16ad103c5681e2cea17552e035281e1132477ab903c7f2416f65a250f2d834c45af95c078f2c8a3142f854c078fe482cec7dd1540784258352cc5394407856585b2c3d960a33049982ccc1866168b042582e2c3c96088b30fd53fee3f920a93059d8271c521e0968bdfdc2ad4e5f608990fda831d4568a0dd7057987bcc13e61695051982ccc2e66170b06c58592c1a660c4b04c59ddecd5f661fb84008296411f236030b7c85e0411821f41305d83414144a0b3904025abee2f6e0863297d5cbeedef61776a97dc242417923e9d0fd25f3ee10020ab5052c879542cea0acb0b6587b2c146609330599830cc1716088b0b7c8d80c2f021f4104425bdee195a5332a7bdd15ec1569777b8f5b97554cef70cad0bbb51deeb0f61776bdbdc21742cd95b7b859885b12d6f70ab5052c879542df2170b16c287c2afaf71fc905a89a40417b62c890f2d82ea45221457b8bea82ce45889597b8b569a0aad2f70ab5040a85f941b9e5e7b0497505ee2f92767b0649579ee10c62225246891282ecf7099506ca82e542f2a172905c9884e2d4f7) (ReplayFast.packedGroup 6 0x37dd05515b87e100217c9055a830f43e9a65ef0638829c42ce21e7104548249c1c2e1797052b8235c3e025fef06da9207c1ba60b43055e87a34181a0a4ca40fc30f43dba616f05a6833342f7a0ca2aff7c324c15261fdd3ad78257413a61695070e82d94132e0c490f7190e341c127ca50bd18368c14da712b05299a7543ed965efa4b7820042f920ab5061e8324c3fc208110608828441c220e270f938599c16ce09e7070085c0414520b29170e85b34501a0c0d06d382af416865d6f0fee9595c13a61675040e9edbc81de0ab50b828795411b217f106f08332281df0c3d0f5382354eade094d0664823242ffa0b252a1e5edbe1a4e1e890b4a94dbce6df232b043354dbe187a1765065c85ff483b55d6f855a836d43dba0dd2bab7c3784cb6e0aa6b2b7c349c3d121695119585d9410cd496f95a288dd47cde1fdcb0b7c2ad411321fb5040b832949cdf1695070e919baacdf0ca33337c32948cdf7f570b4b5e9bec9e6718b049b8375c182e6e8aa937c2a4c17b617db0f2d8356c138e08270529827549895646f846985bf45f4d786f85bc832544271686fbeb98305a90df5e3d04005c1be16627d7aa837c2d9c14ae08af0bb7829bc913a4fafa457824daef5f0c3d055e82c343dfa0a4cbdd7c324c107a1fdd0f298334c10a553afa6ce9a174c9f943af864985a4c11860bc2b6d7c324c2da60bc2bad7c20042f920a710b3887d24102d59af84fc9a6be10f60c7b0f2d8356c980e177b0f6a96552bd5f080d05265babe19d609eb0519822cc3e665d1ca357c200419821f4106825aabe3d1a0a4ca557c3004147a0b990bcc8216410ee0db70624834d419ca2ecd04fc592be3f161e6b0ff58a57c2c8a08c2a457c3004156a0a3d067a827d41bea0bf50bfa82d9c14ae097727279853c178a17c50fe2829d42f6a087504a78363c1c1e0c95060e8378cf69e421b05379573c3dda534f13f885c44f39e660f06e482f241676173b065d87dc412121e5b06ad8336c139e087b04038321c118e088706c387f1c6dd20c3d054982cc4e21e0a530b29827541b4608f50589859b416da0a9d0b968350c198a09f9062c8ba142fba53cf23a78f69448ea0a330b1e8592c1636674ea9e7c5fcc3fe6093305998286c12961f1b11da99d3aab9f09ad34e79983cf39f0a3b0f2d98d3ad39f0a93059d85cec19761e5b06ad8336c1476087b04038321c118e088706c387f1c1b920bc91b7487dc4121209cf05989c43c14a6165304ea8368c11ea0b130b3682db4153a172d041e88dd41a860cc505b588ed413f20933062c8792c2e36674f865185a928e9f0b9d0b745ed3e18120bc90f1d85d6c3fb6571ca9a7d0d3c3cdd634f859d9c53a869f0b5105499b16c2d5a658f05ed85f6c843616c30f2d8356c138e17073b275c53e3f922e0f27c75853e2d2a0a1d37275f93e7a5e25612ff45b93ecc9e4e4f8656829baec9f0a530b2e83732cc9f404f05819a13c15260a6f1601833ac14660d6b2e8782cec2e760cbb0f2d8356c19b608c706c387f1ce21e2becb427cad143de60b330b758b00c14dd404facc7879bc65ce282523c753e3e3f920b3b04c39586c12d1478f85499743c1676173b065d8796c1ab60cdb06438361c3f8e710f05298368cf6f5558f84a79963e166216ad3e3d9e81ab31f1f4d14129315c156a0c9305499743c1676173b065d8796c1ab60cdb051d8321c170e0d870fe382f24831a09090604838bc139e0de5338793c3c3ea6083505298368c2cda0a9d0bee85b4c10460c1b048d828cc2e663da504e58ec0a9e1f0c9304298e5843d35670f855a8324c15ba16930b29836741aaa1e5d06118f2741a46166cae87c2a4ccc1e0a3b0b1d8796c1ab6098704e382a1cc21e0a533887c5d7411c6176cb087c7f241b46166d054e829742fba096904ae9586acc1f3e210fe45183e18020a3d05a0836341c6208493d518d8b414066c6abe07c5a546c5645f72dab938cc1bee350f1a95828ec2c761e5b06ad8271c2ef608271b74828f419260a9306118306c14660d2b0f4d82d3410a61f5305298368c13aa2ded057185af41486097d05c285d4c2e220a9d1167517de10020c010fe48850448b2562b060d9f1dc17d20a330bc087a6c1242529b267b8d4acfeae0a3b0bfb8796ce536165b059d8271c3fee0b4104b487fc44e554cf78600960ccde36375d1a1882f24e17649d4b47bc2004180217c9055a824dc17ae65b7054a9f1042fae2141122c958ac18360a1b070d820a41466093305998202c2d160d2b067587a6c17160cab06f585c6c10b60a2b05a694a6cf8ee1781049082d0494ee16750b2a87954106e0863370085c2413b2375d04328acbc2f0d4a77855a82ed4d8ee707731db970caf8ef0a0d04c8978aad8ef0ab5061e83674ecae0ccd069185ef4e76e16a306f2830dae0ef080106498f69410a617dd0fa989f74e76e0c370b44838641ba20aa1040287934119a1f04b9dbc7b8cfa6e51b0b1dbc20048d3a1f8d0bc08333416420d2131be83862cb6f0a953e2099c746486555336a585e0c6eba17870fc38211c3cb60d5b0bad8221c3e8e097b058385d34f96e0e31069882cc41362370905028cea2f96f1fc906d88d8b4be954cb7840085f24156a0c710538859c43ce20927070b85e5c14ae08d7048087c0418520d293a9b8205c17da17490fa48378413ca08150bf282c5c2d2e09973f709fef2fa6f375d13ae85e1c10665224ba9bdb35c3e2e5b57055a82a4c13860de30b4a8d43cfeae4e331a9585a5c162e0a3b0b1d878ec12760d3b0ff28796c1ab6175b0fad8336c167608fb04e385dec3fb60a0706a387b1c6dd241d72deb961443ea60a5304ea8368c11ea0b1305ea8298c15c61ee316cd8210c132e0a4305b28c844d7ad5bd78fc69a75ad7af164b060d82c6c10460ca306a18a314154a0ca5064b831642caa0b3115f8823d42e8a1e84b4ebc308cbc560a1b05c8824cc136541d7864987f7418460c1b0519836cc2d16178b06a5859ac17a21ff905ae8a03413a60cd3064b82d9446560996b66bc2ad41c0a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdb1bf89183b81830c3d064987f74677e0d6b0fb582af4146617330f4d8246c10a60b4305e165d0618021fc90f208250418e2097106b88389c112e0a970b8b82a55ba820ac9051d824ec3cb61f5b0bc3859ec6eba17f90f6c8c3b3ba830c93060bbb5072a8266a9069996c0c16662a2f06cd8d5132a830c3d327e94ebc545e1efd171782bcb72830c935440b490418360a1b070d8246c14660933059985ccc18660af30f4d8382c3c96171b0479828ac3ed60853358e820f43fba0d5d4a40a7a0553020c01051ebc904173217990fcc8329dd4831ef70f5b823dce0de0db6f920c300563021fc8e920c2004187a0c934ac08be9c10a61e9b04cd8366c2f360bc30519824cc166608b306a187bf41566177305058592c17960c2b06b582d2c1a660c4b06f9a5204149a094d358e820f43fba4a19056082eb41b5a16a554c0a5e0412ce1e770557836bc3d1e0c0f5bc0c593c152a520acbc0e6e04eb5e489d049b8375c164e0bd7360585f5b37030801060087f241a92169505f09bcfc3e020b21061282d959b028d81048883444162216e704d3b7a042d4dcd81a55782adb1b03d5810427963cc2e1dd581b59f922fb2b0385810519835acdb5e1fdcc2c0c30f419d60c5b055e82d0cdb5e0dd2d4c0c31c42e2e489d054a9a1bb630386810b20824441a220b110b738269c2d4ebe81854ab7a062d5a468acf40c5f242f2e0c0f06d492274152a099d0fb4858dc1946081d0b529b6cb0d031fc90549941bdc5020c9d0427837bc3e9e170f3ec485ab416a20b31234578a0779020b57064b87c5ce8160b16de40d2274103aac810b4a934cb59030b3725dd82f5b190308010bc082c34151a0a4cca40c7f841c4e1f270b3382d9c13ce0da7055382b9c152a42bed440d6dfc17860c93060d8246c146617330f4d87dac10a60cd30fee7fc06100217c9055a830f419267ebf0531bc004150208110608828441c220e270f938599c16ce09e7070085c0414520b296b00b1404b6fe0823060d8246c146617330bc5833ac3d361f6b055e8214c19a6280d0b3187f741b4e0867044c82c541a4e0a1d119571406187a0c930b499c55d120208230b7e82af518020aeac480c30f418360a1b070d8246c14660933059985ccc2cd60ceb0be5828ac3ed60abd06fe82934161a1e9d144b75806156a0c3d0649858f51002bc010b498308c1436091b049985ccc10b61f6b27ef97afcf73e0899064c8349c2d2a0e1d23cf9d97b78030c937a008208c11a6085304cda300612663c02fa00c324c18360a1b048d828cc126617330f4d829ac3ed60853066982f743f3a0e0d375f62006181a3ccef800c20042f920ab506499b6fc18e20a710b38879c4124e0e170bcb8295c11ae09010f80830a4f0fe0899064c836d43f6a08170b4a915fcd1fe72ff14128a6d4181a0c1b050d8386c14660933059987a6c3c960deb0b8d85acc1456085306a68334c17c20bdd0b4e9a75cc1761e590551831f2e5ff0c2306498306c1436091b0519824cc2e661e9b053587dac10a60cd31b8d82f72d1ff0c3d259f96dfc10460c1b050d92dfc14660933067585f2c157a0dfd0526826b416195b7f861e991bc19254b7f861e8306c14360a330499833ac3c96171b055e837f4bd5e081d2b37515fe192616931d738308c18360a1b070d828cc12660b3306a5833ac11361e4b0445830f4e8fe163d04b1825941c3a4e33058b971fc2ef2221d21df571fe187a0d4d043e85be2e8ff0c3d055e82ff412ca0d62bc3fc308c19260c1b050d8386c12360a33049982ccc2e661e9b0f25823cc3ed67baf3ad787f742d2a0cd3042993f7c194a0e1d21dfc5a5c121208631e6e5b6fe937e0c23060d8246c46ea0a330b998b6bc7cde3b04a4dfc2ad41926171918da8234c712d7ebf84d6994fabd7f1e9d161f5bafe18360e1b051982ccc3f960a2b35575eafe518a0823060d828cc2f16166b140682d72857f67c932749fc74a0656cbf8600828f41bea17f50fb385dbcc29e0936ac5fd9f246eba61e8a45fc34bc169e0d0f059b85a5471797f3f856482874b0656f3f8600828f41bea0bf50f379563c1b1d7b3f909b9df2cf4dd6b3f850e902ea967f0c3d0649830ac14560a330599833ac3d360e1b055e9a8d410a5653f840085f24156a0c932acf85a4cf1be0c710538859c43ce20927070b85e5c14ae08d70480834a475ce0c23060d8286c1c36091b0519824cc1666173306a5859ac3c9608f30fb59e77c9fbe53df0f29832942d2e089523ef87f741132081d3fab8205a9fbf0ab5064987ed412a6083ca3efc324ca7be1e530f6e832949cde75aea9efc2ad4107a3c9d044c836d43e46081705b285a5c2d2a585704cb5e77ed3be0d9d144b5a77e8dbe51df23cf87f72a3bf0d6b05b587dac146609330b99833ac2f96091b3bd78208a8dbf0ab5044c87ed4102e1695070e91e7c18460c93050d8246c126617330f2587dac17ba1e5333375e37e156a7b9f0b8c87c6411320c9906da87ed4712e08010be48204414220e11071387c9c2cce0b6704f3838042e020d270b4a83874e2ae479f3b2f8eb9c18460c3d060d8286c1466093306b98352c19d617cb055e82c3449e20a4d06d385ff4cadd765f861e8324c18460a1b070d8246c12660b330b99879cc17161e4b0b598222c14561f6b05f887c1417ba1ea70f299fe7c1a9a087d0b5285be42f4e2f0305535fe7e17c2759f0bd38242410c60bc92c2b9ceea8f3f556106115ee7ed73e2daf32195ae7e2f920b292cdc90e7c6c860d6aa1cfc2ad41926083d04a99455c1845759f86ac85a92ab3f17c906498308c18360a1b070d8246c1a360a33049982ccc2e6608b306b982bcc2f160d4b0fe5834ac19d61e9b062d879cc1c160b8b0f2587d2c19560a6b0b8d85acc11e60a2b04e587dac14e608530fa99b87c863e6f1f0fee820f43f3a0a291f375bc7e156a089915a287f841c4e1f270b3382d9c13ce0ae7069385a541c3a40baa18fc20042f920ab5061e831c414e21e7104938385c2f2e0a57046b830a43f3a083d0fda985bc1946) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3d060d8286c1c3628af0519824cc16660ceb31be82e2c2f960a2b055ea32041a9a17c104e082213052317c9061e8324c2c7ac09114128e284107a1fdd7848b978418461795060d8286c1c362d2f0519824cc1666637d04d982e2c1456de1106a67c2462f920c93504885ca41726479ed048ce5853821c0918fe48324d46221e690f4a8259c10ae1e77055785ebcef9616377d889ecfc1846282518ba893d475e9fb119412891644ac20c23041e87f74bfd20c1b05198bb7cc6fa5d9b321d836bb462317c90649a584418460c1b050d8386c12360a33049982ccc2e660c330fe5826cc17160a2b0fb592a74bfd266a91c50820f43fbace11508882e542f2a1e670fcb859dc175ef410d088c5f24187a637d2d0c82935bc23087d04868221419d21790e708c3004147a09f50f2b822bcd97d96118600828f5342209f50f2b822bc16de77cb365f66846536a0c1b048d828cc2e660c330fb592a747142083d0feea70443cce1f970b3b82ebdd8219c11b1be9ecfbd82317c9064982e542f2af4118b9482e4c875a080eca08c5f24156a0c9306f1bdf84123a0d1d058e87b9c1bce1f57066b85bdc2f5e0b6f049487ca417ba0d6b051982bcc504a0bc50be287f142e9e22010587a3f86152aed20fbf0c5f24156a0c936fb087a54132a0d9505ca85e5414ce1e6705cb87e5c2cee08af05d7838a42e520b936970838142f8aece1051bb6784101ed5e10b3a82b2c1b960a330459823ac4c861fdceaf0c2ad41932786ef2f0c30f4184621d1070d821f416667f60ecf0c30f591c2b2e104d7b0784c4ae0c3d7fb08208c3dfa09fd58708253383c30c3d0b7082d84562e3945071985de43cb2093313c4886e4157a0b4b05278208c2dfa0d6505988350c105e0d351ab082f6c3cb61e7b047d830141389b2e19de788503a5c3168f5c70bb384146e169535f98203c4f9e09af04d689d3bd9c30ab5044c859d415961ecb051982ccc186608f3051599aa41992486f04646e386156a1fc504128203c152a417ae470c27acdd5e08b3268e6c3861856092b0519822cc18660a8b158b82be3fec30c1b228e8c55bbec30ab5061ebfc04178a17c50fe28209414ea09b50bdab9a842c7a1ebd71b08599c12ce1797042b879dc155e1e8f06078593c152ae6c161d0858dbc6c3ee61055382c5c1c1e16a70b8785c5c156e745705fbbd58587420bd6fab0c5a54143a0a3d05498d8ac2d7a0ae34f308c5d41a86350f1a958280c14761e3b16f68796c2eb60a1306d182cec11f609c70fed8281c14a6359715f867986d67e0d0ef730f49841a9216955b30a6983ecc30e1d27196d98618020a3d05cc85e643f320ca7068b87bdd74c31eb72cd7836db34c30c010fe4a2a841282097106b8831a4fe7dd261f630b7185f8c2c3a1049b8305d18c1fc61871382d9d18c1dc6186388295d18c1ec618f938385d87420dd6c630f5e843e9aa4610f9b85f5c164ed3c0d230c20042f920c9347d0afe8414e216713ad78e00c2ee608f306ce828cc16661e9b0bb58386c10a61fdd0b6988ed37f43cd2118ba828cc1ad6083d06ce8e3d31f431fe104f3b4f043d4dd7a1854ab6e858f420b2755d071e877742c3a10ff0aae837743092755d076e8613ce08d761d087cdb57431fc971d087f5c2fae0b37192199c75b341e3a1e8d0b96858743cd210519835ac1836cda11c7a993f4b60666a8e6d0c324c2d2643af7a5087fac5c8666a8f2d0c7c5c6486671d0fe48325c16aed9a194a6a6687534209311fcb6a68618021fc90518824c51d420968e8d0c30043f920da70f5382b9c16a23243338e836c41462093104b487b551d43d6a10b6c8d6258041d6a1adb9a1a84b2a9e6a1d2108594dca42a8a0c350c23143e8a09f9053d8e0fc2eb61fd305038d65b15430c010fe4acb0585420a410b348fb7cece5c2a18600828f5d9420b990bcc87bdd4b81eca1840e938cc109e9ac10fa77d286100217c96c50859c41a5275af1dd382d742ee60a330b3576286a75ecd21354e8dd2b51430a935b9085c3c181e0d0f3a2b82fdc2d5a0b51059882ec417b61e5b04e38309c6dd20a53045a85b0c2eba2bfcdb90c300554428b210f20825042eae0897054b82a542d5a0b5105989262c687e0bb0c590f8c843cee0aaf06d7ade043d1de321de10b5484152abd212c798213b7a43ad2105a785e3dda4332436a106b4876a423560e690c30cc15e666a929d76d486ce3ab420ea90c300584420a3cf290c20042f920c3d06ce8b6d4107a0d6b05b585dac146609330599830cc10960d4b0675826cc1c161e4b065585c6c10b60a2b055e8b8741aa61efd0b7e827f4129a0a4d2f578ba14141a16a305c8830a47dda1781051282c842ec9aa21860087f2414821641048883444162216e75f408269b84430b990bcc87e65d481bc21854985dbc3cde094f379f9b16c2d86280f05ed6d086857e088eea10c2cc5b041942186ce89c541079a421dca087d352e829dc147e0b5f03b0431fc9338e95c741b6209690b2887cd58042087b1c1f8796c2d867772e010c30044f3a375d0bc187e0c148e5c83066d85ee457fd8fc18b3385e5dbb821636ebe0eef043fc21f2705b38279c3d4ed3c105536ef07d7820b176ee082f5bd78393c104938385c14ae08d70f8bb4f06103a65b6c9e0f77043e6e0937059385f5c103a0dd732db77707da820c92cee0c3004147a1695676082e642f320ca70f3b87bdc156ea5c184fc820750b83087b0b3d8796c3eb60b3b049d9983b53830c01046b8325c3e2e599d338e8dd742f061f830bc38291c3cb60cdb043d8236c6fe23ee52e4173b074d820967055787a3c181e164f7360c28753581a6c1d96087f254582dac10553a4b03b5838ac1496066b06bb36375d5560de56c53a2279cc560c279cd7e61ea6d960c7d9c2ede48aec960c7f257982a2c18b3485a9c6c020a1d2b396f307598208d70f8b9afcc162dacc1e06082574103ac4c10b879d15c17ee287d44608d4ab89831fc90549938cc113a084f2ecd8dd749f362c613cad6230614761e3b0f2d85d6c2cb6) (ReplayFast.packedGroup 6 0x6922ccf8c2ad45cca357d051987ddc1b1635610b56aa2c4fe3a67c9338e982742d6e0bb70f2a88afb3de30ab50fe2a3bc59de30cad05bb63bc6156adaf104ebbebc413ca0be50ff287edcb0ae0bb6fd78e53c41b060b76ed78d61ec16ed9af1855a8795414b2a4f1068262bc619d616eb051982ccc1b160acb0f458366c942d82f18fe482a4c2ca20db104988d65c12d20a530f6a83424699db4f1c1b8b2dc4630994f1909b823e3c9e36a7b3be5693c61b160b8b0519824cc19d60a1b1e62663c63de649d316a26a3c613da09eb213db82c3e1e368570be16c3c62f920ab5283d85f541672175505aa9be5c972e0da9051983224a80daf71855a87954c3f58f71867585bac3dd609eb051982ccc2e6608b30b858362c2c961e8b052587cccc3f5ab7193a785a3b96e30ceb0b75827ac14660b33045985ecc3de61f331c6760dc67cca45acfeb8c9d3c131dbd718fe482cec59321fc9059d826ec12d21f5d069882c63aae3250f051e655c615e60d4b19fe695c61ad60b6b0bb587dac11d60a33049982ccc2e6608b306d982bcc2f160d4b069585fac11361e9b04d982e2c3c960cab047985a6c1236f670e738c5ca41726786efb38c372cee45b6719bba8324bace30ab5064987d0cfd460853041e87f74133639e50499830d4c95daa7185498294c9ff63832f938c28f414060c030630649c62db21f510b868981384e36be50b2d609c6195ab930fe38c32c508e1bc719b158dd74662a6cbaf638cc0944ac208010be4ab0c4ee3a1ed104e885e043e224d58e238c3134ad018471855ab1ec41132081d6438822b4195a60bce438e9ec412ae77cb05818f8f4b8f6697b40389554c171d8071dfd88d58419ddbfb1855a905747efa69bb3dde8373c69fa1e5506a79568cc7460d9d3cd169ec617da81b0e3d8f6ac43e9a08ad50d8960cdf36281b10f76b56c416062c03054185e3419d616eb051982ccc11560c1b0b9587f0c169a0ccd06ce8a31483761fd71f1e8abf3ab632d451412895846a56081731809a3dbf3630d3704ab881c417920dc944d89315d1e6189b1860082c0c17f217f90fd0830845629a1b18b768cd7d0363c9d1058187c0c15062c03067582bac2dd60a33049982ccc1b160acb0635835ac18361e6b0f798366dc261dab1d158b4ac565620cad64e885bb4e132ac80d958d5f2419ddd2b1cc58832b5b162c9d0d158c2c0d31620cad0f8182a0c58060ceb057585bac1466093305998362c15960c6b06b58306c3cd61ef306cdb84c5b16316ed4ae8662c61a6e6b3f06776a2c610f60a7b0f2d85d6c2cb60b3b0fed9acebc1630ceb0b75827ac14660b33045985dcc3de61f331cd76bcc61b3a0b4d1a8e63cc61a6e589b368d6dcc6850e0ab4eb98c28ec12761e5b0fad8596c2f0e167b1a7e6ecc615960dcb0519822cc11d62e64e598c7a543cce0b97063b859dc3e5e1faf3c8e82a559a620b030b57b27442dda0bed1f90828db9a6316af6a9882fb483760a36ea98f27443e060a831601827ac11661f334c986e4c61bda1e8364e8664c6156a417b064c97fa4fe420a37050e8cc546c566cbaf098c5f24156ada310b8c87c641132ba314b18836a418e20927070b85e5c11ae41bb040b658c63fc20e270f938599c13ce41bb06936e8c7146217c8ed18c20f43fba0a9d04ae8d8fd64618a3185b38295c1b51b231840085f25cba29c3104088284414521f9d27ef87c158ba19c31e618919846859ac31aff487ac398630c930fce85a4c2f921fc9055a82a4c16ba0d29050c9354cfe4609e5040ea3f4410aa0c5504b38215c3cee0aaf0607836bc2c6e16ad1ebf85b3c1bca0c2f06249bce4604275b50bfd63f4618021fc965e8a9f443c820c6946e869f4618020a3d45e882e64194e1ef7055b8375cb2f608f6e5e8c795dff218bd18fe482a4d5ba2089d064e82f9c15ae0def0b8787cdc2d5a569b2cad82d44109dadd1dae8a57451ba339bf18b78b3b36ba316a73b3982c9b2ba3350f5640797461b3a2a2f0fe1717463fc20e270f938599c16ce09e705539d54c3d4dc9d1840085f24156a941104f2821d418ea1eb505dab1d443fc208110608828441c2216a90f548389c3e4e166705b38279c2e020a290594a6b430da30c930fce8214c5bd60c6acd68c30f5a9a2163d4400b7344504a0c93041e87f75a1a20c22d168c2ad4182a1fe506939fd5c2f4ddcd1864983834504a1fdd375f8208c695e16d310ef7534701a20ae7141282ad4107a1fdd786887a74f57e0da7215f82a9c182a6b3f06937c34618460c936868c286c12660a6b0fce85a4caac180d1855a87d34504a94211e5c87f743d4e081d3d5f8369ccb6e0aa7060a82f94e6de0d26e3a8c20042f920ab57728831c414e21671065482aa4124e0e170bcb8295c11aec551040b830542fca0815058b8265c2d2e8d5152a86b54610c6081d39db63546f7527b57141285d243dc2081d265b69546b17e0b56e2a8c2ad5d2a20be50ff28265cb0ae1696f4a8c2c5c156a41bb070e8dd747c7a178704238796c2eb60a3b0f9d8bc0cffd2169706f28265bdca30c3d4148b0944123a0de7066b85bdc2f5e0b6f1c5094c741ad6176b0fb5828cc166617330619828ac12364a9d041182c3c3dfa5c0b7b3085cdb84a317c90649b8e4560a21e9505ca85e543cce1f970b3b822bc175e172905c9b114510a24a9ce228c2ad4101ee8510bf2820bcb23a5a56f428c28dcf0de5fe94428c30cc87520e32d828f0e444ac228252ff4820f43fbabf9106117fe4765820936dfc8c5f24187a0c1b050d8386c515e0a33049982ccc1b66168b0bc5833acc6fa0b8b0be5828ac157a4a194640829342ffa46af0f7e820141a8a0c193c4d78e479b22bd9161c8ca094107aa0910fee6f6462f920c930b9482e4d8b220c22e6c8c5f2419268e91071485ca413260b9374c8b16461836091b051985ccc2cd61f6b1dec7a646187a082310a0bfa443fba0d6b0bb5828cc16660ceb05158b9bc1579fe919321828cc18560c6b06b5820f49ff21f9cc748c9584504a083d0fee8308c1002)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3a9840089584ac5624593e3b85e056e62092106178312460419da9855a828f413861e8f2a219e56c2cb6095b0f2d8356c1476087b040382d1c71ba1ffb06c382f244f3a370d05fc823d410260a6d379c8593c128616bd069c8340c2eda0c2f0bea8361412ba1711192a63aa6156a0bc50be287f142c9e1e8f060789e7410f61e5b0b2d85e1cf2b59aa9855a836bc3d5ee2a905e285f143f8a164f2b9e87a3bc553b4495e54832c505535d9b339d9bb6b79530d8362388303cbb36673b6d24732a6156a0d49769482de43f8a0c154254832bcb0f61eaec254c5f2544520c6f727899b4cb5a677cb18c285bb413da0b33051982c0c13d61ef30f6585cac1556176b06cd859cc2ee67bbd0459836a43e662ba50658bcca42eeea2490b778339c1aae0cef7594971ec6ac1eb29844a82c541b9e51d304977cca62f920ab5294d859d4d9a617dd06ae82064b0a20b4906aaabcc42fe1ed29d894a94a419ea17670b2b835dc195e0d6f6f148283b4a531eaf048782a542eee0ab506738355c2dde0a6f6494e4924178a17c577146c4a744520bed0657a78a3c2530cf50bb38595c1aee0caf06b7b78a74192fa28cf14f61256891ee298600828f414de962905cc85e643f32ba60cb14c355c19ce16ef054ab5c230c53172765847e8a62ece0c570b2b835bd5511ea29855a8226414ea0d27049b8275c146e173706ebbbd234453b3c953e4b90a5e852f3c905eb8283c196e0b1705538203d3711f429854c87c9c2cee0d7778e4790a6156a1fc5541482a643e4e0e170b3b835ddc9e20dd6d414c2004187a8029067a82bd43dea17670b2b87cbc1ade9088c014c2004187aea890b4c87a6413320d990b938229c142e0917063b825ddcf930af76a6469f26156a0bed06938205c13ae1e3706ebbcf2417ae1fc506c19bdebe7930b7951e46cf2619ee096f2f40b8b242e6da3c9ff64b372414ce1e670fcb822bc175ecb31054a8d9a39b930801055aaa7242d021e810ff08389c16ce09e740d882a54178a17c506d3bb4843d4da9c9e584bc72419eaaac8f8e4c2ad593a281b10f8182a0c10ead8491c5f8205bfd930ab506f682fb41a4e0b27049b8275c3c6e0a37060b87cdc152afc7105e285f143fae17d7192199c755612294d69e06ab262ece0c570b2b835bd4112b0c8e964d61ed4f6192c9ac198b3b3c5930bed64e868b263ddaea88e164c2c5c192a0de37e386f3263f920ab50bfb837943fee0c4932ac825a41812438cea64c34041102173d528469326121e0a9549246132616f2b4f0fc64c2c2482b1b8c9860d8286c14660933042587a6c3c96171b2f306c3274192e0c977a4aaa23c1930cad0637683262ddabf490f1b82fb418ddbf49864a831bce13249baf7a4c2004156a0c3d0b8c87c6411320c990fda831d5c6920af50f7a85d9c18ae16570657835bc16020c811a00828cc18360c6f70448308bc693de497ea4af5242f2edd48fea4c235dba91bd49cea4b752731e22b44cea4c20042f920c710538879c4124e081706f185a5412ae6d01754487bb42dda7f570b4b8d4ac14761e5b04e38cc5c15261e4b0b8d87c94194a0d5906918328c5bda16531c5677927cc920c71049385e5c11ae0b17040b832558f62827104ab79926568a1ef3059985bad3492573b16a27692687661e8ecd24ea925c49216eed524f89241a6e0de30b4a8355c19ce9249fe388243bc4932c0316a268926156a0cf5052b82abdd892089965e8671261b065332f624f31241a92cbd0e624c24dcef964d5305376d127c8920c0f754487abbc8930b7940d887abb88930d570537aea23f0930ab712679a41bb0930c01055a828f4178a17c50fe2abe24173217990fcc8329c1a2e1e774024c7bdc1b6e0ab70f5b9a6bc152a09f8d7c4f2e256f1209374dc4829bb6f13bb8953c4858dd37121eaed3c4fc625d7129b8906abaea2377130b270673a6e269aa6c9d0f5c4c305c3e6eb888e5c4c35251d12c9d10f8182c0c1b86169518bab7a257b120aaf65e86f62618021fc90549a26243f2a0a55042b87ea4181e1e8f0b278ef341b5e322d18a6890fc7fea0a31043d8b2b43cb616d91b2e62627a312f1898b8b85c3d8511d189860087f25d942097106b8831a4143a6099056477a26180216410b5382e9c525a09a6c744c339d8d12e6895d4485dbdb511e6898fe4831a5b511c689842b82abc3d5eba898b77aaa23b513cbd106abaaa23d5130d8364e86aa2610020ab5061eae22585120af50f7a8283c3f8ad088e144fb22593a20b0326a98360cf4320bd6f644c2ad519121fc5048763226121ee4f1069b85a5589120b0319af8d72b89137f451f328cd7d1e61b88985bca82241bc60a950400830f5f8e20af50f7ab422618de908990f3b8226160653bad044c2ad4178a17c5043a82a553612d7094a0887c0c16060dc326a98c5d5ce11d70985c7bb4841a9de709f65085f5c3fae0b37338e8c5355612294ccd84c263dda421e4ed584e66843f91cb09840082ad4187a0b81054c85a643d32099906cc8229c142e0917053b825dc15ee0d01044085cf54a121fc5065baf8242dda9108d284e04242dda9109065bba42413ae0bed05bb7a4262d2a0b77055a8360cfeae0bb70ff2a53c322130a9505bb82fb4913209d6c084e7bc4196ebe09854ab38252c1209d75704c287578e1ce09855a82f142f8a09b7769085adb2c130ab55d04820542fca0bb756a887edb7413bdf1040e8f8f50812f20920aeb7024176df20985819d14d4ae20c930fee820f42da63e974368b59c56ce1dc09855a9554ca3623d3d1fbe85adc3f6e34fd4ab8826dc146617d505659ca6b081317c9055a8324c10520d694ff882edc19e209550f928592c3c960a33049985b2c16d616750fee820f413a62d64cff8c7f2482ba08631bae9cedc2f0e0847062389d743cb6175b0fad820cc2daa0ddb05ed827ec100e1f3b0f7d823d412d20925068c85e9492021fb106d885c242d5a0cd0def8ca2bc4cdebb31061182c0d33e20d6b05b5828cc12660db30bc58352c1a561e9b04d982e2c1956) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99506ca82e542f2a0b970f9785ca41726786f0407668e757d2ea3984878283c162ee658c51cc5f2419260d1d058e833dc12de0aef065685f74bd02312564e882c3dd87316ed55f46b0e6156a17190f8c822643f6ae438ea1ceb824161d94398b7695d6bc8730c3d0649b1f642dda97d90f9e822f4144609230bf385b5c74420af30f79828cc1666164b06998ae743dde0cad384e87c3ccf92375d3f8eaa2c42ff2609d062c822943f9d97d9850eba8a4195a38dee3ecf2f65b7b2ea290656834dbb7b31695359f66f66154e67c91baeac76397b30c3d064987cf4117a0a23049185f9c2dae0b3d06c9822dc74420af30b7987bcc1466093305998592c3fd60d330b4a87bbc195a99d936808ac5c46d67f570fe7667663e1e67c92c198dd7417925c0110a56c7666a1e0d26e8ecf8325de9191d9855a82d9c12ee08af05b7823bd3db2089927d767b67e5b2fc98f76cc3004147a0a9905cc85e643e4e0ca7068b859dc1aee1ef77c2482de42eee0cad40d8a88a42dda0a9542e0827e3e5b30c01055a828f4178a17c50fe282094136a17b5466c82e642f321f9906538345d00918cd98600a236412820c7107138245c3f2e16570b8b8355c195aa2296c2483524192a16ed41b4623662f920c935bac82e542f2a0a670f3382e5c18ee1f2f045782ebc2e520b93040785abc195a786f51146dd672eb2cef1431465d670eb20d670507b8325c2518759860087f25c6b216410ff0859a4124e0ce70656a88a5b0920d490b76ad743c6b3dd5905b38279c154e0da747f087a9bbab30de36aac82a542d2ab369058bbb4a4195a090eeaace15641c1e0a6f0656acb05e7918559e4ac8235c2e1edde95bb485bb4195ad848e4ace4564162e095754e0832b5e7919159ef2c8243c195af769665485bb526d2cb68ef2cf77a5ae1216ed0656bdda39cb3fc9943ccb996419ce16ef06f1a4923ccb31fc90656b4b25eed2a7c90b76b0da554b2a5e90b876a9662f920ab50658a2165a0b2a5e91a878d4acfeae5d9b0581828ec2fee256116a28a09448b21e5b0f2a82cec13760afb0bfd859d41c4a0bd5379c87fdd6e6217d506d482fdcf532643b068762166156a1eb57fccb41674bd2350f3a9982c0c504a25613e077fe663f92a5e91a879fd5c6a56bcc90bc482c0c2fee0a3b05d489164e5361e5b5eb887fdb0f331eaf5a0c832b5a591db99855a82de43f8a081d69cc72e6750520ce704738255d8891d399840085f255d321fe10408828442cce0b6704f38239c195aa22966cccd72d84e21fc93fab8d4acbb3617a7051d858ec3c769af10f2d8356c2eb61ea7059d8261c138e0c270b6d85aec3fb66d4b3d03b06668c1e16510704836c4185a0d312eb5825a35d3308010be4bf265b9320a710b38879c4124e1797046b824043e020c2906948255cda020cad5164a88a41962352b0f1d85d6c3fb6356105ab8c494ea6dfc998537832b54491dc99855aa7064b0f60c15067385bbc3d5e0de36654832c43e5a08ad0677a9c64171e67c9438c9feedbe320dcf051e8d584f92e0bdb2937824bc3cb68b19067185cd42f463e6b12be77c6615260863066a8d5841076400d293787d6c18260bd30703823d34e330e057d8ca1c6616067fbafd8cff8641b9e08633fddbcc64125e3561458cc7b8c8019f319860087f24147a09c30632ac3c4736a0d4f3f8e9b16c17b617db0fed900343cb60d5b0bad8200c167609bb0f3d82bec138e16db06fd82a1c128e084306028249412fa1e7d2038952c5f19216d505a08a44412d21fa155387f8661a4aa8193e7d8e6d41a9e0bd53fdd828f4152609c3362d9f25c17b617db0fed824bc3cb60d5b0bad8c2043cf608fb04e385c1c128e170d0f2883015aae209c5042185b0c14fa0a53042e8fd9b3833b4194a0c82f9c2dde0cad06c191d6b68331eaf0656b79a328330cb143f48339c1a6ed819354b82c0c6a1dd81986778d72c16065d96d40cc2ad43caa7cfb47b8bc3c418360a1b070d828cc12660b33061985a2c10960b8b0f258222d5ee1cfe98656a8b231fd30ab506388389c122e16570b8b8355c3f8a87e9865690a7550520c4d37bd66fa62e4e0c7765846afa63f920b796ef4831c410d20e27048b87e5c19ae0de35ef4b32a506d1bde986568355bbbd3a5e90f4a8599c2f2e0a77065785ebc1bc6e5e96654b79a3cbd30cad0f57697a61bc699e91baeb67a4195ab768ecf4ef9a56ed199e98658adda4195aa22906a4b47a4123a35cae8f4c5f241926cee904ca83654172a1795053382e5c18ee1f2f05d7b39c39dd386294b748359c1adebf497d1465ba63f920ab50549ab8243e3a089d04f38235c76fe5d9b32c282cbc1bca92e905e285f15f6d192e9860082ad48eb62c030541833ac15d616eb0519824cc16660d8b056587e2c3d160d9b587495a6c3caa17d50fa782015ae620b0505e48372418b20e0904248b1947301b0e9855a8324df6d2084f0ffc85f54f2b616750b2d835543cb608531462821eca53a54c2fbb4f61250361b769855a85bbc16ee08e7057785abc18dec928fdb4ff9a54452be69244c8213d55821f4ee5b4c5a9c2e1e350f05eb6cda6152a169505eb64da63f9283696eb4b0da62cd2b5d0c1b4c7f2418d292c90b8b775a61802c1693a2b82fdc2e1e0bd71a95b09c41476163b0f1d8796c1ab6175b04ed82cec138e16bb0fed8281c6dd282f105a0821241462f2711b168a534d8d5c1699baeaf9a5fcd316ef6b846f9a6bb36a228ef34c7f24156a0a930f3487e5410aa0c55052a8259c10ae0aaf0629858dc2d2a9e290b76a21a416068a690fe2b21a4181d8a698600b61a41b5ec4691bae87abc2f0e1f8705238796c1ab60cdb056d833ec11b682a93f2787a3d24e2ec7105a08593c3e625f28e234c303c8b5a1eaf04f0a0aa3b0d3c8690607a13253892549ae434d766c6eb98869cd5487d351d52b4490f5782ad538920c0f2ecd8f5fc2d9e9da90f2aacea458060a830bc6833ac2dd60a3305998362c159608ab060d87a2c2e561fc305a6938ec199ad73106ce8a3142c9d) (ReplayFast.packedGroup 5 0x16eee8fcfbd25b73191f98b77832b5de92ce58e0fcc2ad414eaf2d8ff7cc2ad58df2dc790656a3be414ead439796c63be76df2ae09065b6dbe75c120aa7040782c3dde92bc78e37cc2ad4187a0b790fe2b9de42e321f190fda831d4da02a2f9065e8359c3e5e096f68ec68be610020c3d57bcbd3e42d321e990b938285c18ee08f9159b8ad13e9f308010be4ae3e410220a110473832b5282216ed66cc6e3e791f208ad0656833bd2fb2c7d8e47cc5f241926e3490bca82e5c2d5e941167f485bb4feae0acf77bcaadc414b221d0f7bcecb84135daf798f7387d5c19ee0aef4bbcacb8413dd97798b56ba1e3cef38a39055abf8e506f20be50ff2bcde418de1ecf0517832b4fb2ea828f9bcf4de53772db98e9bcc239c10ce17a706569f65dd5118379840085f25daf21e810b54b6e63daf38d790b57831bdb7318d79840082ad4187a0cad06c1aa0a42dda1eed413c82bd43dea0c570f9782c04127a350f3fab87b3d84e25d9b1a95828ec2c761e3b0f2d8356c2eb60b3b04c38271c184e16db0b5d87f6d44f2166f1af5b49e5e4f2098f10a087954799e0a1b0b3a836441266b8c90f3982fc3e4f31fc960cc9b52ba4f309cb0b998246c4281a2798fa699cedfae18279edcc82e5cea39bc79ce3cb71e76ed2090ece3cc20042f920cad523c85a043d0216a90f5482a9dc8f3ec3940d8691e7a872fe397b1ca61e418aeb0c90507661e78592e658f43cc2ad43e9ab6b904f2831d43d6a0bb573dc87b9c3eae0cf704b785fbc15de0cad1c50902841ad6c751051985bb418664a9d25dd82c3bcf73d3b90533831dc3e5e1faf4ddcb4ae42d5d9bb9855abd8e42d5e1fe50656a00a54b720acee9dcc2004156a0c3d62dc82bd43dea0cbd06b38315c3edeb0c90507830543fca1e370f67831bc195a908952dcc5bb4feadc5b98400b46e42d0217e774dcb4ae411cde9b986a48239c195aa53965cc85bb545a1d1b9f0dcbf8e5fd71e1b9861e8324c1c460923619c7fae6156a0de3675c83524182ad2b9492473ae7b732ce394d1c7dae7a5720d36db5ceb0e41bc6cb396d5c79ae63f9e08cf069c85f541aca34b9394d76ae76e72d2b90577834dc11ce16af05bb8255d2571d2b98656a88a3257317c9055ab32a4195a0c6f526482de5b7320895058a9759c1b9e092f0b418c61419d60aeb0b7587bac13d6a8f14578828cc12660b330b99822cc3d66177305f985c2c2c960acb058d82d2c3de60a4b0f998ae94c7420da906789a78412aa4ea120b89c8936e730c3d064987cf41c4609230bf385b5c116e1eef243d931ec16060a95218c72ce6187a0c9306a485a553a720e23049185f9d8673487b0f7782c0c1b0643190f87674e6100217c9629c85a043d0216a90f548239c195adb99529ce86c537b1c539c51c85f2502720b797f1ca44e4172e1f2f071485ca42d5e6d0106569d4732273db990637832b52872a828c09cef8e5fc73cef14df46f8e7ec729a39751cb38e418aeb0c8e71ce4924195aa1b0fb1cc5f241926))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x17af0437a1e65a90a1e950b33829dc3cee0aaf0bd7821bdcbd2ef48ea42f021415321f27070b859dc1aee16f704fbb07e5ddb22b45057987bcc14660b33060d85baccef60c23160185ddb810b0c016d82831042c821fe104938229c3cce176706f387f9d83f20de35d82bbd2599520b270b4ab6e659cb1bb0586568339bb60bab050f2b85dbd23b1ab05861e8324da00a1f3d045e8288c1c4609230bc987e4c2fce16d70f6b87fbd300a0cb1055aa38143e3208990fda831d4568a08b7057987bcc14660b330b3985c2c2c960d33040085a543dde0cad770285bb43ddace0505819c264feae1f0f0fe78ac5c75a616f8f702dc2755c121f0ee702c5bb46b958e05cbbc82fbc115a6ed905819f1650c0a4c7b0f7761816152aa205055a9554c103a3f7d34dd8313cf88251b1370082fe469fae6b90b9768816156a0a3d0bf282054ff7a172f0fe787b8cb75a087b053d9ad843cb6175b070987e8c2ff6178704e38281c2d7a0c792f3666016156a0bc50be287f14119e0c4f47f087c3ba00b0ab551fcbffe414eac1f9695c82bbbfff3f7f90f96822b4195a0aad06ab85bbdd0f20ceefbfcfa8a5a572bbf905778239c1bc616af04abb32a5ed71bbf98400830f4170216990f4c826641b321727050b8245c18ee0cf773e468fe61a92e5f907138245c3f2e1657066bb07e57bd2ef490b4a8355d2bf20b7947f4657e7c8f21716f2fcc378c2d2a0cb17f7c8247413ce08d7057b82ebc1adec1f948fcb47e4195a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa754b42b5a155f120bed0bf6a94a3ad0be5e96a4265a16156ad4850f4a8599c2f2e0a770f3b832bc2f5e086f4542829d568318a85ea4287a542cce1797053b879dc195e) (ReplayFast.packedGroup 0 0x2ad5a90a1e950b3385e5c14ee1e77065785ebc10de8a8505e285f143f8a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 36, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩, ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 3 (by decide))⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 16 (by decide)), (sz.holeEC 18 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 1 0 (by decide))⟩, ⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scIncC 3 2 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 0 (by decide))⟩, ⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scIncC 9 1 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scPropC 10 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩, ⟨(sz.scPropC 11 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scPropC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 11 2 (by decide)), (sz.scPropC 11 3 (by decide))⟩, ⟨(sz.scIncC 12 1 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 4 (by decide)), (sz.scPropC 13 1 (by decide))⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scIncC 13 4 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 14 1 (by decide)), (sz.scPropC 14 2 (by decide))⟩, ⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scPropC 15 1 (by decide)), (sz.scPropC 15 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), (sz.scIncC 16 2 (by decide))⟩, ⟨(sz.scIncC 16 3 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 17 4 (by decide))⟩, ⟨(sz.scIncC 18 3 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 3 (by decide)), (sz.scPropC 19 4 (by decide))⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b80 : f 80 = false) (b88 : f 88 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b121 : f 121 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 108, 113, 128, 136, 145, 160, 176, 193, 200, 207, 213, 215, 234, 242, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 160 ||| 2 ^ 176 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 242 ||| 2 ^ 249).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h160 : (2 ^ 160 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h108, h113, h128, h136, h145, h160, h176, h193, h200, h207, h213, h215, h234, h242, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b54 b56 b64 b68 b72 b80 b88 b96 b100 b103 b106 b107 b117 b121 b124
