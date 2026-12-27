import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))))) (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 1105927) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 110510650499207) (leaf 110510650499205)))) (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316511015053) (leaf 97316511015049))))) (.fork (.fork (.fork (leaf 88520417976457) (leaf 97316510998665)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 83418980840616371454885892)) (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942)))))) (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 48929945346069)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005875364007)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127550160291364786691915910)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 29140480991253) (leaf 64325524299813)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415)))) (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730988573316399126) (leaf 135801968418967)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))))) (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 1646665)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 110514274869385) (.fork (leaf 128106595147913) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 128107668906121) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 130306960629957)) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 122609439695047) (leaf 131406606491851)))) (.fork (.fork (leaf 122609439694991) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 64327403610133) (leaf 64327135043605))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 135804250415303)) (.fork (leaf 135804653068487) (.fork (leaf 135804653068439) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584173128) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930377)))) (.fork (.fork (leaf 1794139) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726917660) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 105784551419033653416149022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345474265) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 16309313731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338361987240)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 62129722695761) (leaf 70926084186193))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 139104664461493)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988790) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956300021) (leaf 136905775554793)) (.fork (leaf 136905775456441) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833451) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 16980599019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816731) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)) (.fork (leaf 141304224768237) (.fork (leaf 139105067245805) (leaf 139105067245789)))))) (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 141304358985967) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292945) (leaf 4342097)))) (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4325721)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4571529) (.fork (leaf 4489613) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (leaf 4555191)) (.fork (leaf 4489661) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4587977) (.fork (leaf 4424141) (leaf 4440525)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4506063) (leaf 4538831)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4489693)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4473333)))) (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))))) (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (leaf 116557896908816)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 116559775957036) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 12080341044)) (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 116560447045686)) (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff2d62a12a00e5c075e03c081e311e3c0792b3e3047947ff96aed08bc0481072b81d740ee487740777d9f1823ca31991ffe5a5a428481428142c0a17039a839b81d9c0f0607bf03dfc0f8a0f8e43e401f241f2e07cc023e023f80c745a9a03e1226dc7fa805042d4d81d450ae8218871b921888bb7055104db96a09189e0cbe02f201414b52007516882d43aad2da1a510d2c8d2e548aa1990199e066902c60331c0d0806721d42a15ca16ec3e79164e0cc60282169f10a655fe2b4c83a786d3c015e25114283c0a1007b643d72ccfd52820d074342a19980cd20d1e033c9699d11bc08e70206a25984e7c11d132d088ce3e6505de0a542355d0cc806940294a18008fd285789c1d04dc32cf5a0b42c6169590e5b681a08008fff2d23a1054122c073a03a121d100e8a0e8f294db6924b2981cf2164e05e40e950fff2d19a39580ed40ee643ba81de0b4708551059383bd9197c050604db81792a3f41db10bca574662ed8137074bd65281ffe5a152d16a1818b3e21fe61ffe5a2307f783eb8136e594c2ba323f190bc80b261fed59fb2cf916584b434d94c47fb816c016ce09b7affb09b72c31a1f99164e56731ffd0fff02f501f640ff807f844db95d19b29807e44593c2fdacfc1681d0fb207fcb3cf5a0443c283c9aca4568050ed40778b3cf0fff2cfe81fe41f5d679eb3f48e8fb3e107dcb3e359f1430359f087ff821bc1cac072d03a0a3a1c1d1c09b7b0c70fff2cf3a1ce80ed4078503ea03eb90fb207dcb2fd594744ff014c40a640a662ca4167090eea04796355026dcae8c85e402f0052a11dec8d57435621ab51abc8a0f0284019900ccc0ccf066b01d911d8c8cee068301a500d20067c06bf819a88a6813a3a057040047ff96685105c0876043b81228122c074243a201d140e90529b6cd3a114818ce85e5277b822dd1b3e86d2436281b240e400e1e02d6a76f42d741ca909b8592e462781794a8581cf216bc8c6747ff965e0b31e85ea02f702f780c88064503fc21d6509b85746643033e6d0bca05729e81597d6cc5b61f909b83aba16bc8c676cbf23058182e0c8707fb83ad909b857466430217940ae563d2136f600e1ffe0fef07ef03abd09b965ca1ffe594a2cb803fbc0ff009b72ba3350e2c9742d7918ced96545c3017a80c8a09b72ba3217940fc88afab19959612cb121f7aca5d6582ca941f3aca5c2d7918ce85512916296210d8886c5038f1652d0c140c1607fb8f490136f5d1ab29c0fc703f3026debe8d6531136f61be136f5f6a136f61620fe409b7b0fd09b7b24909b707ff96490b27c593f42f501d100eeb6422b27b5d1a0fe561fa1ffe59384773364d00bc83bda1ffe593343fc30bf5198d64961ffe592e462796495198d63f21ffe592703a103fd9197c46a40283545e82f201d2ab4ec313ec91c3c7e777410011ffe58bd42b916435105e046204630122009120ee643ba81dd80ef2081f041315d190bbc05e503b6348b1b12150ca1ffe58f32c3f1640d0e8807ca07fb816c016ce57fd1fdf04006ba3363f9105c0748b1010fff2c7d01fe81f5f622216bc8c676c31a1828182c0c877b5f52130fcd0b5e4633a3ffc0b840b8602f5017b817bc0644032281d1416f40c7f03fc35d190bbc05e503f22141029508d57435621ab50d5c8d5e433201998199e0669066b0337c19bc0690033e01a340cd458cb03aca253d5eacaeba19acf6f10d900e0e0385038dc1c7c06324318a30d80c3489c62a0b826fc98f01ef216bc8c6747ff962c10bd405ee05ef01fe1ae8cd8b202f287e48282121829ddc2d79b0fc589e45c381d200ef20ff71723b5d190e3c86c50362161e41d6cd89f42a889622916417943f3410011ffe588d4417812201dcc87752ba3217780bca076c6c3c83a5d15f4094f0c4b921ad80e43ffcb1080fef07d795d190bca0fff07e32141291c41001b0c6882e294da17940a09619a1ffe074003b883f790feb618e1ffe5873473b03b581f5e87deb049587147fbce11ac36b5f690b600b67afeb0fff2c3201410b0cc580307f7948e07e341d10a4701cf20eeb3846b0b08e7e076f81e280fa807d603f881fd0ae8c85e52b6987e2ac20a1030095204aa04ab81cb00eb8078403c701e44a80807866ba331aa80bc8050403ca35081a8440508077fa1df94a6a130a18ccd82442dc831d80e8c0eee03e681f74b05207e5635201ff97f8a05042c17a15d00eb4a0ca64cd20ca23550164874f0894f1f36075a82a8816449bba51022a1d5100823cb600d08140438021c81cd80e720e862ba3217941ceed8102c06a2c9c29508d5743320337c114e545f0e5305720300160300bc81d26198c0b2728c5a52a11aae8664066f95ea0114d4402afdc8b6f077381f280b600b672bfa83f1dafec8cc60593d7f793f1103982bc49b1ab398ffaabf8a11480bca3fb664cd46aa03ac215d1f3fd5f990ecc07c003e095d190bca0f8642f25424abeca1544afb657da4537814e00808080f02d9016d40bcb5dd6102e05e5ae8d57d1440b95d190a0814a846aba199019dd21faaf968a6e03e8b50081f7e8cbea90157b842ef15f140fa050b842c9113daa0cb5f09198c7bcaaf808b273de51ef2462795eed0a640504a8410af61edd27d213e955d1914de0538029c81010101e05b202da81f41adbc0fbe466302c9ca458d7a707532253d95551aa8af10577e432f01494149c0a4f09d1a5d00a84086be47a3a11550a620532052b014200cc8088f07afa34181abe0d6702622131512ee04b0057b09ec817ce45ce09b105720282150817b788532036407d201bf40e0e038538108282150810a6446aa057b0f6e93e90272b036441b383e835dc8adbc3efa189e46aa2bb383a990a08556649d1a1af90cc80d370bc00aa782ba11aa8154c8d37434e21a751a7c866403330333c19ac066e067b01a040d7c066d067f834780ce20696035a81a1827460455422b2181508f2c6aa028209ea00880847a12db0896820023ffc8d5456692b3515c99105e045e0463012241cac075e077321dd80ef2081f041303a5dae5c076c42ba11a80a1f23dbb0edd0551057b15ca0a458d41121a58ef6859395b7877b43ffcae2484a902550255c0e58075c03c101e100f14078c478f01e48a80807866b8aa2c9eb8a55c4cace61e52198d501e16bc8c6747ff95bbd0b840b8602f702f780c880645074381dd00ff087596b8115a783f2415447b7056fd459395b787fdd0cd59f4856f92b488ffb86630f6f10d900dae070701c2857aa857e2a0b928c55dfc3ffcadba07fa03a081dc81f5e0fde0757b502494ac85512b702313ca8288a4f9e1f0fff07fb21416b35d5b411cfc0edf03eb01fd41d5cd6d142c614bad0aa253b0465f55aaab4f50d0823cb1aa8ad6488be045f812000ecc076907778101811f60e966b5d81de9197c46a4238c35af415ed0aa28d54058c6d670cc62b5b21630164e52a01daf56b3076ba2bd9f6dc15d243cc2d7918ced67c2b4815a710aa246a42b4eb5a850c140c16064383ad90ae80aee1ed7a27fa43054bad7f8c85749c230aee9c270f9f9f3d0b5e4633b57d4a75ad3ac460b0305c190e0af62a0c03ff90a0b527208f2c6aa021c010e40e6c073907470f5fd0e52857202ba039dd114c8cdf433201af82746567d46633edba19b074982c6159c91d1c3d7f4394b4bad0ae80b2703a4a32faa36559c10aa34fc2a75885042b358764190435006197d559e08a5599608008415048b01cba9b8c10011ffe46aa2af721970197c0a4f09d1a1af91afe86640667833b81a0c0d37066701ab4ac62882f022f0122009120e5603af03b990eec0779077b2253cac88858c05938c99a9d6558e00ed89ed31c4381311098a8ec650bc01d910ec2bf8d026f5243a75321311098a876142b90fe3409bcbeda8d54561a42a891a7064cc858c22e0a253cac48077a03a483e7c1fdd3e7aaa4e0479643e9587cab573d1e4ac204c44262afe342a62943a1ffe560c03fc01fe80e82077203c603ebc1fbc0fc647fb358350b194ed694b548e23f5a5600439b01ce41cfc0e87074701d2525c00e77459394f6291642d79abf48b8603ba01f91a4823feeabe655f542c614eb190427642a47487dea75b076603b483b7c1dde54531daf0fff2af1a11781dbe077243ba157941dae8afaab4d46a402825566820023ffcab78882f0244012241cac075e077321dd80ef2094f2ae9a15448bb6858e0edd0479635501db115f455c3077b22c9cab8489fe0507814200ec88ec654a08d7c08fab49aa0a0d559e0a085567077b233184ae8a9950e210c6747ff956d50c8807f84282015eaace43ffcab4e8e7e03c501f581fbc87f52ad5215448bb6858e0fd107e26923951b29d8556940a0956720ae43d7f2ad002bb815ef295a1ffe078c6a0202be83c355650ab1c875c03c103c78a80855584627d46c820401cd81d0e5558462791a92a36556250ed207c107db1559eaac43ffcaafc858c2a00ac998a93cd56743b301dc90ee80eefa8750fff2aba21d980ee4877407779530d8d48549e6925522c85af2319d1ffe55672ab3350050bdc0bde03fc23fed129e0cc61edecf408627d49caa581530caac284a80396d41a87ff955610e6c078203e003e3d0f9c54015f1754c587ff955300ff4074103c603eb81f5e4a5647fb350050aa2058ca827094f2aa1a29b80f0807de07dfb5005198c058c6009552c474701e480fb80ffe6a00a33180b1845dc6a9b81f990b1c1fb24b1086c4436281c783b788a0f028403ded0f68a9411af85246aa9321024081454016a5b08c7073bd53d514de053805bb01010101e05b202da83ef9198c551942c602c9d6ab5545ca8741f420aa23256539588cf855649a1b036401c310e1a8e3e0362836380db807180bc011aa8154e8d37434f219900cd20cf6033c823bd4ae4046c24afa295c14bc09be180a048ed5bf204445c0546aa2a6691aa0a5884f9e466311ad164aca33e13d901b200da8070a02002aac9343627fb038621c350d8a0d8e037281c680db854cf4298829580a5c050816c8126b8099005a021498af75084008b7444f1251a49d2295e525d1aa80aa254c54254812a812ae0794529dd420a9d6a1632a00c3ffc102c081703ae81d980ed20772477781de9a802894f066301632a5ac1546a1d49cac3e902bac076ba16383b6c3ffc0ae43d7f2a55a15e83b9552a50951506a0af40fff03fd01e301f5c0faf252b23fd9a802855128735412862791c601ffe5481453701da80f8007d407d721f640fb8548242290253ca906855102bd02c7c8d54150022ea30055088a548549b32bd887a3a54019665514c3e85507875351a92a3f43b581f6d51b2a4900c666355151cc5afa356b12b22cb4064062bb81924b1e987ff81630a8de07f8a8d9508f03f603f5a9d6c1418a8cc8e7e03c501fc4a11e1fa21ffe545e42dc03a180f940ff724d60fefa881543a87ff91aa8a8a4878203c201e310f24078642f2015e00b23502215f550ea1ffe544f03a0ca4985af2319d0bc8544229d2a1630a75a8b87060b0305c0fccd22c6a0e5244a35501cd80e720e8e073baf5fd0ae40591851d05911facd22c87ff91aa80a100a0f03d93153c7bb410d10d9885a002a481b140e10162608008877043d01d29198c54204299015e15ecc1f00a48e3e7e0f288a0f02a882c9e91c51aa8189f07ba8d54421f0fd907859ddd0591a1710cc6a82b057e0312284c8593d21382821297a91c4163291c410d10d9886ce43628365c0e100710037f3eb982c652b0a169522ca355014104a77350a8d5405518d4d53b1a48f0fff29f3a1544a7d853f8422f03b998bb653ed1d2f047947ff91aa8a7e088be045f81dc98bb71a7a94acd2eb5ec0215d296343ffc08100e5603a0a3a3a96f43ffca7ae8e56039681cd80e720e7e03a0a3a1c1d1c0e7743a4af5fd198c0b279a613f590e530fff29da13bb8a758d3ca4244012241dcc8776295814bbca6e453510edd0fff29e2a3ebd1f6c07dea7650b5e4633a3ffca77085ee05ef01fe11ff68cc6295801d65129e0afa57ab0c6769daa321a9d2d4ec29d2c11e58d54b6521f7e8b279fad0fff07ef3491c7f753f5a86843ffc1f8c87d103f201f880ed807e6a5bf0fff235514ac0577252ef29c414e748b223fda16bc8c67635514e41170e0c16060b83ff91d6cc6a4213e81f99377f4be2a5d6855129c5b4bb09fad42e21f3e0eb769b9530187ff8313ca6fc87c107c7a1f380ea4d2eb593302c9e91843ffca6f087fa475b34dc864cd4c061ffe53752978d37387ff94dc8a6e01fa6129f4d5e0e8b4a6e1ffe5360077303e3c1f5e0ff64757b2959a6a2b2661814a1b650d900d8f12c402c9a91bd4d5d64cc094f29a8a3b3c0f820f9f691822c9c7c343a5c1d6c0eb7475394bad0aa3491e16bc8c6747ff94bdd64cc534442f702f780ff087e447fda2be8198caf561ffe46aa299c81fe81dcc0faf07e323fd9164c522c581d4ddb820034c05105e077903b623bd915f40cc6235501d8509bc531d4663a19952a3c86640333033f81a0c06820262a1311085452ed151487c44096c952459bb530f467b27f8c2fac866403b223418141e0a3f0f69813112c540ec65fc6d1a2a35514bb41d7ed3030763214580a10162a029b228fc0ec8c8e38bc146aa18189ed385af2319d9f2ad2f145c383058182e07e645938aef691643ffc1d5e8e97075b03add0eb23a784593d2eb86af2409196851aa9968d423cddfd4b780fa207e407c301f881e1c0e77296fa13700ea8894f29623a78a96250b8a3521176ca59252be1ec281d340e523d87075702bb8a5883a7867d021b200d9a09b7235513dc00a08265917cf45c0826e015d07afe46aa1c84bd9b82c614afd0f84c6a402c90f9e84dbd2bda01907d1a35514ab41dae0fc7073b86efd0b244f90465f014186ad6427616bec27aa35501410703d21828d4852a6474314a9d08a40574716732660eb1047962ed94a80a5388439270b0729823cb1aa8117c08bf8d3d05929f21040047ff81058105c086f043b021dc10f4048a072b839b80e848744074781d20103c04122942b4a198d4805920e9505910e7909b72933215c8a4fa857403952c9990b1c39ee08f2c6aa039e347e1a4b48c4f06631499ca4d04ddb4507814200e688e6663ea8e21c9c20294109d193f8d4a2d15b213fc9fce0a65373ea49a073c691622bd88d54524f292da331857b0074a5424072aa92b01d29197c050528478e7b8627938440e54850426eda14c45f3a1cc6129e4e110e5546aa02820fef073dc3a59a204fd66a11e1dba164f43429fc684680fd92bbd1d6d0a3f1d500ebf8593948e9122c074503a4148b14ac7376ea46052329f494ddba4590fff03fc01fe81fbc520d1f8d07f203fad0d087ff83e3d1f2c07cea2870b5e4633a3ffca41a8606060b0305c190e0e8e03a403bbc0ef2079203e601f701fee07fa6908213700af0521407ff214140bc9484a198c3d267b7946aa217f07ec875b22be8129ef5d21ffe05762903a39b81d9c440f1f1d0c6647ff947e10b7205ba063b01d181d1e0eee03bc01f340ff289b71d49a253e87d43ffca3e6874403ba9103c7f7c3ffc8d54518b432e032f80a4a0a4e0527814a027469740035f235fd0cc80ccf0677034181a6e0cce0356947690e6c0e6f07679450c7c7d4645a34251b628ea212a40954130aa38c51c80a541472ca39a074a03bd4f9e823cb21f68e5421be207d3cc14ac69f5e0e743aa11f7d053204a7947050e743ed91f7d51ba53a921b209f40886f072b93c8439541d280e92077a27a9cf56822f039580ebc076a077b346b9129e4f211d2f14a8252d058a83faa07614262a13113da607645fc683b19147e19e81d7f0a67029894650a32c845e072b01da82950076167878137874bd103d4fae1d2a0e5c075e1d4d879487ff81d040e840772077301e3288c544f4136e040047ff945a1082a086f043b021dc10f4048a072b81cb80e74074268bca14c814cd08760a085170045b01ca9a2d6d10e029a81d299b5c9d4a8d5450d503a52179084fa39eea21c074a466327d787ff94500a2c40772077301e3288cc1001881e8462046301220a2a485320533145418436c59205af3086d0d900dfa038943b9a8a7a3318866c3bdaa29a8c4f86910ef653a921b200e4450d742a487c014a32871146c7070983b301e080f8143421ffe0e562207874187ff8136814ce05340298944bd0812040a0437839580e6c074168938ea843a4c3ffca244890f024401d780ed40ee66891a313c0a0a05e4235542a793eb8ef687ff94448a238872e03c10ea0c3c643ffca22e074207c783eba87141001881e8877043d0122a10ec3ffc1cae07661d498772a35501418a2128e7b6182c21f87ff91aa8a1a00f8f8b2b0fff07c722be83a8c2be80e54074c075301ca41d2c075a03ac50d0a6ee875aa35501494149c0a4f09d1a5d000d7c8d7e46bfa1b050cc806660667833580cd80cee066f0333819f53d521ffe09fe04db92180f65c3ffca1b850d8465f03fd98d55161e1ffe46aa02829161c7fb51aaa2cac1524882a2ada1b3e86d1436281b200e41296218ced0b842cc01f89a194057887f10af627d1a1c310e1c86c5036401b100e10071006fd096201d5c8504243022b9c913c3eb9219b0feea84123e19a11a857221fc30d79189e0504023cb1aa8a12e4ddb4507814201edc8f5e670814265295085e006aba1ab11abc866403330335819dc0d06034a01a400cd540b28d5443dd0f8946aa065f04e8d0c000f9f67cfae21c141e3dba8d5405e484fb508b4627c71587cfa33180a08486003a92253c15f443f8580f2588a7d202bb88d54500602821412908a44cb42835a14d40a64103967d0236d90d900d96036681c481c7c0e47132c91701904444f68d542817436401b340e240e3e132c91ad1227a94a846630355d0d5886ad46af2aac90cc806660667833580e188d060348019f00cd406c5039012089141e050803dc21ec18a69271208f2c6aa03aa2253ca04c85e4089ea52a10bc00cc606aba1ab10d5a8d5e433201998199e0cd60677034180d280690033e019a85970494d4507814200f7087b0629a011d108dc08de024227aa229bd1aa874f0acb8281013e7984fa1f8208f2c6aa062783318929a8a0f028401ee10f60ce1023ea8ccfd52820d0667f1a199008ca08e704670347c0908840d428e012f00a5289c713df050426ee9295d9fb28c4f26eda283c0a100479463331aa884860750474fb38400eaa846827f1a52a10bc00d574356a1990199e0cee034701a501afe04745fe2211b8184e0484463f214451ed411e58d5447d5199faa5041a0e86854333019a41a3d0f328d544f9e42f242a7820022d791ffe053a053b029dc0a7807c103eb03ebd0822041403e8b3ea01d4ea01a04a78319d7b48b2564364037e80e140e2e02acae285189e0cc615d50966c4a260646459b816b90e18870d4362836381b5e0dff024622b1d0b44045902c4218ba6ee4114815dc345d5a2ccfa0865f4f708633a2cb8165f0bce0a6aa4c69b583e7e1ffc0fbf07fdcf7f82f2044f51ffc0fbf07fd816467bfc3ff81f7e0ffb07e7216467bb51aa81f9ccf8549d1a35fd199e06ad0a2f9176c1d6e8574720f4f82075ba179591651aa80ae8113d7b3746aa27bb2253c1d6e84dc27bb83f390ae917460aa337768f78855104db8fb1c0a084a1f1d6f46aa032e01494149c0a4f09d1a5d000d7c8d7f43320333c1a0c0d37066701ab49e8e0ffb07ff03efc9ea64f5644a7852a0752c47d04feaba9e875ba9d65d42d3bda785c15c89e9e894f27908eb7a7a583add0ae84ddd1f9d3a9623632caa865981eb216bc8c676798217b40bdc0bdf0a544f3f95ea87e48fea87b4c098a84c443d521ef11ecc895f04bb8fe34147e0f3e426e8145820e4134a16bc8c676790230580c1814a80fea87b4c09888f5747bda85d412ee2bef527eae478a544f0f8a5413c143faa1ed30262a131142ea3f8d278693c3c2a680754475381d411d3ecddc4cf727e9a35513455ecb4253c2a6325b608f2c6aa1c9889e4c08acbe4d08ab46aa15dcb3a993da61fd50262a13110b1c057410ba8fe342a68496d44a78755857d1ea9823cb1aa887d60456422aaf921091c10354e59040045af23ffc095804ad0257025781cbc0ebe078383c5c0f1a8790079381040104e4ecc42c613b400a084ed603cab1a900b223c3a8d540b2707873176c577235eb0e9b05e402f281e55164e3c3a08f2c6aa2753a1790295085e003caa355d0d5886ad46af219900ccc0ccf066b033b81a0c068e0348019f00cd4492e273e227f8141e050803c023bf98a68047442370237809089ea802888130913ce273e15dd3a8e8d5404c44feac802a355139f113fc053102990299814ac052e273ca283c0a100780477f338408ada0efb53d90135917de4e8e2717874da3550ccfd710e47d506832341d0d08866403330333c1a1c068a035a826380c04b88502f808bf43be539e9198d39e69cec0795635210d207874313c9ce084da026e125b5129e1d369cd00f0e4282139a40e9a894f0ab7c92d82ba48608633af6e90d9006cd037901bd01bf40e3e2726214b014ce103946d7a1b611b6c86c506c7036580e180dd6072383bed09aab3be026b219190ada0b3785e7492d452b829789c8c8efb426f043485670aac90e18870d4362836380e40072502820d0991df684de03a6b3845913c4e2d4f4d217780c5a09fb03c033840983ab88723eaca7e8633a18c909da05de077f214400960277b22c592634098aca7e06832341d0f0086640333123781a1c068a032327691166e75ae0ae83fc75feb3d7f82a8815d24b741412430419f140307f8e13fc05320507814200f6c87ae66f622f180bc014a846aba1ab10d5a8d5e433201998199e0cd6066f833b80d1c06a80348019f00cd44df31f6507519f99a3ffc8d5405904f3a811a075467ada1ffe3a78599faa5041a0e86854333019a41a3c067903548164108d00474643709cf82824a27881cc96d820023ffc9b588876043b821e809140742440f01048198c057826e327c010e2086c503660367c0868894f17c888b78633b36bd9b728710438921b140d900dfe038f01c880c62862126d90646a10e215240b400e0666ac236380e4280a618ce8c9f064f05659bafa1b201c0f087218ce8fff26c7233180cc20cbf03c603e3c1f5c0646439021c850e4486c506c701b200df8070906c7838380e2425880f8003abd90c08572020022d790afc05497d710c676697b35190a18050e050f01218121c064102bc1354d14ce05a002a4935cd3e0087114713236380d9206d603848383c0afc284c528ca1892518d35610c484d5c4362836980dc20dcf037801bf00e180e36038f0f880983c05596179a18c90c34854202b08158809d889a6097506d5038301c207dccd8320c62871e436281c180e1050fe5326870c436281c403e002993438621c390d8a06c8038301c201bf49c960af03ed90c4b91f95aa8413091a0e8666068f015e09a761f484ae910395498a36d90d900d960389079e16ebe8e470306920a1003415c9f6dc3ffc8d54078c07c783eb89a288525052704e8d2e8006be46bfa1990199e0d06066701ab41ffe46aa2534052a04b1004c5426223abd70d2c317913d0fff2534096201d5e857626842295c0a584b97651983dd998c133569966cce0667ea1bf11bf686c5036481c400e400e3f0f803254a64e22abc155c1f0045e71294d0e2287124362836380d900dfe071781c781c9e07220312010011ffe4be2031821065084007a84633a137422300566464fcbc887ff83dd998c04cd51c4391f543fc63d93426e929f8983a1e760800c6aa02ef052a18a9e0d57435621ab50d5c8d5e433201998199e0669066b0337c19bc0690033e01a340cd409bf263c230d80c62871e436281c180e104aff020ca2178085ac7c28d550c1a0aec0fff264db32b04b100eaf6655486086c7a4f4e4bdd32810bbc4c9c437e237ed0d8a06c9038801c801c7ec9528d54381e65cba297e606c18925d4c3ffc1eecca6812c403abd1ffe46aa2635217782950c54f06aba1ab10d5a86ae46af21ec90cc806660667819a419ac0cdf066f01a400cf8068d0335026fc98e607a8663c230d83cf0b1d5988f46aa1d51810356b9a846e3d8106fc46fda1b140d9207100390038fc0c62c8280c650fff1c4391f543fc63d936568a297c94fc07b2662f21bf12645107698aacc444390a1c891b1c06c806eb01c483e012c0a3cf086c806eb9311d155c1f004388a38991b1c06c9036b01c241c1e4a3163e1063165812797438f4100198760419442312bfd155c062d2529a1b1651f4100118ce840e042f010b808584c1e261322abc3e0085e603169294d0e2286c506c701c901bac04d845fd1146c32342d7918ce8c460310817110c8c871046179fa682a0ca4aa3551304d080204b1043f013152dcc8d0643422147251451aa82dae953e0523814700a3a55621ffe04f125d111074967086c8037301ba41bae0700070b81c640e4c07281ec9b2f780f64cbe603cea1440096004c546832341d0cc8066606870345c0d140d1e035c026383a461da44be78866d139e85f2057f0614820032f380832862425d4ac05d3e00bd9d1bcf04004633b2f1d979c0419442f010b8085804d845fd01919185e05f606532249c0c49291208008c67421001088134e85f622da064682002319d131e4bac020ca211808420420021112ed89604cba94388218880d8a06464617ca3e855702f3894a686c50378128f95a5c111802b32249c59f41001085c042c09ab04004318a1c790d8a0de6180b92bfc20cc1c810e4287224362836380d9006fc06eb01c483e004b027b270fff2568a13c495fa07b264c692d550a5a053013a2a19840e408721439121b141b1c06c806e781bf00e280de706ef01c4809c21f001ec9b2da00f3a85100258013151a0c8d074332019981a1c0d170345034780d70098e0e91876912f9e09cf4274217ca3434100116bccb5e15f7ac05c12fe041942e221080084517760800862c0a24a15040bea055942e9221780970106696a28722436401890f3c4319d1ffe441d259c21b200db206e6037481be096768a370295028fc0a4205200294a13200c8c848c428801e750bec67021ffe0536659b87a88389497d82002319d1b3c06d906df81b981bae06f6037c01c000e504b1c428c01468092c092f04c7819190c4433be45fd010b8135e8cb7420ca15b0108c2b1e08008c67424621144961a8aaf0f8021c451b1c0dc71826028d90ca206521fda05668633b2c090e2087114362836380e3c0dc703192c1300ca028da0800caff255a041982002211933d4319d95d827e9436401b640e4407282577214a8145c0a2f0246219190c440b4e948b0fff25193a9f8200214b40a602745433081c810e4287224362836380d9006fc06f381c483e004ad8442f0c05d0ab285412893040045af21065947c8846030c04d502acc10011ffe0f765c4391f543fc63d93653f01ec99558852d029809d150e408721439121b141b1c06c8036601bc00df80dd606ef01c4809c41f002559810d1085d2ac208008421021104ec820022d7910bc042c4f9d0b5e655221c890d9007120f3c2dd7d0c307f4e954286c8038949c98633a3ffc8d5406d903730375c0df007262543a28dc0a540a4602910191909188c2f02cf01234222c15bf43cea12f012f4153e56b2021f8b734319d0a6c8a2e028b028bc0918898f032321144ecd51aa85282333f46832341d0d088685433201998199e06690687019b40d140671033c82638710a49b6023a211b811bd28c20d888d8f436521b140d900d96038f01c881c4e27457d470fff050783dd93fc7293e141e0508753b27454ea546aa8b2f0fff2355117347e341c400e401f00220e855987ff91aa80a1045640f6509be60290bce0ab30fff235503fd9197d1642946a32de94763017251f21b141b5e0708939506cc03780db5421a4379d0dea8d8e06cb01b601c2d272a1ffe0bfa0f510fff051f87a8824f3ee6a3550331c0cea0d571c8ea10350ce28ccf7d270664938d4a1f42bc12881198c3eda9311189723f2b756a1a407fea430215c894048cc60803219800e4287224723a36380d900d96070301c240e380e0e06db02d797b1485a002a4816700afc048c42c4aa131127e047115b9057182002319d93e2903942528a4c51b5e8db6436401b141b2c0dae070701c280e180e4724cb46ab9aa826ef40d900dfa070701c280e24057e020022d7918cec6ab549c09fec0a922ab2528caa1310e18870d421681b141b1c04194390037fc108c042002aca17640b888b9702b322cdc0b380646424621964127ee2228b1a12320a10375f64141e788667819c5c8ec11e58d540cee068301a5008e8b33f4237023780bc01ea80beb013098a6c121208f2c6aa0232823388b1212120eea0f1f03ed3edb82002108446bc31998d540bd605eb81f680b600b6707fd232f88d4805e4030123f1d75560d67435aa2bd8851c8664066781630198eca4a0afc05a002a48a1310b128b56421682399166e796a0d28869643320333c198e807218cc85b9063b016c40c6a27d603ff27bcc197c474042b942ee9bafa7bfcf3c42d7918ce86c4436527a050d8a0d960623818880e3c0e2702e227a7c32351aa9f3852548929a8a6e0537814e00e70076803c283df80fb004040407816c80b6a09b724ac03a994abc057c07a3acb31918c114890d246aa03e827ff00bca975e8d5404a803c081e108fd11aa2136e040045af31fc49274853a053b01ce492803a78457711a846008d1760bbc0aee1b5821b201bf405597b09040045af32351095a04ae04af01cb40eba0f1f02080209c15dd24b60bcade526d6086c80366836b80de40dfa249183c390bca3e1a74f146aa02821246127468d7f466781ab429503887077dace143c051aa891c884522183010d0922285de3d3527b2149c0aac90e1a8d8e036e011e58d540efb646a81231091a48f919c281e013fc647d524718121108dc047444638e22471203bfa1aae86ac46af219900ccc0cd603360337c19dc0d06066f019a8098884c55a4d811d1118e041d1c448fe4109603bfa91b81d3619dc86794332019a4198ea8820c44052113f70efb444f8cdf5147e052204730a99155941488ee2d207c90f685721b5821b201b1e06cd037201bd01bf40712071f122b491888e7752af0729a46127c02436c3b5c1f8e07544282122c18d54060009d1a1af91afe8664066783418199c06ad03d2af07d113ecbf28e421d97241246b4822902b9c8fc40e77076b83f1c5564870c436281c800a08265924120e9e179e08479635501494149c060009d1a5d000d7c8d7e46bfa19900ccc0ccf0336033b81a0c0cde066701ab4098884c5643f0d26c08e8841d0206a10a012f608a645bba12380964fe4208f288be045f8474a41311fa241fd1aa80a0818d7023a2115519dc866403370355c295046a3112d08de3ab736b04c4b81b200e25218e15ec1f480fac8dac13e0006c8071f0dd7d8fbe79e208f2c6aa0c6b8115908aaa79413d004e8c909894a846aba1ab50cc80ccf0336033b80cf83e48481a8123939ac11e58d54282a1d728ea151a0c8d074342a19900ccc06690336819e62e451aa81cee0ed707e381d510a0818d713ca09e8027460aee15592dac13e90070c436401b140d9a0e3e03900996490443cf874f10b5e5a250c6792af11c8996541c481c7c05de405d46aa0527a99282a89200090123d8f240c21db50b1d1ff2901805e51d3c22bb86d6086c80366838380e14265902bf0c01a403d1ff115dc47f93ca70e8602f2bfbaa3550141079d8865d032f3d8d8262aed21fe9c15c80ae847f523fd81795d3c51fdd7f8c858e196607a682c70794c3aac3a180e5285e5118e45db839a83c181efe47e803e123e1d0b1c3fd474f10af6407905781b582625c0d900712071f0dd7d3cf09f0005af280b9188c072042e221b140ba0070c02aca16182d6c1a510d2c866406678331d9a6d1bf58e1e47c8439a81e041efc0f9e42f242b6a3a803ef80f28074903bd03efc1ff407fe04db91ee41d6ec71207e7244f479e6e9e208a447b505770996db5851db10ae4355053fd87ea0556486c80fa401c350d9a0dde0379037e81c1c070a038e814101b1c06dc23ba81eb108008b5e42d0015248f0a07a043f6a15f80b1285884236010b40868841a021082118084429d102aca11d10bb2046802e221ed50b9809de44fb84e282bf0100116bc858942c4210b40868842104230e2280ab2848c42ec824fc08e22be3189d040042ef015f80b40054902c4a1565085a08460869050423550635c15ec36b0436409e5008aa8e0e038501c740f4087ac444789fec5564870c470fa1b141b2c0720037d015f80b40054902c42e2007b8015c6197c4744420601d700f08078e03c891a900f0c857823550179216951cfd0b7246a4238a87e5a3553d88a39da2dbc1d0c05e484a14716235811c608e34472643e822f1c8e5409b7235511cac1d4c8b1f22ea211145f3a3d1e0ae91c520ae4057c07532137238a51a90227a09b72390215f065981e968d540754532caa1210d9a85726bd5040a23520e77840b91a9076bc154415ed0d228d5405b24e950afa12c424909b58412a00e5a075d078301e141e3e0f2603cab1a901e1c89b702f211c000e9a8afa869146aa1424215ca1a442d798de4878505bf017040f2ac6a40787217f86f26339c6d6146df420601d700f02078403c701e440f28c6a4065f01e194eb046aa237001d3109b8050621664178857d3a83a35691ac08d8a46cf47bf01f601f6e0ea647df21f41197c0bc704db82c7c8d54322f8ba946c7465f11a901cee075444db81414227b1a963ca63ade0ae4b63a8d540452026e11ae81f7c074903bd03fe81f3c0fce42ba45cf865f014188d6646a4073b844f47a24e9e21f6e1ffc22e987d0853701f458d483efe0aa23da475270af6881f0ede03c4bfb3820611a703c351a9234e4f4499d6c1546314c33b9494309160b1c3e9a09b83da5726304754a4bc5d887ff812a0095204aa04ab81cb00e5c075c03af01e080f08078a03c621e381e3c079103c90201c16cc0794466301796342c11a030a426dc8cfc8a4f09d1a1af90cc80d063f5b46442336919b10a081fad43422333c0ce20696035a853d50ae80456422aa9ea01dee84dd1df509fe4a77464203a6319910ae40504232a8b63965983bea0a081fad46832341d0d0a86864332019980cd20cd6034c019e41a7c057a232a216316b7cdac10d900e0e0385119000aaa8554498f223bd0a8805404236011980afc1b2d0eda0eff84a781d310ae8463f42c70f0f823ca14100988931e46832341d0d088685433201998199e0669067b019b40ce20696035a819e47f8e845653d401239f2443ffc189e0cbe05e39180d095204aa039701d700ebc078103c101e240f14078c43c703c780f22079223092253c0e9885748bb50506058f826dc8c0894f422eca9539200c872043628367c4aa6857212698efaa12e074c86332fed48bf6863c03a303bb80a0c0b1f59ab0c6662f723a181dce05b005b3818d80c700506058f917845a9484dc0eb10506058f917848bca84dc02ba117483f3e1cd87d030e96039481d44136f167608a4fa7a08f088ef4467952482fa89a79eba0eb682293023858fa53fa0438ef7823ca22f8117e36b41d2d40870f330b1f4b273fd81cef094f075ba2bb9f3842fbc60343ffc8b860eaf42ba014122e24f92108f4048e1f24b91da2e0b8a682290c9991fff16d60a6a053207ff916cc1f8cc5b80757b16d5933415d01ffe3db342c707e98310c58884a78a4c5207286c806d7a36d91c1c070a071f01b141b2c070c07239168518ce85a005ab22cdddeb516698b3a0754617f07e0a2cd8f44dff1c2c7e05c43f391d6e85747c3d0551220783ffc8b0e45901fed14423e010fff8b1d0fff02f2109f43f4c11c40b4c2c5e19ec9eda0cf940bb081b05a57b870c4f22bf09d140a0845804299026de2bbc26dc894514b20e408722436281b200df80d8f03892baf828203ffc8a588508050781ec91eecc54f0ff191591710e4e8e119c04650206a12110978051c0cb42271c294c3ffc5282333f581d2341d0d08868543330333c0cd20d1e034b019e40d5205904234011d111bc046e0206b0f18822c52a10bc00d57435621ab51abc866403330333c19ac0cee068301a500d20067c06bf819a827464534023a2237808dc1ea80822a13090a2204f40a530479446701194081a8484425e0617909c8130a7a422752436401b440db206f8039101c98882e0fff2263114401d5e8fff228e0695c3d443ffd8f8c2d790b888710471321b140d920da6037081bc01bbe04e289cb040046332319d1ffe441d1ece2aebd179c07104388a38990d8a0d8e0364836980dc206f0038f01c241bbe0e0f02a4815690a84057e020ca213889aa8c360316818900c420f764271019193fc638870647031f90a3a44e003d9228bc09dc84ed446b212e9092a445a5282333f4206a34190d089ff243320333c08dc066e0338b5cd8633a3ffc0c608588458b2169408d80472032323dd9185e316403d92ccfd298a11d208f28fff02928293827469740035f235f91afe86c0433201998199e06690336033b81a0c0689066f033380d5a06880fea81ea1131c04c44262a3dd93e1807b249c703abd862e3d965a4d82ffe23a411e51ffe0535052f814c814ce3d2113a921b200db206e9070381c880e4c30290757a1410882e4317223621494149c13a35ecb25d000d7c8d7e46bfa1b0117fe066403330333c0cd2066c0677034180d120cde066701ab40d1004c44262ad26c131c0474420e8103512f6042805bba22992ae65326883a3d9c55d7a2f380e208711471321b141b1c06c9037081bc00e3c070906ef8383c0800857e02a4815690a840419622a211c8ed9c319918ce8fff07bb21388710e443d0318216210b4a093e032321231191c0c9e061781234124c0c7e43d9225d8713209a70f3b0c664633a3ffc186c062d031081919191c0c7e428e910a00b12893e024621234124e0492088b013b80f3ab8990f650fff023601278161c1ff202462f665667e0927055f051583d941bf11bf686c5036481c401c7efa8e0bbc3d9c437e237ed0d8a06c90388038fd0175100088124405466310d1d0a64fc020e6c076603e0026de1fc426dc8690077a07df01d261fc41e080f1443fc21a40794866310d1d7b748532752b3fb50633a141086b68917028481430143c07ca03e68243887d48cc686bd06004f27435e61db10f0887be9f00438821c450d8a0d8e03860381a1b8ca4a9603a37ea08f28508050783d791edc846814a087f8c667e8d07434221a150ccc0ccf0334834780d2c0679023a2237808dc040d4242225980a22052944f309cf836221b290d8a0d96037e0389c3e000ab742a12816855ba2ad90a827b2a0a640a671e9089d490d9006e9070381c38872285de0a54217801aae86ad43320333c19dc068e033e0f6710df88dfb436281b240e200e3f0319218c50c1a07c445af231180c4805c447b7218607f883d7a16bcc37115d7a7c000df88dfb436281b240daa07060384038fc0c648631430681f110afc05490623094650c4805c4447322e780ba206180427013481ebc9ec603cc211a149a41c410e228e264362836380d9206fc036b01c241c1e057e1d23015240b40251944732156916ac855e7b330f9f465f0179215f50cec869485321498a1b201b1e0dfa070701c280e240e3e0f84099ad0bbc434b07f7425d865f42fca1a390cf1197d0cda18ceb7dc4597016b90e18870e436281b200d88071006fd2baf87f73a92832e014d4198c433607f73a9382f242fc85af2319d1ffe05ea02f702f780c880645074381dd01e3c07c903ec81fc00ff807f844db90c79207286d846c7038180a924e728622431607eb2141086308cbe84fb2bd51ff70ae77263065c066303fed0a0c427d1fad05de21872331a17ec10014eaa86c806c7837e8156e8ab642a126648573bda6858f0763d1aae86640677011e1119ed6fa197d087e0bc83fee85dc8594073f03b7c0f1407c503ea01fc40fe90bc616ae853516ad09b70282909f43f450b7514dc0b7603b501e141efc07c007d381f601f6e42e26121c2e09d41a253c136e0ea64282c1eea15f212a00eb8075e03c081e080f08078903c701e4484cec24303a6213700a0c42cb212e22c78787c14d4526286c8070701c283f5a86854334835e80afc0f0f458f0a45862b411e518ccbfb5215821428142c073503b2c2b5a158ba788283026dc0a52a915458f0f87a15421ce40ed207da03ee81418136e427d1f4d0505214c21d181ddc1ec946bb235e91af68664033483358198e0685033d026dc511c3f5e851c873603b301f28136f0a3e0800842c021701355ebdd09f43e2426dc8506872d03ae83af81e3e0788614282c79d3c4253c843e1d3684b64267422f039580eea076e458f0d5ac5afb09aa08f2ab9f023c2a5b0477c33d90cf8866406678359c1aec06ad062b2315d0c201bc518f50b7799680ae7c6abe1036750685351498a1b201b1e0dfa070701c280e24266b42bf4206a0f7c17ea129a10201cac0e86212181ca581a28b1e1cf5424e47739093dd0e4e9e1163c1faa159c4241422f1090908a4076e458f0b5f45720ca7219dc9dcb0cf1094f526541f41d2f040045af2319d842e281a549c09cac0d900dfa070701c280e24071d02d0015240afc41f642c4210b4083288460210015650bb205c445cb89d090b38048c4238824fc189c8660032cc1f7858f0b5f5d01c9fec0b40aec618ce870e03910f3dc83dc14d4094a10395498a36bd1b6c86c80362836581b5c0dfa070701c280e24070c0723815fa10242d790a92a33a16bc8c6760fb216800a92284c45ab22cdc0c8c86250313017117dcc796e4ff615c60b40057e577d0e5603af107c1163c1dba703ce53214cf06361ffe0a6e0537814e00e70073a03b401da80f0a07c003ea03eb90fb207dc02020203c0b6405b520e5240e50db086d946c701b200e120e0e20e6216440fa4857e058f0a1310a9225414a3307d0458fc0bca0da01f413ff80aa6469ba1a710d3a8d3e433201998199e0cd60337033d80d02066d067f834780ce20696035a81a192ddc98960d6c7d640da80dde0379038380e14a33e82fc8534029881644831e857205738d5410d900e0e038503d1d09ba07995b8ca35d90d788d7b608021990199e0cd6067b01ac80d7c06b5033d104ac3458851d266b274a057b290ba068903d581e2a5534fd6a15c80d0a8669033c835e811de8c564236030d80b404d4682f08e5603af01da85afa3a030edd40fa453702dd80e70080f02d9016d48178c13820ac905b18201056218cc8c7e435f235f91afe86c1433201998199e0cd606bb01a080d20068c067d0315918ae9d23025f1a94a0abc145933c0c57933c0315d1aec86bc46bd235ed0cc80ccf03348335819ec06960342819e8825605294477a13d0262411e518cc8c7e435f21b050cc80cd60677035d819f40c574477a4c10927c329c0b224127430e0147418ac8d7646bda4cd50cc80cd6067b019e808f292d04477a2478927c31991edec10b208ca6f053a1cc100062b2315d0caa04e504e7014a5228811e218cc8f47451f815e0402e4100062b230d80caa05a00d3e04d450a6caac03de310064390a1c891b1c06c803848383882000c56461b0164594ec35d91af48664033481a040d0aafc281de40f64204900c473bd03c45afa3a785d01902e0ddfc1e190ae8954e0aa2059120688e9e109521b92605b814b4200c8ef7439021c851c8e86c506c7036581b6e0dbe06db07eb50d0a8669077d24c790cf208c70477ae22808d82849091904794204810e008720405023f0d5ac11de88a6466fa19c50cc80ccf033a81a040d0806bc02622315913dc1336097d1ffc3ddf0479423d01121fc5c15d1c5143ffc095004a9025501cb00eb8078403c501e311e3c080e03c3302350a0c1b924298040190e408e474362836581b6e0db6023ca954d3f5a8ae7034221a15263c8ccf03348689d118e0671033c8126411de848c424d01670645a229a0e988afa028306e49200ca3aa1df50c6647ff81544804a8634202fa12a0095204aa04ab81e100f14078c478f101880e98c06142b9040550d0a866906bd03be9113e05060dc926e6c369a0c5645330bf3157b08eff461b01110110c301b57bb0574028286810fd6c3ffc80708a6e0537814e00e70078503ea03eb90fb2405342ba3d86820023a997b0c8572028310055154e869e49b303d1d0cd232cc46bd014b414cc100655ec231590e4484440443030d80c3806c807b7a363c603610661ffe403303a081dc8804ef452806300b664cc3a9e7afe857202ba0c07c394d00a87fce32667fc7047942ba0ffa6013415d07d0cf90a18ccc0114537814e00b6a401c42ba1006d17cc49aa7fb676a24b268ae60553a4d001a6ea6710c052f0b16d00ea505990685218ccc001063f21af90cc80d0606b390021095240568008bfe742ba0ff74302cff950ae81e407fc30be605138ffad0952095604038203816cc05b60d26a133915cc06894345219900ccc069a035c835dc0a901e47460f1235823caff99117c08bf6d6732661d2d3fe1193301ca40eaa8506530705741ebf89fb86f3c181618cc8be63ca10c66469ba4e1034ecf5fd178e1d2628be912919bf05e50f8506be46bf235fd0cc806660667834180d0406ad0262a13117d3a12fa09b844920b1c1d560bca1f9608f28468023a211b811bc04844f54014444eb41638532493ba0f940b6f07e3ae9e10b1c1faa1dbcfece0840223a08f28c6647ff816500b2a0596039f039fc0ee00f1603e303e9c0faa07ee47ef81fc01fcc0fe7047d023fc7d4207e15f9ba15c87ed685de1fc5216307d4407f6466307c010e2486c81498b5508206a11000850229a096404b13e150440114d3f7003fb232f80a0c3f7f42ac0e9e1136e05351498a1b21b8e4164474f089b7029a8a4c50d900d8f06fd038380e140fcf42bf0c92466b03a460f750cc6059387c0174f0befd0e253f3e5fb3216307d648cc67ec53f5c03fb23318164e3dba4364037e81c1c070a0389272582c88fd647eb01d5a129ec9e208a405a002a48fd4c0bc8e9e20a6a10395498a36bd0db086c80362836380d9a0dfa070701c280e180e0602aca15f816ac8542128ca15787b3210d20b22280e429a8a4c50d900d8f06fd28069f7e217787e648b277e6304dc6f053f3002f207f68627833187e560756426e3f2984a782be9f654fbfd13fc05310299029580a1007b142f0052a11aae86ac46af219900ccc0cd6066f833b81a0c06a8066f034d80d44066a022aade09111e0fff02c8211a008e8884f0f5402a3c09848af613d9025dc1e9c8896426c22fbc2b44fbf53a94fb90207280f60d90a4c60b2209b71f628e9e10a6a0532081ca1b610db28db646c701b201b2c0709070701c481c8e3ee703fb2dd7d405279e2197ce5fe0800842d11cd0daf436ca36d90d8a06c806cb01c780e240e47405d3ed04299040e552628db64364036580e241e785bafa391d014cdd590d900dfa070701c280e24e042377a375652c43275857d0c9e1d49cfac425d228174364037e81c1c070a038903f3d0afc0b1e03fb27c0139241565108c0541020ca1711085a7a9a7d441fda0a6a0532081ca36bd0db28db6436281b201b2c071e03890391c7d4407f64f80202e858f0fcf82a88fa5c7d321d5a178ef5d610ae097b055322e585bbc17947d28c08e09b805741f46a16387e7c19e00d0804c54fea8107411be11d20a0805e51b740811c718805555f34b8ca86aba35790cc80cd6033538fc865f02f1dcc5414100bca3d8e46b3a1ad10d6a8d6e433201998199e0cd60340833fc0d080ce651193e66428201794419436e81a2aa15550cc812cc0663b8bb823caf91d0a4a0a4e052784e8d4f2625034ba001af91afc8d7f4360a11590cc806660667833580cd80cee066f01ab419f4145f1c988f92108f4048e044b2213c23a4f70823ccf6e47c3cbe3e1edf0f3cdf1fcd1204ffca7f57b6f113d7b670cc60633af8c90c880645132ca1b350a0805e503640d7ad0b18f6f27c5a850402f28d7ad0b1c1f1218cebe21459702cbc4cb286cd4282017940d9035eb4387016305ab4f831f0fc9ab02004996dedd4f8647bf885e51ed9a16383c44100116bc8a76053b814f00f8207d6020a01e917c1c3dbe1f7f0cc61f05a1631f014f6f10d900dae03850b6214a32be0143120114447341795ed9cb6214a32abc14312012784734141031ae05e513c38f66d50900455422b216300b1c088f043d8f6f40f883dea429a833181fdcf3e27bcc3cf845338f7703f6c2d7918ce8b2e0597816641e9e879c45ab21c315efa1c3679d8852c052f814c82072a931436c236d90d900d8e06cb01c481c7c0dd607278391c405c87a645af2f7100b8885cc08280f38892f4c7505af42fe865bc12114ece110217f405fc189d0bc77b61058e1fad06d97b51058e7b672931502f3da572610af60fc90d7f4360a333c19ac9e2e3f3e379b1bd0b6a8858fb94c8663018c10e3c8e3e436281b201b5e070e1498903d828227ca9ec9145f820022d790a740a7603eb03ed872641f461b1c1c460aeca4aa714cb79b72150400442f810c856f419740cbc0a4f71c10fff0f510d5743320337dec1c1795ebfca08063344e8d71c038870ea105a0057710599c3d9ec99811875982829eef9811875282f287d1822aa514c08929dc260463ada08f28907074301d19274c100116bc8c6742ff010b410bcaa6e163ec8b216bc8c67460b0305c0f2407dc05bd82dfc7ab407e65eb38794d0b40f58e198c0ffe45e382c7d933414d00a6205ad4387217940d903266471f02c7d723cf52d7aac3d27426f0f57829a0f5310d8a0d9f022e21175127e044402462a13836c41c214264f5190a6805a002d6a41a42c54f5010d8886c506cf8117508884d967a4e852d0663049397a728dfa4364302182002f4c4083299c64368a1b201c5c05fe57770441022ea1b490d920e1e02ce0150827208b57456b055a880fa1b200e14a1320bbc05e4062f0ffe85af21b110d949e814362836580df80e270f8002add156c854102ee05c499330eaf858f8eb7823caf3e1117c08bf0240812081dce0eee04030101811f60ed75e818f4047a043a5a198c416a3f46794e0ae804745267a33b90cf086640667819b80d6aea1a7548f3da3b7a16b679e03cf2458f816383f6c3f39163c1f82189e0cc61e76286203e14f06d0ae43ce547e3a15d00eb095023ca73cdf42c7015d1e70c2fe926941d555c901e9a0fc23c9d45d302d7c18cc8fff03d2af07c0ea8b55043640aac90e1886c5039003938793c07b84ff18e21c12f404c446832341d0d088685433201998199e066906638345c0d480d57034c035380ce20696035a819e40d520590457d8f2880c04bcad0294a325818fc861e786f0c66428e8147018fcb91d4f7ca323c0c9404010233029fc583c319d17de20c95269105185079f5d9e400eaac16ee84c542622355d0d588d5e43320199819ac0cdf0677033780cd407a55e0f81d516aa08ae71a4d81b2008e88e0e038501074081a84bc1e2d07b882e28f1b4098a8967025901ec10f348508028b01e9509ba35504364069711c1c070a071f0167077aa4f4a1a0c8d07434221a150cc806660667819a4198e0cf6068b81ac80d7c0d1e033881a580d6a06790354bc598507b23f85af2319918ce87a55e0f81d516aa08ae703640aac93e90070c4386a17110d8a0d8e039001c947868060245fb232b80ca80ca70294a1919166e3c3703dc2283c147e0c4704bf84f48d93c7fc93ff408de723b0c664633a17c00be20b8e02f9031f90f348ca7026e81919166e05190a2b0f0740f6087b84eba014a50a221ffa3df304de0ecc903e8507828fd1f4411e518ccbb9403f083f1c31ae3bce148f0ef514092079a5dfc234190d08868543320333c0cd20cf6035f01a580d6a06790302240b4779e0c7e43aa232b808ac84554294a247c3df2a767326d0c674262a13113fa4135c04af8172012ce07b84206a181542f007b0421501ad50a2c07a5466781374147e0678098e014d908e88dee437c2231c0d8a06c8169701c180e100720071f019190afcbc7e755604c542622e1a40ea8b2a90f4b0b5f1dd8818113c5e0d67435a21ad56588066403330333c0f4a879a43408355c19fe0684026e8131509889fd512ae87c300f70875450bc01ec1147e05164a3904794633217540bf004c4468321a110d0a86640667819a4198e0cf606930355c0d2c06b5033c883250c0a8c961965014a50ea88456422aa1270147c975a3df3058e06332edf518f405b005b384d7d75560d67435a235b9098a84c443320199819ac0cc70340833fc19cc386903ac2a234f29ced04098a84c447e7831997690291e1da9aed5c16ee8d57435621ab50cc806660667833b80d280d2f069b8359c0d040d3606bf8181576b20aa6442b8ed61081a8548420e817e808e88c7e427a34c6841f0540842b84be82e402e58096814c84b2320090302278a41ace866403408355c097c8b77442b82e5855341754175e097b0f17878a4154c883e081b0d064683a1a110d0a8686433201998199e0669066b033d80cfc0d17069301a681aae06b2035f033ec0d300671034b01ad40cf20d3e0302a181175ea27fe1bc60ec790bf03b105d78054d1d82c11e518ccbaab45fb22e3c195c06560553214a50a908429042b011d1093a494218cc8b5f02ea017e04192a4b8455323258083c052948360a3e86332eb81757489c605af825e80ba809bf1064a92e1365a8aa6464b01928083c041c09230c66431c8ebc00eaca04a3ca71124422b2eba516be05d40553210702a04eaad3ce40b8f0f2c8aa68663a78bd2c82866402ea92a1823ca31993fc638871004aeac51a0c8d07434221a150d0c866403330333c0cd20cd6034d0355c0d640cfb034c01a580d6a0679069f077100c0ababa45af817504192a4b84553232580c94041e020e041b09c2c319975568bf645c7832b80ca81ff24553223782a4413150988897a025e07aa03ca63a7e1a0c868443320333c1aae06b509af8b77906507e5825e02378f2ac15e1d4dc145821a09fa63da685e23faa1ed30f5b3550533101b201bf40712667704de0f5906c84ea505344945057875071bbd05af216800b5a870c438721b140d900706038401c401bf4ca826f18225a0988b869098b0b5e42a48e4c9502ea80e42e681b201c1c070a0389015f9466411e57266865c0296814c014cc0534080323318263807204390a1c890d8a0d8e036401b300df8071606f381c241b1e0e0e03890e6e10ae43a004229013700ae80ae71d208d10c74603a5003ff03fe80fec0f9e0282381e9d0e014147498a8bb3d933a1d1d24aa455bbecd5ac5afa295e7039040042a48946508e41e9b0ab5040045af2e284746484ac04af01d741e0c0f16078f83c980f2a850519dd8a57877f411e5745288be045f8120409040ee707770dacc3bd4e8880ffc0ffa03fb03e780a08320369f33a1c02828e87964927b26742cb71a0fc3135f46b3a1ad50cc80ccf0282a911932ca11e518cc85051d07a1428142cdc1e5afa04005d0301065083408460206aca756c1699ea0800842d042f360c95cf810356b7cd58e73fa8ea7593338a19cfca1d741d2cb9993f6109b71cfa21d3564cc39621e1d39d75cf38e7a873dc0eb743ab39d99933096201f9c87e173c9075a5933096203f2c1d6164cc25881f8f39d95933096200f84050503d2ab5f46ad632d019a00e71c3dc41d440a0ce736737239d15ce907ec00eb0e7423f601d5a54b03ade0a0c1fb003a88b5f46ad632d0074f2cd000ea08b5e5924823bd4ac88c56462ba11b01a0c8c360332013f90d7c097f0f6eb16e8fd8075a86332e689181c0c0f063b031dc0c780eee079301f740b62063503ff218a17346075a593301f954b100afa0ec68f56826e387b823cae659117c08bf02308120409040ee7047b1fa4874b2c9984b103b5e72fc8f1603ea83f7c0fecb98d03ab2c99857501f8609b8397f03f0ade6c0a0c25bd5cb88e3f1259006044302a19904a520d573c1b05066e350c665cb722f5817ae0ffa4300a359d0d6a866406678331c0cf0068472e105066f25050604dba56484db8e54072aa39674753ac9984034e28672c2874d593303c3915f42ba71df739585caea962072ac3ade72b2b22c075ba1415280ce5587e74e5583f603ade0a0cdfba1e0c0f7f03a8ac99857501f0a726c8f9e42830de2dbbec14185afa356b1bc58d15511dea95e1bc90ded408f086641ad72de300c08860546ab81ac80d7c1d2053fe892b5352e951e0a0832031bc034f899d6b866857b28059c8d0e40408aa8449022509dc0723a866406b3818113b8885f906bf21b0516ee8666066b093ec19bc0cfa72170cc70337033d9c85c197827469ea4035f235f90d82866403330335819be0cde067d011550892044a1ae6840d84ffb8fa85278e370274686be46bfa1990199e0cce71f90cdf46732199019ac0d6e6f190cdf069bb8e2927f292d871c48d37434e21a751a7c9e29433201998199e0cd603408355c19fe06b503430181571c68b5f02e40261d085012fa31887a320aaab8710aa90c664c6b831f94f289e8208f2847c03e12811c718838ca43320331c70deb8bb434221a19199e0cd60338834f808ac841c0aab066c066f834181a6e04564f4184408af68e2ed198e86640683034dc098a8554425937359c37a10350d0886864667833580ce20d3e33110c6645eb02f5c1dce0758460321ad51adc8ccf066b01a7419cc1e490aab24ee4c6b89e504f404e8e197c782e08008b5e42ff014e814ec05be02e00aea43e8c11e50a2004b00262a5f580d088484466781478999c11e5091a388a024221df10a389cde088ce20a145c4ede0a9297ea0d7c9fe11aff0c664288012c1c3ec16700a30126218ce8a3f15f19b288294a5f3cc4c435d91aee86bc433201998199e06b0033881ad44ebae19e08acb60d08ab04c542622e1a50ce28ccf034ea03f822b2a0b022ac2f9c302c31996f6c89fe1c22a3038181e0c77031e03bb80eb484dc1924818a80ffc8a0f028403de91eceaacb1c270a481081a868549ccb58b8663a33392a3c86640667811b819dc067c1815103784db8e03d0ae435504364037e81c1c070a0389011e5703438384240b7b79c1581d440eac2bb91bf583add5afa1d0e59680cd006688075045070e9f9c130e079522a377d428436d999248e07c0fec8cbe1b8b81ee9141cdd4a0a10dd4a64062bb969f308ef5a528478877383c7c0fb4075842ba03f1d6406135f465f03fe93e009c9618ccb80645eb02f5c1dce075846032359d2446de4a08f28c665bfa22858142e076503a8ade2c6efa8a0f028401ed90f5ca94115658103511bc04bc32d137b81bf381d58577237eb075bab5f43408356b4ac90a0f028401d41606a3a7e18ccb7cc1bed0df810faa06391bdcb7d89a2aa1990198e379269f127514fa41f00865f0de750fec8a0f028401ee90f62a94115658a481081a8685446f019a4a8fcdf21197c379d5bdf07f69be18d1550cc80cc71bc9378c863321f540c7237be1bdc87f68507814200f7487b15565b77a8577372e823ca12096cac2bb9bbbc11e56f4c04784477a237808dc040d42320121119ec866406bb0315918ae861d395d067a466b035ec18acb5e818af0a06139e0961d28c4792496dc4e8d2428d156198e866a4332033581a6e0d6706af1e9c857b0f0e82bc0f0e835aa35b9199e0cd6033c03399bc14a12c30241a510d2c8d2e43320333c0cd20cc7033c019c811deb70608f129151bbe8aee53e5411e518cc8a1632cf29410c9907bc0206c3199687c37161b5d23b780faa0fdf07f3018e40eac84dc1b992dd9d0ae807e14282374882820dba06e7607e15ba98dd616eba86c80389038f8fc94319d0db2070e02d6a196901c479e10d9006d9038701c894c2cdd400f62b6d31f9f061806178dd304af879e216bc8c67462301884a22c2d793e9028174f8001b201c7c1e784319231180b888fcf430c0db4c3d8c811c0aaa855449660dcd514f63f3e16eea52b45d792d283fb232f80a0c3720140ba1b201c1c070a19248dba018ac8c36194e81f854670055542aa217589504d5410ae806c803f0a38380e143249062b230d994eccd607e7c11e518cc850a050b0285c0eca0f7f03e403e5c0ea284dc1b8183e79197c0506148a8529822b21155106c4c7e6dae07c242ba07d20502e86c8071f01410408e36e15b74015550aa8b6ec461b018b40c48107843db2171416ee8baf0a9584f88f3622e9816ee8a7b1f0f0d37434f234f90cc80669066b0331d72ac2d790c648631461b0db0d188e05c4430c03e1d6da61eba0a0835ea6d9f04004210b1658234011e119dc912968c70712071f079e13e000632461b018346d86a7e903d723e1d08d0c8d216bc87b65919a2378188c0f8742e227c440c301eba6d628ee7077703a5909b805045b2b05744a3d05061ab5847682823698837c01c3820f685ad4633a95cd21b88cb6340d047942ba093f9496c1f9f0a4aa115908f4103502470b6f008ea884f0206a22593d7e199618ccb62146070303c0c100609063b01f740b6205b4031a831bc0eb484dc190187d204e562817436401b501bf40e3e1924818a80ffcb65e03f2a15d068aa86640663833d80d64366b0206ad62d6cc40cef433c230190ccc0ccf0358019c44eba2f9e08f292cc0897244ed0aaa849a034ea1211199e77526b169e72033c2446c89247c003cf09f4a43192d8ed0a4a364445738686c4ff62ab2438621c351fae86c506c701c800db81eff1b02a3de908341524028e023bd2f3e4a0668aa860443320331c0d6436330206ad62d3ce4448e3e9028174f8001b200da80e3e0f3c2d8c031944b301fae88cf40071a1b13fd8aac90e18870d47eba1b141b1c0720036e07bfc6c0a8f7a420d05491919c31996bd28bd605eb81f680eb084dc1b0983f1d6406135f465f0d5414aec3fea0ae80c06435aa6685199e12cc3353041c4a09057e4a330b5e461b0176418ac85c442e2ad84820022d7918ce8419454b010b00ab2854102e222edc0c400571456fa19193f2c0b47055f81940185e048c446b8498867b219f10cc80ccf06831fdd82ba24ee8364355084dbb5e7830e9cd29aa90d7056bc20eb7465f0ae7c3aacd759274686be4360a199019ac0cdf0677033e808f0b5c711df35c3433c2333c0ce206b51a7c81159106c0837263d04794242210f8206a88a645738896823ca20d808c81314114d04785a7b88ef9ac12d6f85772d6861aae86ad46af2ae450cc80ccf066b0337c19dc067c0335023bd081a847942368d210242411e518cc8cf6069301211123c34844338a19c9199e0669035e034b8d154c80c6b34358b0206a331d0cc834f968ab0cee4677a19e10cf2a9d1033201998199e06691a7c8331c0d020cff033881a152b2c11e508f088ef4427810a853ae84c442470d3b834243add197c2d7d0206ad5ac08f28c66423c223bd08da08de12b22a75d1a0c86844342a24780cc80ccf0334834980d2c0d7a34550cee433d2747c0cc80cd606bd8315d3a3272d66abe867a4e8f833595f8c11e508f088ef4233011b409088cf64332035d825b20c5645bba2e9c8aa4d3f41d4ed53a0db2070e40752bb9074f2d4f14ecc2acb1aa1023bd2a3c06794206a19a40d0a7b4a6a7a842a14eba131108ca531a3e221d561d3eb53842008a8a43aacd47d198e86654a8f219900ccc35050673833b819fc0d06034a01a0808f084c542622d48c097c8b5f025b2a7bc3aac11e52a4804f4098284699968010356a0a08ef4677a19e553a206660334854d00e9c8cff034281a780a2c04c5426227f54096c885703a822e58147e0aa7029b258a83aa410a853ae84c44342a19a40cf204784233075599018aee469f227ca69f10ae71a3934ec823ca1074106c04640262a5f5809088684424d0333c0ce2229a08f28c665a5ca33b919de8678433ca19900ccc0ccf03348331c0cdc068106ab81ac80cda0cff0358019c40d2c06850fea813150988b49b1a62a1004106e135c0258812f9114c85d5044b2180909380be7464b052986332a744081a84b644bd810a00b9008a643012110117ec8cae2e6904784477ad295198e86654667219900ccc0ccf067f034180d04067c0262a1311692c841d02150549053deb37a4ac88d06434221990199e0cf603388d259690808cf67910479421501035106e2549114d0479423c223bd690086640663895911a0e868443330333c0ce806711a420121108d2849a041b08a6823ca123808c8131f114d0479466f8339c1a0c25644262a13110cca841d02150199808d28cde023d1792823ca9d9867a23463023c223bd08ca08ce14eb8103520948cc7424d024d80cc85cce19dc86794332019a4198e06853da70400420881050502e86c80366837e80868d10e08f28cdf06770115908aa84784477a1238106c084f024d104a830c030bd012c359d1adc8664066b033993aec100116bc853a053b015683e8c100116bc84180256012b4095c095e03ae83c181e2c0f1f079301040104e074d426e01410676e3413452b829786830b42459e883bed09ba1df21dfc9962477da5e29676a078045a3811445564b0754386211b0833c1e55197c295e077f2a5ad9ddcaee467ca33e85a0429d9867a60efb43c0228fc0a6c94411bdd0efe59f8228dc1df684794291028fc148c17e143c0295cd091a1fe30364056fd090886f2025e011b8276e951e04638cb4057381e220a6c931c0cb1237bd276e848506c70369c46b41e5552bc33bd1dfd052a19e383bf94ecc33d103be2146021b886c8037a0cf4c0f0089fa4236023bd2a3c0679488f9ed38ff18a505819412c0098a931e4beb03419119c066414e88331d28c4a75c206c319d145e2ab253d901c310d8a0720032323bed17f4135a6776a5790de504ed49dba1834118e4d560868a81c0d9b2ab2540ba1c310d9006c5037901bd00e4052d208008b5e42290c99866f284ad025701d741e0c0f16078f83c98104e0f0e457d01410136ece620d900dfa071702f3cf4d4aee42ade338403caace3d141e050803c02c0d477f495990d900dae077da227c66fa8522051f8239854c8a64e147e50f65afa32d0077dacd000f008a3f19be0227d5edc7439141c33441dfd047959b8a120409040ee7077701410136eb65608008b5e59460cd750a740a76053b814f0082805be02e0080680fa285fe12b321b201bf40e2e02acaaf485e7ccc8913fc0531199a22be99a74315d18ac861d030802ddd1aae8664068307cf113dc13126554cd2e1aae06843fab1e7943640363c1bf4040056e32ca4554b4c76412cc09670f8504c498f11fd58262213150978097a3d51040045af2aec13e00054a054b07e0055bc1f081f8e07e11997a14a15dcc794d0f4a89b71993a283c0a1007b8581a87b087e7295990d900d8f02bd32b88282026dc6586b31c43f0a4b992b54cb21659607c207e381e9509bc2bb90971894c84acc889f036401b900de832e419680cbf11a0c86854332019a419ec06790477a11e108d8323e03dc211b811bc1ef94232040d8200213113faa097703dc228fc647cabca421681b1408328daf036f01ba80e400e4e15f62110809b0b04c445ba2fe840241db0618d04794663a33392a3c86640667811b019dc0d06034a019f0647c04c443dc213d008f0846e0294a2478f7cca6694f7c355d0cc80cee0683256496c82f7e857d1f3183d2a1379918c794d09bc07a5457d25949024a18c995881f081f8e07e107e7232f80af42cb803d2acac03ca6889f03f0210015972842002d0066fc45bc2be9955c363d0d902573486e22918d064caa14a64962209bc794e16bca53212b321b201bf40e0e038501c4852449e6642ec815f942643ffc640604c542622ca500aea060542e4242b86a32333c0cf095920b38056204430445050aa156a18cc8c0e0607818240fba07e5457d0c9c513fc053104db8c9f80ffc8cbe64cf050807b3a866c1eac8f3f593ba6ef52c444085604e06c806fd01c483e00a48a136e253212c4095990d900dfa0fa501ff9197c050619248628863323ffc0aa2322c460701d181d1e0eee03bc03c980f9a07dd03fa01fe5129e151564ab057c502f050464a506324f7f863184db8c9350cb80cc6192507fe992101ff9197c0c5746bb235e91af68664033483358198eb0ce0b241e5342bd323682bf3006844f828fc29882bca4f3621b140c4420172477299356c80f5693a584e98477a952027cc15f04e56a49a0af804455b8d087b09310c6647ff8c8050bd40bd605eb831ec1d0c0744077381dd41e3e07ca03ed01fc41fee05b005b3818d80c700fef44a7826dc2a0407a942820c8405a943fea198c320606032359d0d6a866406678331c0cf0069d4343057216ab0b6596c74359d52261ad61ffe302303fc01fe80e82074203b903b980f1a0f8e07c783ebc0fdc0fde04db8c7bd09bc1ea20afc2c5a1ffe317018e803fd9197cc74a3ad4455218ae8c5658b726f14171c0c7e432a0602868321a150cc8066906bd0315d18ac861d030e1cb58342a72890cd20c1f32fb06c81baf05fc05db04d887ff814198164c660639a89fe6075050415dc893b90ae431c114cc2c3191ffe07a8444f8c21860e41e760800847947ff814b060528daf436c21b650db486c506c701b200d920d9f06eb0363c1b9c07a8444f822d9088a088603cea263c083284d54427025f812ee0f76426227f8c60ea846e068321a150908866403348331c0cf26f7e0a5c0a5f02950141015de2f0b0633a3ffc5772299846cfa1b141b5e06e503d42c5d8113e3072032321e7557d88a2f028d025dc0f64848c4262212c0093206854beb019a4208a867960550fff03d42227c17f4292b5839098f87ff8c5803d4431991a0c868443320333c1aae06b50de2875145bbc108827843ffc185e07b2423407e982820100116bc8fff044f82bbc623c853502960297c08b0302946d7a1b610db286da46db2aee40d8a0d8e036401b241b2c0dcf06eb0393c0e240dce07238c495131eb12f04d3a257c084404c5498f2af751a0c884e02170199009b08cc702fe010350b8888ce04b787b285af2319d0bec05f503232171117f404d842ee8169465bc10011ffe04d542170af7508342a1f0fd3303e020022d7918ce8fff02ff0aee460e4079d58430c25461c40ff656be8b0c961c630bf1877022dd1b3e86d04368a1b490d8a0d8e036401b240dca071003900afb10e2a0e2e037c8263c085c053644d7aaf750cb005fc0211021180c8c85c442f4819380c9a174a0800842002220af750918884e024c81035096204640beb10459870040082002c3510dd486ec436281b241b3e06e0045ba108008882bdd4246210b5815c1001617e30c6045ba108057ba842e15f5013550a6c898f53a2a37390d92391a1b3e86d2436281b240e4006f913a28536820022d7918ceb0a6045ba367d0da086c506c701b940e20072015f6237fc131e042e04d7aaf750bf80bfa0423017110c8c85f40329056682002319d1ffe087b02100af75085c04d5426c21318131e8bfa169a037390f6486c90517acaf8200236bd0db086da4362836380d920d9f06eb03738116e898f021001355085caf7608f28fff051b828fc1eec9fe3183aa11b809088a260294a1a510d2c866406678331c0d08865e2a3c08ef4a62a19782002319d088a08b746cfa1b410da486c506c701b241b5e06de06e301ba80e400e4e036e01b880dd00dff039281be4609a852a029681488148c048c4323216780bec0ca6424c2af84134e842504eb897698172319d4e8a0536428c014640918864645a702fe8128e8cb7426c2674c09f876e21ffe303a07fb232f981743ffc141e050807bb21ec93fc6294113b307f550d0a8669033ca51887ff83fd953061fa60b4c251e08ca11e2094c04a409190d8f4cbda1b20090a67b2129e057a603f06d1036c9d378282300094ca86c4836401c394c9c1001085a3017510d936e8200210b4085c13fa502ea93813fd8aac90d90070c4386a37dc1c7c06c506c701c801c9c07185e4106240fff1f5d820022d7914ec0a775b7b047957e5221bc120c0e56039681cd80e720e7e074383a38136e2feb56b1216a80b52052d0298019800cc42ebe5f99040053958a4e05fa0852d0298014d00cc0066208032bf310e4087214362836385d20873046cf836f80b3805a8044f81231116e89474443010b420ccaac929e62da056c80730829a0bbc4803410015f362f7f422f0122009120ece03b801dd80ef2081f04130bed10cb8052d029a033180cc0066204dbab71875fa11157cecbe9d088a0ebf44db0b5bc5f4a281a436401b34086a0761444f8be4022e4be7c5f4884de0ec3281a436401b34086a2f9008bb09b75adf09b75c9b089f17c808b78200221d810ee087a0245024580e8a074815ec0be2909bc1cc61b3e86d2436281b240e400e1e34290c67445ba367d0da486c5036481c080e400e1e0933a75b4398c26dd7bacb4b555941b141b1c07020388037fc0ae0856542fe1dab82002319d5e868594059702cbc0b320edf078b81f140fac07f20320019085e8a05ac438621c351c3c86c506c701b240d880702038d037fc0e3006d217a90bbfd1e9e889f056f222dd10bc4ca616bc85fe026f026f85e940ac742b2a2e7c5f7410010bfc088604570ae1020cc1970198cad8a0800af13428483c181efe07c903e60bc655e48852d029a040190e40872143912391d0f4486c506c701b201b2c089f06cf836f81b1e0db6045ba221808880419487a848c96b78aac90f4484de5b212df95c590b5e42d0818840b10863142ed1e6c978ba13783d14b6805de2100616b79a14972e219700a5a0530029a033180cc006625e0907204723a4cc50d8a0d9606cf836d95474b9f858b42eeb17670add177cc1c311c3c86c5036481b100da468ea5deeaea61ffd0b5e4633abbc4200c85ee05efae7f83902391d0d8a0d9606cf836d8943c100116bc8c67429d029d814ee07c107db01f780b7c0646439021c851c8e86c506c7036581bfc0e2f0703036d85da2859c02d401231113c2b7a0bfc0ac755638ac68633abb141f3e0ffe03ca83fec56b68646444310ef95b98ba045d4e85aa02d48ba9858be04004633a19190e4087214723a1b141b1c0d9606db836f81b6c2eac15eea1134085a2bd844a3916882002221808422bd8424c100e9752aa60c3f64100118ceae9442ce016a0564e29380323212310e42889e06c70af611b7c088604a3a10b55eecba410f5485a016c80b5782002319d52700646482ca1c81168e06c50246236dc08882bd8424c211340842af760800841056c9292b0f550f1603e301f540fe00fe7080521c810e4287224723a1b141b1c06c806cb0367c1b7c0d8f06db0b999168e048c47a721110113eaf6208009fb047a72227c116e88860222010650918842d128f2e4f478b01f180faa07f007f38b5bd729c19e40d0c95925564a04a16c72b6407a74b6c85b2ab91a15cc24f9127e01551408e93aa09bc794a3b783ffa5c708f9f55dc8b90509bc3d1a4a1c8508050783d791edca94115f72237809784d065b882d6f15dc8b76d14ae0a5e029881378137c2e1e56238a87c3c44319d08b208af171109cf9166e1f960323245080c4279b208008b5e442307b38543cb11c0f542df702002b7714eaaa993436401c310e1a8e1e46c7838f80d8a0d8e0364876f01b5e06dc038c01b485bf22e024443011100832848c4238123b820021169113c044d0246210650b3804984213274288280446083c4100116bc88af13aaa16800d9005ad4389038f80e1886c5038101c685bb89dbc101b2ae000ae2854e054f017113cd8abdd49a404140161e042127192a1f0fdb2dd856238a87c7eb410015b948f2702080209c502ea938155921b201c3c86cd036481b48086a4a1e5b1caab915592b64154e411752672aa5a08008b5e453b029dc1f6c07de16b78aea96dbc2b9849f22bdf127e093ac2aa4a4e04ff6048c444f02d1c56f4100116bc8cbe16c78b5bc5b4e8a76053b83ed80fbc2b880f492da443ae8a60c3c44b68509bc2d9556f72d9b5b1d070c470f21b140d9206d2596d2d9514c181fb00f4c8fd616c82ab2823ca22f8117e0461047b1f94844face883b32b7392caaa6613c62859c06cfa2d1c873c100116bc8a76029e143e86bb235e90cc8066906ab81a1457b82dde5af4066a491594a78663a19a90cc80cd606b3835d81abc0c56462ba6f14171c47d65ac48509076703c181efe07c503e481f300f4484de16969e338258812c8813cb5590ebc078203c481e281e3c079103c9053d00b240794465f254e86332b4f516dc0b6f074303b9c0b600b67031b018e05a9405921ff50cbe09afa359d0d6886b5433201998199e0cc7035c81ae00cf006bc26b52cdc472b01cb40e6c0739073f03a1c1d1c14f25a610510025801315289e133659c2ad2d0e610a2f3d5d089f16740b4850d8a0daf038101c801c9c2ce302d622d1c22d0a6e208008d9f06ff01c90116e888602220111457ba885e02170b4310e428e464723a36380d920d9606eb037381b6caa2e16bc8c675679816b1168c0b470323212310db086d9436d236380d9006c906eb01c481b9c098f04d72135515ae05fc029501711227ea99618ce8b4f059b815800c8c8ade452302fe80e0a84d846cb06ed870f2aa0d0d920886036908b78633a2d3d4d5475503f6029a20e6104b645af84be86332b3210b720c7707770b3540b241ffa08f28cbe0f64a35d91af692d0433203358198e0cf6033d023bd52da3f5e0b242c9303e801f841dae0f8603f101f900fcc0f0e03b601f441f9c8cbe165c2cb795cfacae826f07a5965887e0822e21175110c04440ed5040083d2aae7d651c3918323410010832884e0206a331d0cca922b0a8f219900ccc1524588b040045670227c5370ab9004430b1c8556004194427010350cca922b0a8f219982a48b1120800ac7142ca01dc01e2c07c603ea81fc01fce0f4e426f0227c5370888602220168058e42ab002d6210650ac00a9e128ea2b79085a0e064382236380d9206d80370012310a44251e5506755258be2c6956358b19d0f0a07c058b7075d03b32c5b83ca83e7d62dc32f8530607e807d301db80fd8078803e22c4383ba01f641ff68cbe564f2c5955ff076d962a21da80fa807dc161507d296248b135530607e807d301db80fd8b10e1dec0ffe07f70b0083f6c32f853241fb60802041a571b0d0603412bf0865f0b0e4587e84de0f4d040054b50afb90f4c884e0994a9b88663a48ac0cc8118946bb0b0ac62bc1a15432cae4425a00c56462bab0ac16ee8ba7259b0b5f2415047946332b00914de05380202016c81f7c8aa7465f0964d1a6e869d434f234f915cc134003320333c0cd20cd6067b01af80d2c067906bd01a1818ac8c57423c223bd0c240c1e0233031f9090886540e90218094e201316532429831528aae1950fc11e5102e08be045f81de93f2a04754677219e93a3e0664066b0355c1af644da097c1312147e27ee081a841a566706e50375294286f721be50d8a06c9037281ba80da4aa7e168c0bfa0ae3113f02fa05668573093e54d244d18200425ec2624135520e0af2a0a92af060a681006528d88b782d00a64d0a92943e1b5c070a02d00a1310b12abc14312022784734367c1bdc070c045ba14d90b5c85ad449707a64820c16803b7ca64e0b4005490b132588542706c6854b02f3c55b44e8d0d7c8d7f43320333c19dc0d060667256482a48ade85939f3d8f80266b92c429d586c7c96203e00a03a088842fe179e15664b107ec208008b5e4390a8ea91b1c04ad02570375915c4233c25a02b91572d04784677219e50cc806690663aa21862ba1840183c0b774eb512cd89a98d5787ff81a11261668120aa22b8749d1a1af9561a35fe113eab1a56f484de15c087a682b822b79153e2fee533454c616bc8c6742ff01760558279b253061e9a5666852d0663019800cc42b7147cfaa60c3e242edc6274100118ceab6615b2221d810ee091603a281d20116ea51b0c8d0fbf54c18fa695940ad811fdca9830fd12ae315adaa60c0f1007ec568d04004633a1e541ffc2a58432321c810e4287224723a1b141b1c06c806cb0367c1b7c0d8f06db01065089a042d566b04004633a191952d407204390a391d3f6084194362836381b2c044d02168367c1b7c0db6045ba11109b64ac991fac88cf023c233b90cf2866403348355c0d0a069e56110ffb54c18fd682002ac09105c0876043b821e80914091603a4022dd1b3e86d04362836380e04072006fb037fc18ce87314eb681919166e0565554b8ac783320333c1a0c0d37035684d70098a84c445bba20f8175e2a9e55102ae15571a313c0edc88cf029f011e10ec28cee4677a19e10cf2889f033201998199e0669068701a680d48068a06a701aa80d7006b5034f02a9d533c844514e30ebf877b2a60c3b74100118ceaacd459702cbc0b320f1703eb016b10e188e1e436281b240d880702036901065089a045c442f0ade9564aa8ac3e24233812cc4c7a5588aa2b1f4d044517dd27fb02d00ade955d21e215306a9360cb22fee08d804a00477a14d90cf08a1f26692ab8551587ec954e2227c3c66aa8314c98a8ad542416b934369ff218ce86c446c7a1b140d900d9f036c81b980e4408b7526981110131e048c4fee22d1c17f476c6116e84d54222898f951587a6858ba15c50cb20bb717f705f4150f05ae494ba1c311c3c86c50364836bc0da4045c422ea225c8b44263c0918852209ab0ae60fcf893e42504155654fc1fb60800870c553221b14085a411e52bc07a654dc221ec088a2a5a079b2315d18ac84b1080aa34191a0e8684433201998199e0d0e06ab81a280d7006b504c706f1439a8185a0be82b1a0e188e1e436281b241b5e06d2045ba111009188522247712d0420e9cb88633a33180cc0066203ca83ff83a80191a0f58aa1f54cd043754dc41004119e053e0633211e129408cee4677a19e10cf28ae6033201998199e0669068701a680d48068a06a701aa80d6006b8035a81a78154e8afb14e301521160c858145af817500c906c66543e84010467811e119dc86794332019a4198e0d570f9721a14feaca7bc54168cee4677a19e50cc8066603348331c1aae0cff034281a78081a84c5426227b4c10ae04b6453d8aa7823ca11e111de846802330549053ae1f2e4206a41290cc80668449b0339c19fc0d06034881a500d4c06690294a13150d4a0515425b22bec184c0a7b2613047954e8811e111de84660a920a75c3e5c840d4825219900cd48936068301a501ace0cd60294a13151abc09960513812c84192180a08f2842a023681311090894541a0d0cee433ca19900cd20cc706ab81a14081a84c54262212c8f84c11e518cc8548457d82d7c0ba80b0642c0a1809191e1d1a430aa1240096a404e18ce889f045ba367d0da486c50364836bc0e0407200727038780b4005ac42ce02cdc091886464291044cc91dc2b980a8c155218ce85a002d622cdceb7c22dd0da486c9070f29938467812c498f4117508b8844d3a8906c503860164881f411e5274686be46bfa1b050cc80ccf066b033b8199c0cfa023c2a5b4477c319d0b2472f208f2a976062ba35d91af692d0433203358119e04660663833d80cf46e8608f28c1e0308075a82312922b0966a4550244488cf0233121a940e06f28633a1b110d8c8d8f4362836380d90070c070301b640e441006529d0c6654a409d9818ae9b9f060f831f93aae8d7f4360a1990199e0cd606770333819f494620b40202242d622cdc0c8c8bfa0f4d0d7646bda199019ac0cc7033d1d7e84c784d58663a19a90cc80cd6068303578098a84c444b39dbf86db2686d1b2c0e47200d0510025809d69395a5888633a1b640e1c1039459702cbc5ab4227ccc341001156e8ab642a11e5c9487275e834aea84f3b6104004fc20b5e8262212f0f5c4331d0cd48664066b034181ace0d5e0b1a84c5861b284c834a21a590cc80ccf0663819e00d08959234ae9ce84ed91114823ca319951da859402ca816580e7c0ede07d383f7c0fe00fe60637018e4502ea80e4fa401b203e000dfa03fb232f80a0a0f4e426e83cdd4092206005bba2e98f334a32914de0538029c81ce00ed007d403ec01f641f6e04040407816c80b6a272b140baa0393e9006c80f8001b501bbc06f206fd038380e140fbe465f014142a00a6ab4e47055a42a0817110bb2a13218cca8601458a3038181e0746077701fd0501c9f480f8001ff9197c05050314a3f5d1aec8d7a46bda19900cd20cd6066381a140cf4a23a08f2a8a21450a22f8117e0461076f83b9c11ec1fa2540727d203e00077a458f076d874324e986332a22d17ac0bd703f883019501c9f4806b3a1ad53e000664066783fe9198e06780342014140fd48b1e4ac915024f569faf8633aa1f1165c05ae438721b204ea40fee465f014141e9e84de026e83ab94f0e1e72501c9f480f800a1d40f5884de02822864865f0a1c109bc07a64282a86d82830a1200eaaa853458f035d91af6a533033203358198e067a4ac907ac475ba13744f281e820bd40e8703ba01ff00a08285603aca1ea909ba27941e7d04de0f55045c42180419858f0315d183c06103d1f059c0b5d0d8e038481680f664355c0d7c7712168e6636197c05050c6b8115908aaa7ca141da359d0d6a866406678331c0d08a0ba0c088605516f05904505c8d064342a19900cd20d570359035e8494e2dde202a9e84441b810a0206c33d90cf88cfa43320333c19ac0d0606b381ab40d82a07e17ac582227460604540d8605836428178c6317d6838701c88200c68520e449ffe08008b5e455b22add152c054a02a087f5c20cc9d454e561006439021c890d8a06c8037e01c49335c15690df88dfa436281b200e4010064b3f060553fa0c66881d85ad8381238190d8a0d8e038601c84d0a49ead3f749eac990c27fc0a0407344733280b13f4c319919be945c433202f98d2942d790e240e3e0f3c27c00188e14b60c650daf436ca36d90d8a06c806cb01c780e241e78472387c01016c80b13a942bd83e90259f4f8001b201bf40e0e0385272582aca13610a8205fc0b8927940c6b8115908aaa7a00225011244ee014a813dc217e43b888b774b2081ad5081a8ccf0342135c8302278bc0d6a840d4667820dc977c1ba91bac86c506c701c300db0072145e706044302a17e0a54c11e518cc86044302a1328099809970d2b0529835f235f91afe866403330333c19fc0d060341033380d5a14a84acb278749d1a1af91afe86c143320333c19ac0cdf0667033e808aca77308ab241f022b211554f0214a81024a10c8356a3579199e0cd6033e019a93b9c1af91afe8664066783418199c06ad0a541ed3823ca21fc10fc64ce08f286ad46af2333c19ac067c033501211206a103609345e3a1aae86ad46af21990199e0cd60677019f00cd4946208ac8455443f821f8c9b49d5d0bc81e523de452a20d9006d9038707d482d7437e8fa542bd83e90259f539581b201bf499ae4e6c11e214de053802020203c0b6a995a18ce8661065f864682b329cf91bfc9322200d05ae48310566823c223bd4a2c884f0d1e8cf6828805298cea0cef8a542907c1aae8d5e422aa199019ac0cee033504c7c23a4363d25ec86c8036c81c883f2c41ee0afc26a316bd04795385899ad3e0007d247df22c784e049a04132501848098a9ad0452389c400c0a945c08f4a7f00fdfc265817ce84b64358a333c340499590a5c07d245af215f84df0270207df27c01351c3ffc163c0c5746bba4b410ccc046606a701aa8166c16020c1a26e807df22c780c2426b94e8726f0508dc1ad04477a47a519de89960333033fc25b43199141e050807b7a3d7d08d026db063f29b1d0d7c846e0332033b823a414744d9c06055369814a53fa086964237145282880139417ce84c54cec06b0835aa1ad9199e06690342034b84cc6131608f28c66463f21af90d828664066b0337c1ace0cfa022b218150908887f20c30400423ca2c780c24264a0e8723d7d0908895f05070123409c409df421088d68633218d016bc8ace134f217783de4857e02a4816800ab2858842a09fd38633299d81f7c9f001335a99590a100f5f4289099e40fa484681344a1928160e86a646a7219900ccc06b2035a257b823ca181528b8266f46b3a1ad50d6c8456424801990199e0669067b019e01a5c99de0a921566184e1f4a183c1f4a20d812120fa48b1e0ccb06a610c08866403590bf6861381931160ea57d1b0d040045af22add156c854102a107e4c2e24153020cc1394294c363d25ec86c805a381b644af49e8e091906c803668100110dc840e086d25a112ec22bd83e90259f43640363c4bb20fbe465f01418159c991e19ec9ac343321a98863327ea04c6604565312297e419ec8cfa4332033580cd8069406b381b0408808605430222f98099820cb18fd0c66466fa19c519cc86640667833580d6406bc06b7018114c4a0c56432a0bf6858f07d2823ca21ec4bf20484424c812310b3805ae438621c350d8a0d8e038101b701bfe2604435aa1ad91adc8ccf0334833580cf00d2e0673011550934049c023a214a5118e0a1f093104004302a18110be00bef02b3221180aac04194216016802b8c11e518cc847a0246821fc09188b4702d6a1c310d8a070212ef8115519be86704673251710cc80666066b01ac80d600d6e05f3a18110c682fda111e25dc4f278d67830222fbc0a9215c63e0080f60fa08aa6469ba1a710d3a8d3e433201998199e0cd60337033d80d0206be0336833fc1a3c0671034b01ad40d0c13a3022b211550c0aa5b6028225ab828302c7c9624115908aa86054282896ad08f28c6642250963d09088514064782f98091c254c12d304c4823ca1315132e0896423d04408294a1315097c84f2027484b682ef080f4f7941b640e1c07221179107b83902391d0d8a0d960386036d8993415e8f224625d2b441418178e7bbe0bca12da30970c6642f28612d1a6e9e294332017e8d2947cbc200411e519ec8cf743320199819be0cee066f011554a9223be199e353e0d9095ea17ec18122792319e0d90070e0991a573836401c483e0080da3ff6437208f28508050783d7d1ede84784477a1194927c625c3e621f4a436401b6528d49574262c957c2624283c3faa1cd2141e1fd51edd2557098b0afa485104564f6e07b4c3f5e883705af84b68477a11e10854041d081b04a9025501e5137b689b74a6704a90dc9079484ff81408097c94b20934225a223233ba08f28d77496821998123c06920a2b0c360236122083ca232f8136e2533130f0508050781df91dfe89b704c3a34193730341e0a0a68120d888d8f436281b200e1806d9407704b6130f0cc706aba511869ba1a750d3c86640667819a41aae06b506bd02ddd242a181209b87e8625ba2b7a0af476822644367e0e1c80ee0b40162611de8478423ca1194119c486a0c4205a10b110b774547040d9282856e8633a14300a1a075247cfa14d90b40059202bd1a58882a87028214840d89d1a68f435f432f84670232f3cdb24b608ab1fa51bcd24f14f52217c4f1cc34dd0d3a9e2943320333c1aae06be035a9dc482aaa155114fc4e5e4670232f10238b7782a2902782a28b77823ca3ffc081004090205021bc0872043a0483039580e5a0736039c839f80e828e87074701008080a08f7023f026dd24fc111525741684148c0621196f1124466fa19c10ce28ce64a2e292d90cc806660667833580b1c069a06ab81af80d30069d06b7018113b8824b845af82e3c824c2ddd0ba888b219be86714673251710cc80ccf066b0355ca384227c45bc31990a0c24a705bba2e9c0bf08b4e18cc8b5f05c702fd90ca818a63f60401a0cc806be27470504123821970197c13a343a4a1af91afe866406678337c1a0c0d2f069b81ab420ca04c44262a1ca512be094f123f02ddd175e097a03982399d09bc0a0f02bd091fc436039de164e90a209640b9604b38397d32d40732428b014200af8044511b721630164e05551cef233a073ba907c20ca072944a784b8048a8a049072fa65a848c6858c47490591121088d700c0a86b5466781a100d7804c544b3817280e648c5703a4a1421214453c8484a24211225a8f6434080e5f43a4a2c9d208c1001098884c544bb890ac0e928b271214229580a100a0f03992399d0960097a072fa1cc116ee8d5743320359c0c088bef044f813610dd48dd64362836381b3e06c60f979bbb8f36a1754175c6a2e3e6218970fa5901f82c608ee90be02416480328ea83984337d0ce28ce643320333c19ac0d570342035b8c6544b8029e4240252058397d0e60a3aa044f8111434289394116f0be611ec81311098a84b004cb0731547ce897a3b4d0c664633a8f481cbe8be611ec81311098a84b004cb01cc947ce8d6743320355c0d7c0b77463f21cc112f40ca711d50399d0c8c8a3f05178805cd2e4319942780b7746aba1ab10d5a866403330333c0d28068206bf8626425f41474294c34190d08866406678355c0d6a213c16ef044511e0042950b3805ae4386a38791c3e8d8e0364836580dd006d2037d02699116e8536426a07308200214600a32108d486701b211be4100128b810650394a253c25c00730426f08ea8200c1a144386276650d8a086704331047820021c893b1a86c80433821989424100140920e5f51ae0181528b80d67435a21ad520ca066403330333c0e52996a035f019d00d5406c2033c01a100d78094f097001311098a895f04b3817280e648516022288de046dc9006439021c890d8a06c806cf8363c116e845d42161f1a8633273150a1007494314a1870163c09ee063f24b5823a442950b3805ae438621c351c3c8e1f4362836380d920d96037281ba00da406fa0268a22dd3d3a14da18cc85f105c701720098a8d06434221a1515ec06640667819a40d7c0671035a835e818fc873048328181109ba0729432a0253c088a0629044f81d25116e8cc60369244510d92059c22212330518e08ccc0c0a92db435aa2e5897842e3c0b9012400aab22d1464d232c42ea01754861c18113c5206b542aa2333c175e44564624a31b0302278a40d6a8ccf034201311175e055442c70e7a82ea0175409888d0743432199819ac0698069f21b085bba355d0d5a86ae43320333c0cd20cee067f034180d1c0d2f069b8359c1afe068d0262213150c0a8604517884b682be01114134e8dcf437421b141b1c0daf039001c340b5c9f960b5b0c665171015510aaaa2ea063f217e8826c3199192c0c8f02a0211a009d2847544f384e082c701500154c8ace209b0c6642ea817e0174e04c4468321a150cc80669035f035e818fc8c8f0c5304c9114c08ab90a5a0534080321c851c8c8d8e0364837581b9c098f115ba1ad51adc8ccf066b01a1019cc04c4483281cc112ee0729444f84d58302284f017de0b7743982355d09ac866404bb92a1863328a25454c06054302284f017cc065633310fff06b3a1ad50cc80ccf0350835581aae068405bba1311175e05d502b50b3f82c608a311ace86b543320333c1aae0684034e82ddd09888baf0aa9213c0f36816483a4c82e844d22283439b03a1c1d1c892643e62279113e086300c0a860445f32276830301f340ff888d60ecc07740777a22b910f289b542788509073703c181efe07c903e621df85bba355d1abca184408f0c6747ff82cb8165e0599073f03b7c0f8a0fde43fa086300c0aa13c02f802ddd2c820d574356219900ccc0d06069b81a080988a197025f2215c154c8aee053d02d5920c42b1a08f28c66511aa24180e8c040210f72359d0d6886b5433201998199e0d57034c01a100d3a0b77426222ebd0d843ffc43e6222b111801fe5112c88951d1e0f2603eea1df82a00aa687ff8395c0eba076903b9284d90b9c86300c0a860442f802f9817de221a063323ffc1f1c87d20d901bd20800a1fa443b021dc0878087a0737084f02c820b774398a355d0d5886640333034181a6e068202622865c12ee0734425f228fc10ae04d9455322bb80dd48a7a0362837f82b24319943ec21df478321f4863323dfc427887aa18cc845e076701de0431806054302284f017cc0b7746aba1ab50cc80ccf068301a501afe04c5463f22659065c3199426c217310ca218f00b680c6f10d581311098a84b110dd818150c08899610e001035198e86654332019980d280d2f069b819d84194055542a0254792a481d2011bf085710d7a19901a5e0d3743610d67435a21ad50cc8066606678331c0d30069d0206a215c42f215521a7e06a1035901571026434190d0a86864332019a419ac0cc7033c834f84194055442aaa11e111de841e042b040d825801440098a9ed509d104c44262a12f0a52486300c0a860450c50811c16ee9e0d42ea90c286b3a81a48954861d4278858e1f0f0b7746aba35790cc80cd60683034bc1a6e066a0262213150962040d442b881a8553485d40f7c8a0e0f6b0a0f028407ad823ca3199117e0460024083bb8100c040610aba355d0d5886ad433201998199e0d0606b381a080d200d7f0262218150c08a13c05f3012f9206286543f4f0b7745d3084f11ace86b4435aa19900ccc0ccf068f81a600d08069d02622131512f40baf025803b1d0aa88aa643b1228380a808aee02c687e403bd431990c0a860445f3017540bf0513608f2894f1092a22f8117e0eee023a233b90cf0867943320333c0cd20d57035a81a143f1e2dde18cca1061086884310c7805b4063781d69419419a10302a18113bd286640663834fc0d4206b20206a15703ce4204c022aa53282624841d023c2ddd40d20605430222f99064c2b3907bc1004096215ed0262a1d440eb40d06434227af90cc80ccf05f30355c0d6a20c90c0920e646b3a1ad51adca06903320333c19ac0cc706ab81a1019cc040d45bba13110eb4842822490c664302a181117cc20ca1064a355d0d5886ad46af219900ccc0ccf066b034180d2806a206b301a800cd404c44262a1574081a85d504cb08131195c14a60b1c3f5e08f28c6645bba17e00baa04c4468321a110cc80ccf035f01a5818fc850a050b0529823ca31991ffe059402cb018f80e7c0e7f076f01dc01e2c07c603ea81fb90fe00fe607f3823fc18dc0639103002ddd1e9ca0690302a181117de05d502fc8175009888aee06832341d0d088686433201998199e0cd60337034380d1406980358019c41a7c098e0f06a2a994106894f03ab21638404615023e90103e438621c350d8a0d8e036201b940dd4072003928263c40d484004200810683ce2041c044b010650f6288a7022801d5909bc678a0b1c15021ace86b543320333c198e068402622131512f652921aae86ac46af219900ccc0cd606830357c1ace06a206b3019a8098884c54302a18110baa204c0206a12c45f3c10a010ae71ca09bc3d3a0be404b221e70d5746af2199019ac0d06069b819a8098885544f4194c8857707d2101b415e80b5a8b4605a387fec246416800b5a870c438721b140d900720071f018c5405218ca0d90070e03911a1485af2319d0c420c463df705c443100646843f045682d6216700918906f444f015802b84355c0d087b4e1d4e8afa0fa3114529512012029b2319d0a34092f26510c6746f721be90d8a0d9603900387c0c8c859d0b5d09b70302278bd00041df91e1e846809d50b06423c268546a741ad53fc87ef60b40054e0b11182e1d4d1a0e18cf0fff0237023bd08e89fe50cb4212f03de816421a0c86844342a1990199e0669068b8347c0d2c06790fd3a14a508e889c7137f135b3fa50cf6433e21990199e0d06066701ab4feac1b641bae048c4291011384d7c1b2926fa171209889fd23b7f0c460b8904c449ae1f32823ca14a50d2886954697219900ccc0669067b01ac00ce406b6022b212110c0a887f17cf049a08ab04794fda848486b3a1ad50cc80ccf06ab81a1016ee897a09890479435b27ead0cd2091f24d7057a3a8104c44cc704be8254812a84c3435b919ac0ce608ad0aee3437051d09f306324362871e84db9fa2826f076082821f94823aa7e5419dc8678433ca1990199e066906ab81ad40d3c7a723e7c319e149e7d723f221db60a9a10663e0018ca3ea07e263f1c319e2e5013123f181f7e3cd90c36031207b50763c7d7011dc9f7846772747c89542add156c8a9702a601711150c10660d9006d9038701c8820f69cba0b5b08ee4677233bd0cf08679433201998199e066906ab81af81a9c06aa035801ae00d6a068505bba4e8c098884c542ea818093cb01d1a02c1275fc30ac1890f3644e8d0d7c926e39b106fc46fd21b140d900daf0387041ed0b5a859c264b1cd8498f233bd172c05ca3d5706c80389038f8f844319d0e208712436281b200e1806d90391041ed0b5a859c27491f00156d0d5746af2199019ac0cee0683019a811dc84c44467812f0206c10012b9a08663e350cc7034081af8081a93a30467811e1263c8cef433c219e50ccc0ccf0334835380d6006b5034281311119e7c6610ce10660802135c041f012c4097c85d503012790c5f3c11a008f0931e4677225988984259812ce040d44bd8b7785af27c003cf08632455b22add0bb805d00b8914b816bd0b5e4633a311c0c4405c446170646823ca1f081dae07e1073b84848467840d82f207fe82f20fbe8f4c848c822484558633229bc0a700f7e07d381f600fa085524f14a34dd0d3a869e43320333c0cd206be035a835e8cfcc17142e2413110978582e0cc80ccf0683033380d5a7b4e33a8341e12f479563d7084c444bd8131512ce2dde0ba005cd0c6505490b1105791d5f0a970b890c6646070303c314c1a391a3c866403330331c1a0e7ae20a3813e60ccc337a0c0a9e39035aa1035199e04b125df040d44b304c5823ca319909088a1707bf01f200f5c9ea8139f0c2f09e11e8c425e1619833303538583415e83aa4259c12cc409e188c0550162d0c664667278bd199e05fa3c950c2e05e70632826a04c88a37060582a1041982a48ab68633a36bd1b6c86c506cb01c301c8e05ad42d722d18868c7888f36c16740af041ee09888502022b2261d08aa88370c9b221fc25b4141426241555107c131616bc86c4436521b141b2c071e0713852e0318c2be8810c38f83cd885e60c630b77461f24ba8356411245fb41070107c0be7428804cd8f268c6685af21c481c7c05c44318a173031842d790a9205a002ad22ad90b5a85cd0386217110d8a1c42152c10660a82156a0c4c191a159e152218cc864a0647858284fb2149027d41680f18c765c3aa868523c8031fa112c86640cdd1e4b431a1e218f0a9e1e86bf8c7e8cd0a107022b418a118ae8501187f1d540b5d0c664647819282c241af91afe86640667834dc1ace06ad28dd0cc7466721990199e0d670ba186058eaa04998ec2415e83aa816b6198e8cce43320333c1ace0d7f3c470d37434ea1990199e06be035a84e8c3024484ced2c2ddd3ad41a4e1aaf0c66463f26a610cc80d570e5a82ddd18ae9128205b06be46bfa1990199e0d6706bb01ab422d418160aaa946b0aa91dd34f0421990f02434dc1ace1a9808151da586332355c3bea0555434ea1a79199e0669035a835e80c088c56462ba1950174e72d62590041c05bba11590ce28ce64667833580d3a0d6e02aa21750302411e519be0cee069b8777508aa8456423c21551093804290247104a823ca19b019be0cee034a0115908f08529426614c98338903586332669c33420c574302a1811191e0b8e3ad5066406678355c0d7c06b50ee20604822884d58633217e80bf20c7e48168b7784bd0b7789d0870c82d0936085af2319d0c140c160c610c67431001964098213620b240624162d04943a8f13600b590c674369243390d920652222105f50b8906c406d7900d8537814e02a9444a86b3c75a8302411e509a084ce421c098e8d19014d9293c86f9422601b24ea842fe84d7c1c31202c75ea0e408e474362836581b3e070c06db101c859387ed82f082ef85bbc1c810e448e47436281b201b2c0d9f06c7836d8ce84227c08b88d9f436281c80eb8412c05f3c4b4111de9a4b4467139e8386238790d8a06c906d781b48ce8411e5148e051d028f1d5a8633a191917f474d6168c0bfa0ae105f0194d0c664eb0031f90d7c8d7f43320333c1aec06ad0cd40c568633217e00ca80b774ea08c5684b3040d82700121108ca13a618cc8d57035f1c1c870f2753d0d92044d0369045c8386238790d8a06c903690117108ba889e26f704950ce4045d861b8c7e82002221808884df22234355e0e4087224723a1b140d900d9606cf8363c1b6c045c4ce3100e844f8319d08b885a006cfa1b490d8a06c9038101c801c9c0e1e02b8a40180c8c85ad42c28291865bc11e518cc8a1709c1121b08f3067a48af23358174e0d7b18ad0fff166d0c664677219e10cf486640667833581aae06b506bd86f2062b472b539ba87d80407816d418cc9cf40de0a26dc39e48c1f0e7a873dd39f80c7e46bf219980d0412fa18cc8655025f2315922341a060a529cb00d2d04e6263d09b70e78872e062bc319939bc1cb8062b213d413dc1ce2063f2547435f4695d0da0911446c701670088867d618cc86490294a4ce034b41870e5cc734c18ae8d7a433481a14e6ac11e5117c08bf08ed09b7202b05f2133d09b739990cee433d2199019ac1cb546bd9b488e61873183990842a263b1cc0034084be85d711218733a2838399425e839641cbf43321cbd8e5aa1870890c341880ac16b50b5c85a22a2f0c5646bd219a40d0a405618cc8d57035f1bb189afa1ad5199e0684202b061c377104794e432205c117e046007738723d136e1c9a0e45a6f6d18cc8d064342a19900cd20d57035f035e8e0e4679437b48986468321a110cc80ccf068f8355c0d6a1bc509f50c5746bd219a40d0a6f6e37b489864dcd83419242840c618cc9c62420503a1838e289b704c3234190d08868543320333c0cd20d57035f01ad41af40c57462b26f14cf7c15a45fb4319937b489b704c3234190d0a866403348345c1aae06be06bd01380373e19e518fd1c5e44db8261921e24d7e08f28c664dfa26ffc387885b204db826191a0c8d07434221a150cc806660667819a419ec0d17035f01ac00d2c06b506bd0138018ac99be0cf28121118fc851e032a014a50c04851017cf04794e150315d1aec8d7746bda19900ccc0cd60663833d81a2e0d1e033d0138009d099d742889ba286332307c0c221c1b42702345d0d18868d43320333c0cd20d7606bf81ab8373e31fa08f28c664e02031591aec8d7b43320335819ec0d57035f0361c0cf40b77463f217e037608a47028881398195e8484449b84768e00230dc16ee9bdd1aaf1bfe18cd1bfd37b71bde18fd0c66468321a150cc80669035f035e818ae9bbe18ad0c664ded226dc130c8d06434221a150cc80ccf033481af80d2c067906bd0315d18ac861c063f219240a5284f611df1bb9081b06be433203418136e261a18cc9bc104db826191a0c86844342a1990199e066906ab81af80d6a0d7a062ba3159378a0c7e432a030dc22d2180a18cc8c8f0307066a030143dbd141c3d7e0b221f82183e67be32e685a225ed101f49211a36823204788633219f119f48ccf066b01ab40d82114716ef0479462b235d91aee8d7b43320199819ac0cc7067b034780cf409cf42328233809089403081b0c57462b21844186e2dde0a3a061c081199f3833201998365a8d1e0288811944e7c10300954095604ab81cb00eb8078e04038203816cc05b60d94a123436e889b704c3234190d0a8664033486cb40cf20d7a077fa315d141c077e4cf286c8d09cc11e208f28c664633a6d18136e0986468321a110d0a86640667819a419ec06be0da381a580d6a0d7a0242231f918ae8c564653814780ca8060d0294a1809143e05f0029b237b91bde86c506c701c800e4a064642ce8ca68da3a28fc0cc80eff46bb0187062b4697c77d4319933ca1b4242931ab8823ca26dc130c8d064683a1a110d0a866403330333c0cd20cf6033a01a580cf20d7a0242214a518ae8936060f1167823ca33d81a3e185e090909b736491a130a6d0dde037a013844fdc6c68d85467d018cc8c7e4d8ea1954245c315a0a52869646679a3b8d871b1885f386028633267d018fc923c43320698c0efc8a0e077fa1474cf9c26190d0a866906bd1ab7877d26a9935741aee4d70a287c35ee0c56430e03bfd147e053646f721b141b5e06de0246211c40b44663608f28d76496821990123c0cf60d2f8121133d414da18cc8c7e435f235f90d8286640333033581aec0690067d0315d3528315a247a122e06332315d18ac86550294a1a5926220591066781e191e1e8678023c223bd15fe473a18cc9a89433201af818fc9a8e0294a1a591a5c8ccf033481af00d6c695218cc8cf6467d2199019ac0d6706bb01b0423d8181218cc9ab5432499ed862ba3078787c11e51e1e8c1e062ba35d90d788d7b496821990199e0cd60233033d80d2c067a34c31a904cf281df934c41a9b0d2e2287c0a2c0ef742672679c34542f981dee851634b91a1218cd0c66464b01924963411e5260804844c2f12ee8d3b06988d2e431990caa0cae062b244a0302411e518cc8cee034a0359c1aec08ef4294a181118ac8936027b01950d23437b90df486c506cb036bc1c3e4c9a18cc8c674d31048f10cc806be063f2329c34c6077e4517819190e408e474362836580e180db6082085ad8d170f0f82b91a0582422486c477c28dc147e19f31dff110a02462148821fc660e330216b634a2100209380cae336d0c56432a0604835f0c7e822e2117508984ca625a218120c0a9320099d047946bb24b410cc804652acd0c66463f21af91afc8664033301a501a4e0a3e0a530664066f845583420986822e211750800844d26530400422e265f0089810660a44044e029b265fc22e4184808d0675e18cc8bf6273f0529462b2195451f411e5130c8d06434221990199e066e067b019c4112c0484443f88a686d7a36d90d8a0d9603860391cd0a41998677c4e2c633c14643234359c1aec060546478c57839104dac83dc1b111b1e86c50364037b820f6892f0a6d09864633234190d08868543320333c0cd206be035a835e80c088605462ba31590ca845220db81262247a1afa18cc8d1f035f013e10c3831fa0d901b66245c315e0da206d9272d0dee424c90e7828b053683330341c4c34307c339699d518af0b5e4633a26bd135c852a0523013000c8c85c4459b937083330d07862ba13a91aee86661a3d040042188217c26c4100108b8845d4226011389bc4281c183e051209d106d249a105ae8200215e808b8845d42268110420cc11184d344e502d6c3199140e0511062ba31590a528c1f032a8c7e823ca319917cc0c7e435f21b050cc80cd60344833e80908887f051304cd834e855585d38b7786bb21af11af486640667819a4cc64359d0d6a8d6e43320333c19ac0cc7034e83398cc4c31f920b82dde18cc8d67435aa1990199e06be035e0449c63f410a022ac11444a3c331c0ce2069e0206a15510852115608b889af48380d9f82d6a14d91c3e8d960df506f9436486d286bd0c578221045d83622363d0d8a06c806cf81b6408ba888709190c6746c7a4bd90d9005a1036c81c8820f6936b0919072944df0e5f8a9589ef823ca31990a140f9e465f052986278535c2b1684dc0633264b10b7205ba06078182418ee063c03a303bb81e4c0f7a4280065390ae815d10fcb194a079fa63e109ba3d5a2ba207e542f2857b432640456422aa21fc326c86640683013110978040d4be72199508dc051c033301a4027cc11e5198e0cf60a2e840d866fa19c50cc80ccf066381a10a73c642c1d8e0f77077f81ee81cce07b607b781e00321a05040c88257440f7085e50c888525525fe087f022b2337d0ce2866406678355c0d7c0684319b058e0f730f2e4c7c213743d0c15d02ba21ee208f28c6642800638d142c0a17039a81d940f020f0607bf01f2031f885740ae887c28c7b83cbd31f084dd0f45171e080118ec022b221f82a7c152b04f7a574411bc07c24206a1794bd04337d0ce2866406678355c0d0814a80af6854f8262411e53186188d42048102808700439048381cb41d0c18cc022a2337d0ce28ce643320333c19ac0d57035f01a101adc13a3319505740ae88e778a540131528b886044262217200baa2dde08f28816040b822f8117e048203ae83b9c100c04744677233bd0cf08679433201998199e066906ab81af819fe0671034b01ad40d0a13a30c5186284295004c54302a172025b415d02ba23b5e18cc84564ae883b5d28be0605426602f980a52851d18fd06fc46fd237ed0d8a06c8036481c400e40070e071f94bd8c2e212a0095204aa04ab0255c0f12186c023ca61b41dee84c2468321a110d0a86640667819a419ec0d1f0338819e430bc0456424221234091c048c423c216301df484dd2215186a098505740ae88786823ca34191a0e86640333033d81a3e068a0c2f0121110fe0a262017046e028e09ef8b93a291c0a4a051d028e05f2d305a8a6f029c01e141f4e07d80c25219901a6e17420b00a1794553411e518cc8cf6068701af80908898e063f2123410fe0be602462267d1b5e86d946db21a290d8a06c806cb019980e18071e03890391c0ce014bd022b215d03e8460451e2c0fdf0ba3057440fc285e50af6854f82a5604c4468321a110cc80ccf06638345c0d640671035a81035137e045543022237809f4844905d38bf68bf6860342aa8153e2aad0479463322f580bd80f1f0bf82199019ec04844246821fc0918899f46d7a1b651b6c868a436281b201b2c0666038601c780e240e470338052f408ac85741f8f0d670a51a15d0ba3c11e518cc841a043f012c42fc2848d0242233d92fac866405eb13988200212311b5e86d9436281b201b4c06f006c78106511ac4ede19ec867c43320333c1a0c06ad0a5404c585f304ce8206a41292998331e2eaa178a0200211e52f20178d42ba02b9c2e8c16840ba0a10650834096e0bcf85e8911bc17a54332033d81aae04844a54012340988848c4342a36bd0db28669036281b200cf206f006ef011d109c408c709d90d060ba522f18262410352cee12d2198f0479427a012f0081a904a4663a19950cc80666066f833b819bc0474444b0123845345e1509e85aea106c11d22efe84bc04bd1788820025ce45af410012cda97201e9d0a6f03c2858bd0bca113b42c707d28ba8a1990198e0cf606ab85de10f0a5aea080084794a54013110d0886854667819a40ce206b5033c811590c0a887b02f805d6809088f1607a723cdd09ba053646f7237bd0d8a0d8e036201ba00832896e134f0479481a81238081a88de08e90400478f81ea52e3e1e7a19be0d06022b213090988883702e3033f81a0c04b609850f1f2e8905740ae887e18ae88fc786bf93a382ba16018ae8879a866fa19c90cc80669035f034b8274614a6095804ae020803bed2dac1df22e5811e608f2866c066f81a50114c8529448f8440848f812380a52914408e905d50c0904004b8023c581f4e0fdf07a725c481e6e84dd029b24c701bdc86c50362036bc0ddc041942462138812dc046a09d904004b6ba1068083286c446c7a1b290d8a06c806cb01c300e3c07220713852f40fc285e502ba15ed820022d792d9884ac025701e141e3e0410077da5b580ef896d74258821f82dcc94a846aba1ab50cc80ccf066f81a241a1e045644c702ff84cf413151a0c8d074332019981a1c0d57034502638133c900b42f90289816ee897a2b7f153e2a5f04dd029b24c701bde93b746c70369c0dd008d6424a04d18200258282d6e15a04b5d05b040832841a0a97a1ea509ba1e7a1b1e96844364017940db215bf4246848c8537814e02b4658be0978097a0b1985ab114de05380202016c82c0285e502ba16208200211e518cc966d42ba02b9c2cee1684020ca1068081a8cc74332a33390cd4866403330333c19ac0cdf068301a440d280d67066f035981afe0d5e0262a4e8c16ee852942e40180917ec8634028aa11e8123e0896114d06c446c7a1b290d8a06c806cb037b80e18071e03910389c0a6c94bd2c8b040042ef052a11abc8cd60335010350834041942c91562823ca596d29508d574356a35790cc80ccf066b0337c19dc067c033501159081a8836021f0493c23a410012c82040d420d010650d888d8f436521b140d900d9606f701c300e3c06d903910389c0a6c94bd0246212342c8607a5426e879a8a4aa16308744331d199c866a43320333c19ac0d0606b3835fc1abc04c549d182ddd0b9018162ba20fc742f2815d0b0cc3d1d0f3287d0426e814d91bdc86f8437d21b140d900d96038801c801c7c0e1f297b0aa6434e234f90ccc0cd6067f81a189894319916de0bd605eb830191ace86b546b721990199e0cd6066381a1019cc1040081b15db425e160785eb8c068200257a82c0016010a9f21068ae2457443e8417940ae815ed0a9f229bc0a700aa6469ba1a750cc80ccf035f019c40d2c06b509d1811590c0a84cc0a5304b1043f05144262c319916de0bd605eb857441f8e85e502ba030191ace86b543320333c198e0684294b0c664ae322f5817ae15d107e3a17940ae804c448788c06820022c9c2b9a15b008330b5e4365255891b2c0bce02f30389c2e2410012b6e041946c7a1b200db215b9091904794262254711a0c846e0332156682ce0164883dc10682a5e8a6f029c0568c0fa08b270a72a167009188daf436ca36d90d8a06c806cb01c300e3c0712072394bd82f2815d021842a9a08008479429b24c701bdc86c50362036bc0ddc041942462138808d4048d02762257c09848d064332033d8249e546a08009572029b24c701bdc8def437ca1b141b1c06c90362036bc0ddc06dc0369012312aec04194271011a826ec48da0e9a93b7424a045d825904ce8aad055b90e9a84de1df70400420ca363d0d9006d90391012310b24559619ec121218ce92f649d2907b83622363d25ec86c5036401c780e44138a20f70400420815578aaa04c482c9152d826221780a89c11e518cc8d064683a1a150cc8066603348331c19ec0d0e035f01a280cf2040d42422263818fc88de05f3011d1091c267e0978097a0206a331d0cd48664066b034181abc14a829e3153103a72137474f41378137c1e5a29fc14a829e114e542ce14b5868fa1a410cc80666068301ab02950131211bc046e0206a4129299c331e0cf223be198e8664228d04c4493f0345c1a3e09bf13df048c42d0936b83ad213787ab452a10d5886ae46af253f90ccc0669066b014740d2006ba0346819a8187c09bf0206a237827d41d6109bc1ea61d4c84de1e8f06ac4357235790ccc0669066b01a400d1a066a29d5074c426f0efa8394a1378398452a8262c13111a0c866406638345c1a3e040d44df823784f7c10350978131220f685ae436401c310e1a8dde03628363809c40daf036e04dd80918846a093114ab0246236bd1b6c86c506cb01c300e3c0e47298f0664023313528332021fca254446c342412382204215c206c1648a61c11e127321a16188e44ae18ce85ad42d081919185e06240c610b5e4593816b90b5a938a42f302f382e2418602e242cdc9cec100116bc8c674256012b412bc04ed44fda30bc9e341648a2ac12c85bbc17c85bbc1780a03c33581abc2dde098a84b1081b0c6645eb02f5c603c233c0a7c4e6e0a6c8dee437ca1b140d92137b0369045d8677244a4a2fc11e528fa8664066f8339c19dc0d3706b38449108ac855542aa210a40838104a424d0112808ea88ef4234a293c14f6060442ea104d823ca331c19ec0d57035f01211274614694338a339928b88ccf066b01a741adc055542aa21811171e05d416ef04794892211590890049a0206a1070106c0555489c047582f102efc5bbc11202424337d19cc8664066b01af81adc500a185e329a15dc50ee0cc833da08941156224a11d20d08911b08ad0d074333068a8262231f92428341a19be115a16bc8c6743110311c0c8c85c4439121b2038941b141bcc50f20afc16220b4016220de8062413f713b3020022d79280c853a053b029dc0b7c05c00a148167020f685ae436401c351c7c0d8e0a0993938a13a505871f4319d281486c503900504c0c8c86220318a50650ab48dfa436401c380b4216b60bfc05e8471721e910d9004dd219f05fe0617816740c64907b4364037e81c5c055a0bd10dee029b213743d242f185bbc4fcd0c44059c2803046d11df13a30c0b0b5e483da16b90d90070c4389038f80d8a06304318a39380c3005c442d0910d8633a4f5827c6107b42d724f490d90070c4386a18601c7c06c506c7041400e40072526270b5e4633a16740c8c8720439121b140d9006f0038f01c480b888618278b0b5e42de016709e941b203914319d20f685ae436401c3120f086c5061781c8032341c880c8c870e264706220c8d040045af2319d0b3a04950278212e40b9c0419462fa363d0c4406c803910646820022d790958095e09d9040045af212b0095a095e0312027ed1bcc86f4436281b200de0107b424a84ec82ce90de8847848c86332197482341b140e042b7a2642180a08da103621cc319e0b4015ba0aaa913808f106690cf3068909a10546081b048c4227045c89a106d282ff037fc0e304dfa08ba9254158f04de09b5045c8932123b888785ad8633a18c90c628c9f032d06468248848483320333c0d7c06b5063f22f98302c2fb856343658713c4d9420cc10010d880daf020ca1104246410010d8c06f1020ca1090108e13b20c3205f4194d06d906df843d02464167432341138147e048c45170536844f8f4783622363d0d8a06c806cf9010859b8646863322f5817ae180a09681316199e1a1218ac8c574477a11e124de4cca25a0315e0a9417120cc80cee08f1059102a482c5d0e1087094362836380e180721206904004423010650d8886c50366043583648e1e894088ef87ff81ad51adc8ccf066b01a741a8e4c920b384452199e067811df061d11bf06bc466781a58294c49b4206c10010e408722436281b201b3e0d8f022ea221820cc16b920ac191a0b5a85a209190aa70aeb0b460b5b06c50e410be618fd10290d15084f081b128a08f1128a11df06f04378a1b141b1c0daf0390037bc2072490609341212194c191a096c13160d2a869643330333c0d70067826050ccf06a3057586332325c0a24058008d3091e0a530cee06b7811e108cc04650c2d0479435aa35b9199e0cd6033c0339808f0848e08ad06c446c7a1b140d90070c03911034866781a10262c319918fc8c3f46bf2199835d43ffc0fdc85780fc30fff03f722be83f0c3ffc0af405791f8d0fff073ba2be83a0c117124d01c0a0aaa90f70c0b0ce706bb045b062bc3ffc08d2859a0289064c833212a183320d6786bda33580cf411e222bc11e2083c041c023c2448822b41724171e0c5748940605823ca31992276912e42aaa126808720d37434e21a750d3c866403330333c0cd20d260336819c40d2c06b5033c835e808ac86044302a11e118ac848e032a020d8088084cc0294a285809ec28fa1a0c131216ee8d5746af2199019ac0cee033504a0d080249f60800907b43640363c08328886022ea367d0da486c5036481c801c3c41e60cf28669034284c5822e21175113c45a21b1e1066081a841e08f10679433481a142624199068342ddd1aae86ac43320199819dc0d2f06bb01ae80a808c56462ba2bfc11dc88de187f066419dd08cf0467061686970529863f2494c35f41b146cfc1919166e05a00b59044402ce012610acc86dd436487018633a36bd1b6c86c506cb01c901c8e1006032322cdc653442e0368419901a6e2a9e246c1232123c121208dc12120800923b43628367c08ba845c444302278089a048c420ca1b650d90363e200c14da1a7c8cd6034304c58332034184c3436bc0dbc048c45a3822784a3c167024c41a291a2c8666066781a700d320540154f0d7a433481a144c343199198e8cce43320333c1aec121846bf914b83320cc7890e22e9c18ac8d7b466b019e8477c4578477c24d8294c103508da12121ace0d76030122e9c62b4199035f431991ace86b543320333c0d7c06bc063f230dc62b431990c1c0b8e02e4817280c2211f508f4a47a8081a88560553a34dd0d3a869e43320333c0cd206be035a835e88f6c3199198e8cce43320333c1ace0d7606bf8180918ac865418fd040123b70c6648a3219900d7c0c7e4477a19e10cf48ccf066b01ad41af60602432a0c568633246e0238a11ce4332034dc1ace0d7602aaa2a9d0c048c56457311a5823ca33d80d340484449b014a50d2c8ccf034e916686332119008f08cee433c21990199e06be034b01ad418fc852946570602823ca46c1123c091f023c220fd19de866619af0c6648cb818090c0a8ae608d0219901a6e0d760553a31590ca80548463f234d90ccc35fa18cc869a035902fd90ca80548062b22a9d226e35ea1ace86b4435aa19900ccc0ccf068701a280d24067804c70145508f08836133d0479463322ddd1aae86ad46af21990199e0cd6067701a501a5e0d3706b7835d80cf8066a062ba23bd08f091630242224d808da05294206a192409cc08cf0c2d061003088469862ba2e385bbc1110246411a423b41555154e8ae60a9104640233010350a800856154f0c664677219e10cf486640667833580d7c06b506bd914c8633233d919f48664066b0359c1aec06c103012315918ae8c3706478c7e83070c7e867708ef866786ad833c2333c34b42d7920a68bf7224d0b5e45cf913482f2817907e7415d011de8555433ca19a434f42ddd0c20315e0ba0329a17f4057145878cb783320331c206c15d02248911c0aab097f09fd0b7743320d57887806bc860f0c5782ee0cb78667867882ba0455822aa446c33c43159223c13160cd21a160d0a86691af5069d4667867183320d7683320d1f8633a17f882a417d865341a1026241b49219c86c9059b838782d7416b9166e437a16bc85d902ec0cb78633a36bd1b6c86c506cb037b80e180e47029b216b90b5a8b37212f0946084b214d9166e06fa42d72365870fc1ad5199e1a76085a0b47128f04c54302a1a11199e1ad6216e07204723a1b141b2c0d9f06db106d82ce107b8814048c8246236bd1b6c86c506cb01c301c8e05ad45a30646822287a08633a1b640df0070e0391041ed091885ad44a3016900a6c86520c8d06c8037c05368633a367d0da486c50364836bc0e400e1e0246219190b4816b60aa884c4469f233583434100116bc853a053b816700b5c9062158f0d8e1bff04004663014c0200c8fbf039021c890b3806c503640367c1b6e0d8f022ea22dd0930842c021084198633a421c0b5c85ad459b8425809188daf46db21b141b2c0dee0723814d9196c191a18ce85a404a3019190a6c872043628dee859b8169032341b440db2070e045ba1231094416b60e188e1e470fa1b140d920d9606d781b480df4048c445ba128429b41c380e4410060b5d0b5e4389038f80b88863042ec8632826b2373d0d8a1baa0da206d9080708b7823ca14a5126c11d20e1886c50e1106c5036f0947823ca10e00872229e209037fe18cc8c7e435f219901abe2f9e0d5a8ccf1aff0b1f0ef50535080322d5d0e4086c50e190c9e17dd0b4605fb85718647064685af22e5c173c18ca16ee8548481586ac8802847982a40aa686c7070d83620419832f0c7e823ca3ffc1f1c07ee09090b4709190456441b84c582d005ad82d6a16b9168e059c091904a504a7048c823ca40cc633410f822b440182d6c31dc0c78121208f28c6642408120863f419780be218160ccc34da14fc15560ccc1ad20d8a36be16ee840d46af23358335419901aec315a0e441006036881b640e1c045d422e216b50b5c84a20497048c836286c4828281790262c26d80a20098e099b06d9022e2227824641231112e1066136c13360b2807c603f803f9c2002319e081a848446672333c33e419800cc4191a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19151 23246 == neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19151 23246 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106 ||| neg 107)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b23 : f 23 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b76 : f 76 = false) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 46, 65, 76, 86, 99, 113, 152, 155, 168, 193, 205, 207, 212, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b23 b32 b38 b43 b49 b56 b76 b77 b84 b96 b102 b103 b106 b107
