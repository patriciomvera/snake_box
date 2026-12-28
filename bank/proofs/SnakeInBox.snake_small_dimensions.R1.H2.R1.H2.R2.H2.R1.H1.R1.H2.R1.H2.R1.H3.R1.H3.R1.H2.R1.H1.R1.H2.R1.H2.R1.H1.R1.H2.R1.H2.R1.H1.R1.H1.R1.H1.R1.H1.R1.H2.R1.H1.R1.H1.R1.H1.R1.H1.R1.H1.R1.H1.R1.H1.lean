import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 738238467)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 80999653353768227677749252))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503))) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))))) (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 86321931657349) (leaf 117108525703317))) (.fork (leaf 117108257235077) (.fork (leaf 117108525670533) (leaf 122108149311589196837830788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))))) (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (leaf 18143619751945) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565))) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 33537051025421)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149)))) (.fork (.fork (leaf 128105521160359) (.fork (leaf 101716168319113) (leaf 128105521160357))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130303739125901)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253)))) (.fork (.fork (leaf 64324987412517) (.fork (leaf 64324987412501) (leaf 64325524299813))) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 1499191)))) (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 119311039013063) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 59928551710733) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))) (.fork (leaf 114912724033677) (.fork (leaf 130306960662733) (leaf 130306960629957))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 52232238784527) (leaf 52232104534087))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 119311307415701) (leaf 134704738771093))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))))) (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 52232775720983) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653068499)) (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726983244)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699579551))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141302345490641) (leaf 123709890961617)) (.fork (leaf 141302345474257) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 62129722662989)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385)))) (.fork (.fork (leaf 62129722695729) (.fork (leaf 62129722499121) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 136905641205973)))) (.fork (.fork (leaf 139104664461525) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 66528440295513)) (.fork (leaf 66528440164409) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833451)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))))) (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 68727732084829) (.fork (leaf 141304224768237) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)))) (.fork (.fork (leaf 141304358985967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4309263) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4342047) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4325687) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4211027)))) (.fork (.fork (leaf 4243795) (leaf 4325715)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4276583) (leaf 4309351)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4325759) (leaf 4358527))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4424145) (leaf 4456913)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4506065) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201030680)))))) (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996)))))) (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17971100831cc3cba17729fe4c8c8417752fc98fe48a2c416c616e914f08556a679317450568859c43b760bbb0bed820ec3ef609fb1064826a27d930a090f144bb2614760c3a9b64c7bc43c5126c9840087cf47e920859062c8f326719216ce9664c796c3e1624c984d58db0271930a951464c7c147c6209aa9064c25743ed13f49840087f24401231490ac8876443dae1db710388b52678a2175b0f858e52613560a9506424c526689226491c788b92664623c509b24cc9442e1526498f9e85b8c191e17d3154885d6c3e16170a9a24c7cf45d122f891c7885b8c191e3d890be94be2610021fc90f9e876f46312097111c4cd34415913d898bad82b6c3e16158b0b6582b2c7d1131899528885447d1336510b644ba2610021fc90f9e855c4781238f1065e8ac243e16174b0fb585bac2eb60bd30bc18a9442e1a36510f64877043f692b098b8585b2c2db6365110a887b2478a21fc90fad8336c19161e8b0475857ac55a21e290f74827a4441317130b794f0263e7a16e316584d0263dd208d49204c2d8c7013155b0b458236c78a120098fe487cf41a4617230b5b82c3c157a0c1f05b18796c12b6155b0f858322c2d16170b0b65826ac11d608cb04f58aa446ca216c90f648ab443c521ee91278c5ba4190938f1903887b5c16ee23711fb8c304c59612f7184c0858242de21e289db8c5c2c3e1633718f2d82d8a46e31fc90f9e879f42d36099b0ecd87c2c2d16158b0ba5855ac3ed616eb0bad8272c131617d31b288aa442d921ec91568878a43dd225d09038ce74469a23c911dd84dec6152a2db093d8cdc443e793bb1840087f244e6215910ec88aac25b631f3d0642826ac2b561f0b06458796c2eb61e9b1f884dac615a21dbb0b384eac619a209a89558c7cf46e621e7d12588b2c6646217d29a58c7c4c2de524b18f9e8200c51630a9505b1832147e631e5b1798c7c2c135537319f1885a6a4e6308010fe48b0c412e21571068082b24199215e10b2a8c8c417a62e311f18c7c2c52a12e318495832ac135608930b9c8fe02646308db0b458556c62a12c31840087f243e7a3651154885b243d9233d10f8585a6c3cfa3751126887cf267a3156b0bad89e442fa60c9512e8c2f1411a939d18f9e85b2c13961f0b0b458796c2eb6099b1f884eb462dd234c09568c20042de209810fda826842e1934d190a88b14249a317d304018580c16c6155b0b45827ac63213751846d8336c2d161e8b05b5857ac6f221e290604826043b82319094a8c796c62a31e2d0471485461596158b056d8f1426ca31fc9058c824643c512a518b658c9463e16175b1e28c5c4c17a52c518f9e85d2c47c21f3d056589c442b160803056d85f4a6f233a910fe449e463e7a174b0ab585bac2eb617d310c885a2c13361e7d0b018c6463c5a088c90c8c7f2413961e29058c87b247523086913084aa46100217610b708260279231f3d0b858262c3e16158b0f2d85d6c3b363f118be9879f46e23080305b149c461196168b0aad82d8a66230ad9068a48c46117a0c831c884b44610021561047082602722316830bb94a44616f21d850afc87be27c2309d9068a4b846174609d90f0249846152a08d49d08c22f415f2094305bc488462d361e7c9e08c26b43f592c11845e8df8417fa0ab905bc833e415b20a4317f0c7be4170937e1845e82dd43db216cd068182be247c31e7d0f8585a6a5bc33c61046d4d78619261e7c92f0c31742f1a0acc94f0c33242d1608ca90f0c7a2c11553ee18f8585d6a5dc3175b0f85829aa4dc30a330f318e70255c317a30bb94cb863f763aa10f1d8797469c308e70b9e4938619f609a89c70c2fa43f6128e18bd085cc261c30a3b0ebd48386117a1643052187fca6ec30ba1053849d8614661f7b0b7d85f6c2a760ac705b385e5c3c6a173d059e879747a412161850c8b4843c6a1e5d0ae385cf42a760ce69930c556c2d1609ea9e30c5a2c2ab52c619dc0826a268c31ddf0568879ba70c30a33067d87b1c3ece1d971d10826a4167a0a190aee878d447430b7306394f68611de0ad1063f4d68611a20cd10ab74e686414216710edd87eec2fb61e3b0fbd8239c6c413aa18519876ec3f7617db0f1d87dec132e08e704d4831cc2bba0b3c9050c768457813f218f85832ac135634c09390c28ec2f753b2185ca831ca5643173d11e082b324643083b06534f4862fe60c729690c28cc2bba0a190639878d4132e21218bed82b1a7c430a3b0fb34b8862bba0c729b10c26a418320b3c9d10c7d9c3b2e3221910085cf2444317db05c34f086117a1659066b825dc3f9e1f2f0ac787d1411222e8105bc89f06147617069de0c7f84578309110ba04cf063d6a154c91e0ce304194d3dc18645856ac3e0935c184cb897062fb60b669ce0c79cc10c529c1866c87f1263830a950b7948706117a0d030441830ca6d830a950f8249b062d123ac18bca85862558308011a0087f22458308010eb0881025983083b04c34d3062df20c849260c2f6418f138c1841d85d9a518320c10b854c3062d9620c18f858796c68812f418fe487ffc2abe1e289da0c27e412092b41854c82664135123418fbd833ec2fb60a3b064b87b9c5283224106194c5062e3216510b584f90612f61d7b0bed828ec132e1f671920c880416792241845e8308c2f860bfc9a20c302c11c5244185e485f241312304185f885d0240830ce104c04fe062df21f0497c0c59c413521dbb1dc0c5f6c3ef52b818f3e826043b36158b04c54b6063f860cf89ac0c5f6c14760bdb0ebd8c6062e82098905e44fa063d461e7c9740c765c440238809340c75ec2e0e3c810be48288416f13c81861d875ec2e821e8905e44e2062f760cfb0fb3882062ce20a711780c2cf42e7a0c1905b4826a2560317db05ed4cc063aca1dc3053c4f406142a0a65046a4d4061a0e1f070bed878ec3ef60b7b04d482a24179136018b2285c124c030a9505424e8062d7217409500c26a43c6217409100c900414653c018bd885a141409340194008260248031e0b0685831ca50030a8b0b458272c3c51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa270f138249c2fb60a3b0f1d82b9c132e1f670b4b8bd92762b0a090f8a83292662b162f0b11822f42cb21e590b17823e4153a3115868385c1c3e0e17db051d878ec132e1f671d1085a5c79c93c158f9e82e0c167134158400826041672088b180ac322c1a5520158ad4826a27fcb21e1053c4bf96117a093b1672854ec10460bc304f382ff27bcb1f6104c04b7961002098105f08e7962e161f0b05c54c7962d961e2890f2c2f6c187617db051d825ec19f63a210be488b962ad209a89e72ceb1416792ce585ed830ec65d217db051d8325c3b2e3ac51d104bd96117a0a9d0b9e82cf4758a336585e18208c17f93d65863c820043e7a17d91260879f4448a098090b2c7f242d36099b0f8585a2c2e9609cb14324c9963c6a0ac704e385f6c3c7630c50fdd859c250cb1e291b28858242d913fa585a28333a5f4b08ab1bd2c84942d9127a585a2825ba774b1f3d04e185b0c3cf923a58ee8878a27b4b154b0ac582d6c614925a5845e859643cb20b7898d2c7f44156121a58aae8aa927d4b26690b654ba9618e60bfd0ecb828ec3dcd2aa58bee854f2654b0a3305ed830ec2fb60a3b0fcb8765c79b128a598128e882614b0c0b06714829614761d969f92c7a74153a164e9b92c7d143c6927259da287da2764b0a3304d4830642bba1fb106398797413a1252584da82602724b1f0b0b6d4a4962fb60d069892c3024130121258f458332a7c4b08b90ec24b896153a38249b12c5bd413012625853182e12744b09a90698829c2644b1e23067c488966f0a1fba9e12c59c47f920acc9a12c5f743a792425866882b32704b2e810f468c09614761e269012c28746d8a16e10bb08aa446c922b5895e2c2b8416c22b591b24826025b8b0ac704e38571c2fb61e3b0a9d87dec3f760ce710404db167d0a15ee9362c7b7418e53ac58519830cc106609730af9831ca598b168b046d82f4a498b17c91c62cc3845d0128c58a9d8279a618b0bdb0fbd8fd162e820b5104d44dd163c6a159506394ed162aba0c7295a2c5dc43ee215c90fa28b5163af60a3b0bdd859c2728b1fc90b8c834643c51214584728f0827c8b097b0bed8591a6c8b3e4105e44991610023f2906424a9163e7a0d2305b1489163eb20a789e22c28ec11752c45853c85a2c3e5524459d0882ff2708b165d04d44a11615f23a11051182ff27f0b171d0f3a87a326f0b1e3b047349e16132a17890b0c4ae1612ba32e099c2c58b42b45238584f8826027b0b09970ecb85f6c14761dbb061d859c4430b1f510ba04fa1610021fc91b7c85954123225f91782832042b221d910b5b8d9a43e16175b17344c2162e7a35c106394fc163f860bfc9782cd9442d961ecb04e58572c3e160c8b0b4587a2c2e96172b0f2d85d6c16960d2b0ad58266c3d560bd30be989ec410021f3d05b18348c2e2608930f89879f42e020889056485be43e0a17390be2829e257f30b3d19fcc2774135123f984d4831cc2df6153b0bcb497e610021f3d042c831642eae36511ee087b2a6df308010f9e8f3e42c020b010bde8b8e279f31f3d1e3c8c5e46af228790b9182af42b7a0b631a5c8796c2ab61f0b0b458232c2d921ec90b788e2e26af3080106008240448122e3898bcc20043f921f3d06918a1e42b221d910600824045a922e389e3cc20043e7a1e010b8082ef451b1287984008d3442d921ec914dc85bc4543234b91b24826043d420ca1148c87c2c1356362904424a6e66d722eb90b7c8cae419552eb997148eae26d732ab9125c8eae62ad62610955cce2e465731f0b0bad82f142fa52cb98650826026973273915ac492e63e1638b98fe485b2c13561e29064a893c25e7308010b408d1a24e730801058085c043c6608010f9e879f469a21e9b0b648322c3d420ca10ad5898025c7308010f9e8a36410b20c590bab8c0e459b21fc9042a821a43d9232d90ba54c0e63f9239d90be985d6c15b61f0b0ac585b2c13560acb0f1485b24192a16e90b824e7663f922ad90f6485d2c3e1616cb04d5878a4192a1f04956cc2f1459b132d98f85826ac3e093cd98bb9831ca59b30a95046a87c145e62156a946cc20043f923b590640856443b2216b71bd84ed6672b22b59840087cf41302170b1e4887c2c1a4633709cacc58fc49323259054a8d964182a08d49b2cc2dac2d1608cb188c4a9662c5a15de992cc2a5473323a690f6482f4c2e9608cb06658224c3e16168b0f45824ac195609ab05b5822ac11aa16f90f8285ce43b8a0a789cccc86643e16156b12e8486663f9216cb0655826ac3c521fc905e28235416d6168b04658eb442d9124998fe485f4c2eb608db056d8e9a43e16168b0ac585b2c195609ab05b582b2c2d9237910f148325475a129198ba58c4663de21ec8908cc21d418ba30e8970cc22346c3309eb0b458556c68812a198f9e832f4157a16bd0f5e826f468d22c511e4885b243d9229e9040087f24120226e90434897a42fa608db0b4582dac6f2125e98f9e8200c5e5129e9840087f2443d309810ac8876446f6136e9866285e924dd308010480830244ad132e985ed830ec2fb60a3b05b38765c648138e985d38219c782130e98b36892a42f4e3b8115a04dda62fa609030fad8322c2f3533698fff878dc155a0cb696b4c7cf41006352892b4c7f2473a21e2894b4c223464c20ce290b4c322c3fd53e69860985f4a5cd33c5116d84d9a613560c849334c7c2c3cb53a698bad82b6c3e16158b0b6582b2c5f513469840087f24150209710ab882c3c191e238897d4cd9443d9137a98f9e8580c180617d319d4cb78419c523a98fb587ed27b530bd3062185d6c3e161f9a9cd4c31743c3a31a99d10828ec187617410fa8859c43b761fbb0bed878ec132e08e719104d2a61076167a9254ce8842cda28a9851d8219a61531f0b0ba5482a64f8217ba9f94c2a843e092f29854a82d8c3cb61d5b0f8587a2c2d96176b1b28823526a5317d30b7c85d6c3e160caa9894c26a43c6a21210fbd4b8a63e163629865585be24c530c730f2e8a8a62f1a0ccc9914c28cc3ef616fb0bed854ec3f2e) (ReplayFast.packedGroup 6 0x39fd1afecd9444bfb32f50b654e7f6199e1e15197a887f63f920a330b6587dcc18e617970a9d85bec45fb09a90474878a43de21fc506358322c3ad61f5b1fda4fdf665ea16cb0fb98def43f920a33056385b1c2b8e17db041d854ec3ef61da704cb821ec3f4e0ce704d4831cc11d20a5d0f14854f43de209dd14c6826b43fc60c6d0fd6858843fe13fbd8fb98cef46f7b1e3513dec2c543d2a362d04e74cef614660ac70ae385f6c2a7609970673831cc637b0a5d0b9e486f64ec209a90eca885846da926bd9b2882d242d96350d0fe248af66dea16ce9e5ecaa745dba0c3d139e85b3c43ea3651166c821542e3a28c9051749cf66fba263d0bed8211c2c8e0ae704cb884f43c6a1ec7051d85c1c46b9213d85198333c5c7b1e151b1ec7dcc18e5263d8edd8341c158e1e350667878741a5e29cd04e7822e416f2385d0402826a41a6217b09beec28cc162a0cd50eca82e543d2a09a904e787dec2df617db0a9d87e5c2f2e352d06394bb764cba354d051d830ec2e0e0c4704a387b9c46ba1d9504d487dec2fb61dbb0538859c41262158513ca85d0276bb0a710b38824c44309235d845e833143c3a0d2f14e68273c11720b79067c82e945cbb1f031b2ec590c17f9265d8b6785c7471920a2e992ec32e43b09225d8fe485d6c74d21f0b0f788c79270bb08bd0fbd823ec19f617db041d828ec1a0e17870f238311c3dce0b79066285b642bf20ba505fe8550c1709219d934e822f27d3b178b0f95821e417c1269d8b8387b9c50892a9d8b8e8bfd2653b0a71152a8f27612621740964ec76541a621e35196a829c2513b1ff306394c2765fda089111268c074148a16450b678333c583a09a91dda876541a62291d044e82f22523b0a3304bd875ec2fb60a3b05fd8265c3d8e16190f1a85774783b1e1506394b0763ef617db04bd822744d9a0bc8980ecfe94403b228d044e8f0b25fdb092918f688804132e1d970bed828ec12f60c3b14f6897b616220c110ba04a7b6113a374c98f6cfe947dd921ed8696828ba7ddb32ed0b67859141122228c9d76c765c55db3b451d104cbb652da0891044e8fcb41792097b0abd875ec2fb6083b051d82f6c130e17bb06678585411a217b10f1a87a1412620a051cb6c2b642e81296d840488d341122226c9f36c2f6c187617db051d82b1c7442326d8bb4878d244db089d1a364f1b613f61f689636c5854199d346d9f968a1b4145a28cc9436cb6b414aa0ccf0b0a878d43d2a09cf0652829ac675b1f0b11d6c5d6c7b5b089305e94b6b61466332d0f1a825a42ed209150b0a85f2412f61d7b0bed828ec14f60c8705c38265c3ece1ef906398e8b42a7a0bf31f1a829227e5b0ac70f6385f6c14760bdb0ebd8dd32665b0b150f4a8273c65ea362c9a96cd8b43e161e5b0bad8338c2fa63e2d8b5187f8c2ee5362d85358224c15493a2d851985da4122a26c50a9e4f0b62aca26cd05e4825ec2fb61f7b05fd8211c2c8e171704d4833143b2a2dcd0697827747b9b0d310b0c4b7363cda29cd04e787dcc6c6929cd8b498ff542eb61f0b053582254154926cd840488d34576a09a90fbd833ec2fb60a3b04bd830ec4f1928cd906688934669920cd849488794718a374d85e485f24469a15f10ba04cd362aca214c91a6c7a2450993d4d85ca878d25a9b0ad905bc4d5362f760cfb1d124e5361a6209a894a6c2b1c11d22c6090a6ce18414760c3b0ebd82f242f920bf11c2685d02449b22010bcb854ec2df62a7504d44e13613123f8c9426c273c13121e651fc6c34bc10121e891eda49e362e823b8d85f885f22571b08131c06886342fa53d8d867a834346b1b09eb12c6c5a2c2ab608e294c6c5f4c144a218d8fad8322c18d52e8d863085e841089268d8538859c412620d311fa248a362d9e36f5051689434440209970ecb85f6c14761dbb04bd830ec7fea3b0d85e485f24661b0a710b3885e843f8217409a86c7c2c10d5250d9006823a47fea240d04d48e1843ef608fb051d85f6c10761d7b0edd826ec1792340d9470829c2481b1df112624e0362aca0813050a82092401b37f51ffac5a745feb1e2d05174dfd63f9221f50f14856a470c20a3b0ebd85f2415e236c104d587c2c10d626f490fac7b2c191615ab1b604dbd6599208e2937ac5594182a1fc4957ac2b442ce132f58f8588bd63cb608e29e7ac7eec6f0a173c9a7ac7f24440217970a9d85bec135215a91860878a4192a0a310b828fcc411c523758fe48796c2ab61d5b0f8585a2c3d1616cb04d58236c2ed61f050f14859547f692a7591008265c3b2e17db051d825ec1876089d143ac2f2460eb17c906448c1027f6b1565060a8ded617a60cf3046a4eed610122bb58b4482a241a5e3db584e78ff542d262ee10f524e6d6146617e90bca82f2412f61d7b0bed828ec132e1f67195ac31cc14ba153c9e5ac20042eb608db066d87c2c2d161e8b111a482d610021e5b0aad82d6c3e16168b0ac585c2c2d9609eb0aa5890d26a6b0cd90b12494d619720cf89c9ac34842e8129358ba083224166216189f1ac22e417092e35855c82ff26c6b08bd054485e943b4a1f430aa9488d62e1616cb04a5857ac486b098111608e5143e1a16a105584ff563cca169305e94df5647aa08ee93eac88843b753bd58fa887b347f92167091eaca9542ea20bbb1660824124bab178d0f664e75670c20a3b0ebd82f243fd217e91b6ac2cf43c6a3ad58673854ec2b8d32d584e3878ec3f753cd58eb9831ca59ab16930bb64d356117a1d8d106a8a3561a060bfc986ac7fa4167920d5845e87a343c861d8c9baac7f242eb61f0b0b65832ac13561e290b7c85f441909255585ed830ec2fb60a3b04bd82d9c19f617c9117285cf274ab0a830fd14a9562ea21670992ac5f2461c23a209e2ac28cc3ef608fb0bed820ec158e0b670463878d4167a17f30fca49e5610420b789dcac2f6c187617db051d876ec19f616710468826a2732b0a33061d8cba414761edd067d8765c74423b4504d44aa56578a0800994ac20043dc23de49e4ac5d1415ad2c9591d282602692b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22d30fbb4b66e2e5608ab0f8587a2c2d360cdb1ce94866e10021fc918d583204132215910ec882e443eae0c370b5b8300412020c2911d58d6ac5b5616330f9e8224c45a6089505e985d6c3eb608db066d82b6c3e160c8b0b4587a2c2b1609ab0535833ac1036169b0b6d831ac11d61feb054d8596c16d6155b0fc5857ac1596360104d287b5c1a120b3710f58255416aa1e490b128304c3cfa3da90b798273411c521eb8f9e8a1ac6cd60cbd15b582354158a1ec9056b825847ed61ea30a9b8787418ba0cad1805483ae444a3e0a9fb5cdda419c6090d05f082cb417692b6b8f2a858941292296b0eb18dda43c5a162d05da4a5ae3e7a1563060185f34111a1df49b35c7cf43ffe1e7d1ed485bcc15ea09cd0eb18568c10ba17b504a64a1ae3e7a0c130ae285b143cfa1ec9046a825147b520af505f048eae2eca15d69ed5c97043ef52dab8f22821e26b5708ab0f458336c7b5929ab92058200263571fb90bb28c82c3c661fc913458d9444e5616c50562830542fa61e290bad82b6c3e16158b05d582b2c118a0a09066449cae10021fc90f9e87dcc2c66378b04498a62c112a0bd30f8587d6c11b60cdb0b85829ac2d3616db064585a2c3d1609a505e5831ac3fd60a9b05b587e2c2bd608090504878241a1208d50f14889742c8a09450ad487bc412c216250ff18304c519609350a9a874d4185e1e0105ef827bc2cde0be10f0e83434145a360b1f054a32e10021f3d0fff8260455221e7d0b60823043b0616690b798f6a42f3a1f9d046e823d4139a1dcd0aa685a8c654a244b065f85fbc3ade17df059782ab42e3a360b194e4912e3c3a153d05b385f6c18ce17170ea982fb26f170b1f04628ee2e17561fab0f8587a2c2eb6159b1ce94d62e146609970b2b8a2725317174b0bad85f4c17a615c50b92833224d1716cb04e587c2c2d16175b0bd582f4c6917089304624922e199208cb0b4582dac2ab608d50eb185914145a0c1f0fb78787462163bc1194e8d42e3f76360b0f1d8597469c1310b9cca8277465d13e0b9c408bb246539360b8fdd8ea843c760a5d1a704c82e4f660b55052a879543c662bf29205c5bc42cd208c10f644c02e7102173d051d8239c18761e3b0fdd8ca7257e708010fe488b4c163e3d73047985c4c41e639d30b4d87a6c13361d9b0f858322c2d16158b0ba5821ac105609cb04c587f143de209f11ee9878a241e71f3d0bad87d6c3e160c8b0b4d831ac3cfa0c1304124f5ce10021fc90f9e82f4c2eb61f5b056d87c2c1916158b0b8585b2c2d361f9b063582b2c104a1fc5060987bc413e21e7d0f148260418120c43045085b224f671fc91e69858cc45a60b1f176987c2c2e1616cb0fe585a6c3f3616db1b288e74c3eb608db056d8322c2d16158b063582dac2ab60acb12198dccc3f8a08d50f7885a543c5137338fe482154182a1e290437823a44a660cc904f485bca4a6708010f9e82bc413e20981060485b2412c22a91045087c7c155a33c905b18310c7d02089e9219c20043f921f3d0679823cc2e2608d50f3e8305418261e2914c6827c47ba70981060485b2416421de89ce9c7cf42fa60bd306098fb4e2e261e7c9769c296c3cb6175b0be98304c65a7235305b148b4e112a3ea29e69ca9142d3e1e5b04ad87c2c19163b630635830543de21fc49ba9c7cf4185e15cf060982a4c3cf9235399c28238a7aa708010f9e85e6410b20c59052c85d5c14ee082f055785804160209bd1eb1856a448a6176504e78ceb476c5245395c68a14a70a7155d0bb94a14e2cba201317c98b1b459252f938fe485b3c7d0a21f512648d38c6ca21e290f85821542e960a5b0f2d85d6c2fa60bc5066485ba42e0a1dab1a208bf242d1637c30ad14b24e117a0a331971878d4158e16c70f6385f6c10760a3b04238591c15ce0997042b85c1c198a1f7306398c38c3e1616cb1db18d944139e08b918d1876941626080905e982b6c2b160acb0b648258416f22e5d067c4804e2c8a16cf06678585411a21f731ef187a5479c627bc9ef1c78d46b4616c704e3828ec10761e3b061d827ec3f763bc11371c7da42f6217f11e4e4cb8e71c61e951e71c7c2c475a09ce9a71c87d46ca22cd89c71c9ef4499216ce9871c796c2eb617d30ff185dcc2d460b629db1c7f242d960a6b1d8a878a27ac72ea30b22829542d9e0ccf1951822f47f461f0b1b1689ef4139e1f73045c8d68c14760c3b0b8387b9c77820b79067c8c68c2db2365c9fd1c5d6c17a60b130fb98224c139e33a3845c87a546b460a3b18d14d68e14661ec70ecb8f0743c6931a386238251c47f93ea399d68d8b25d4730a3165187c2c794608951c514ca8e59461f0b1e51cd8b471452ca38bad82f4c112638a38bb28273a514736c90fe24c28e6b8616cf1f4282584797a2b229391c31cc2f2a1e349591c87d4499236510f858796c2eb617d305e987f8c457a0a2d166c820543ee636c1044987c4c3b560b6304e7834bc2d1616a31de1878d4132a09a91914878bc6f870b2d06968fa7277870ac70ae385f6c2a761f7b06738afe26b873e431e5e82584571a34c3040a8cd0c3f92175b1d3487c2c10d216cb13de878a4529a1e349a61cb50c66861f5b046d8322c2d16165b0aad82d8c15220a2f15a1c34b42b45334385e987c4c3c3a0d2e96a1c97f46ca23f03046a85dac3d161d5b04714f90e3f923983040a8fe0c145a22f50f8585b2c4f7a1e35056385f6c3ef6284384d48c10e11d22043860a878a27f073861051d8311c128e3fbd0f8585d6c17a60b1304498273c4b071e9519fe4e60e560630831b2885b2c3e161e5b0bad82f4c112609cf047187a54145a1e3510de8b7143c5e0a9110f64c20e4e060a2d1fbe4fc0e19e62f0385e98dc0e5bc208e29381cfef43e162c029581c33547bfa3861051d8311c128e20031b288b00c3e1636029081c7e143b0a0b4305314d80e3f9221fd052e85cf416ce17db0fbd88bf25807156b0bad8ded248071fc9148c85b243dd21e289001c5b2c3e16175b05e982c4c112609cf19fec22e447fb0cc505d24f7f6145a) (ReplayFast.packedGroup 6 0x24090fb98238c2d46162d0f278d33c14760c3b0f738ed7417fa1dbb05dd831d42fb6083b05938265c194e26289a67c5eec6a9a0cd10b384a33e3e7a3f711067ca5443e16169b1724879f24e9f32950bac829e2569f0b051a688b53a469f0b5904c04f53e2fea09ac96a7c22f43f72224f0f9a822d4186e09f70527880946c9f09df0b8e8e092749f0bab063582dac771d224f840087f244f1e1f010ac887644180209010eab8fa1472921f0b153b49e3e2c66298e9dc7c7f246ca208d50b8a832545b1f08c50f1487bc41849398f8b6c82ff2531f3a5b187b8aa3c62a2250f1e7b8796c3e163c769547c22f45fee158f0b278943c79ee3c770f858796c2e3a08e31740858b414761e4f0f1387b9c433a0875106a82ff43e061d8c9287c7cf4197a0c130be985d6c11b61f0b0b45824ac135616db0aad8238c16c60a9516b48b6c4499226450ae685ce47fef08930b794bfde3e7a26f7065e8304c73a217d31b288236c2d160b6b0aad82d8c152a2d69046a8b6c4182a0a3112b449bde79ee3c770f858296c3cb632d29e7bc7d6c11b60c8b0b458596c2ab632d2987bc20043f921f3d0eb8828041a020877179c8ec5c12aa3a47163b8780c54ee1f0b0b4d8f1dc3cfa0cdb1c0487a2c62a21f8b05f04a9de17161e5b18a882f8278ef169b1ce94b1de10021fc904b8875c4184928778fdd829c260ef15691e7a859c27f6f0af9067c82084740127b7845e82de419f21f031cdb8594c41c231a3051d8795a736f08bd0f3182ff43c460ae70bed82f9a6d6f156505e949ade7dc2169a9d5bc7f2413ca08c4995bc5c243f920ce91a044b2de3d5a176c9a5bc20043e7a15d513cd8a55c106e1ef70b1f878042e021ebd05de8d0dc2caa095505aa824646ca216cb0f658272c3e160c8b0b4585d6c1a5617ab05e98224c3e7208c5135e8bc12686f30370bb282c7a706f350b1f054a0de11ce0b3c981bcd55c41ae17d30bad87d6c11b60cdb0f858322c2d161e8b04958596c16d6155b0fc587ee416721715146c823547a020c151baa8d10417c22b4305b14b35e76ba0bbb1970820ec12ba0cd11e364835e1026089305e987d6c11b60c8b0b458596c2ab6344119c282d8a6aaf16450f22894ec7b5929578f9e8a69c2fa6175b0fad8236c19b60adb0f858322c2d161e8b0ac585c2c189616cb0495832ac1756081b0f0d82c6c2db60bcb063582a6c2cb60b6b0aad87e2c15963a970b5b82c3c2b7a2a451b28859143c8a253a9d4bc945c7a2e3b1704628d25c475638969a4bc59143c8a3eda9c4bc20044e2e3edb14c6827c450f21f2104c049c5e484e39269d8bc20043f9209710ab8833227a2f0955117d82314104925178f9e8b69c42ce0cbd041c87e0c10861639049c8bb9c16c608e305168c79c12aa36510fab830dc3dae1625056b82bc43c921ead0bb682cdc3c3a310b1de08ca741776360b041d8597411a23c6c98f3cce147a02092515c64bb9e1002094505aa8795469ce0c01041282c944c7616c89a73c2004130230e70b198dd9a61cf1fc91d3485b242de23ec89bb3c20043f921fff06608332414121e290b188a6ac3f3a162d0eb1831342f9921679333859143c8a0b55129d4999e10021fb913d38d9444a760a3915ac85c5450f20cc1066485be4114a37b11a20857342de527a7840087f242b221d9104808dec416712da7840087f2412e21d7114c64a69e10021fc90ff18c1ec570e2b2704b8855c43ae20b0f125348a9e2c5a1ff69e53c2b2c2b160adb1ed64929e74b61fc504aa833242e960acb0f858562c2d360adb1ce94ac9e100232471de38a914688e155b0f908b112724f0801171387c843d422fa5053c4b89e544e1f0b0b958aa5466012a27840085c2c125609810f9c82b8479f12427840087cf43f063649061c82f4c13020cdb05708ff92778f08010fe487cf418262d9b1980825843e420ae10af08b51c3f06380904218d9242fb208e305e9826043dae0a2d0bad8564417221f57061b878dc3e16171d040d85b6c568e0af306164ad1e2de608dd056b883ac16792d47840087f243e7a1e7d0f4d8766c1916158b06958262c43d21f389d23c255416921fc49923c7f64688e081306098b3ea688f08010b5b8a9143cb6155b0f8585a2c2e161f2b04c082b8466012b87840087f243e7a081306098b5ec74b62cfb12038d81c3f06380915288902442a208e305e985d6c3eb608db066d8fb6c3e160c8b0b4587a2c3c7216db0b2d82dac3f160a95046a85bcc182a0bc50ad187b2419920b2d0696855c413d20be10600878a26c0f08010f9e879f43d360c8b0695874e42e721f21139c4901e10021f3d0b2a8255445f631fb0f8585d6c17a61f830f3e87a6c13360c8b0b45834ac1396173904808d94263f708010fe485b2c125636510ac887644120236690a9c48bee1002237b0fe44b3ee3e7a089305e985d6c3eb608db0f858322c2d16169b0b2d8556c3cfa2353120448dee12e21d710fe24b5ee2d6e0b0f152285d943cb6155b0ead85a7c3e16168b0f4585b2c119608db0bb58d94417a61f25045282354178a0cc8983dc20043f921f3d0b228791416aa0a550f2a8d16c68760d230b5b87abc127e15bd0fb785d942d3e253b05e98ff54114a157f12458787415e21ef104f88d0543e4216c90ba58232c3e16168b0b658556c3c521d630474828b46216162d1de08cf2410fd253b840085d6c15b61f0b0ac5824ac15963cdb059c498ee10021fc904c082f842b220b910f1685f3268773a5b11ed8224c17a60adb0ac582b2c77b60b250ae28332277b71fc50578827c47bb523db9aed87cf27bb71f3d1a6d8d76e7db60bd31ce987e0c3d3630150e9c4fb6e1002175b056d87c2c2b16092b0565854e479b71f210f5085b2269b708010fe487cf411260bd30bad883cc3e160939042185c2c14d6081b04c085a942b220b91068485f34166e1e2d0b16828b43c3a1e37108c854da74b7086b063587c2c1916169b0fad8e74a68b708010fe4825c42ae21d71066487d2c19160c6b0fe249e6e10021fc910cd875c42eca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80104718796c3e16170b040d82604164217ccba30c22f42f92097b0abd875ec2fb6083b051d82f6c15ce0b3b05a387b1c2e820bfd0f1a8f844124157a1a6d08338445ea1f0b0b658e514a742358d044654e86100209c10b589f6862a96158b05ad8238a9b4320b504715d68616ca1e650bc759686117a0a33045182a8c2f0969a1859c82692934308bd0f3185774183235a30f7c8840abd430a191cda87654143d76a18f3282f4aad4308bd05198578c17c60c6cad50c22f417fa15d91d085ca86117a0c6d043685a0ce9421f69061082d343ee974a18519855cc1a2564a1841c879f289431e1b058d8b2dab1433a21052e831ca91430c3b0ebd8a1d2a1432241057c5828611a21df13b905fc8614660b330aae8d0929e43330d05e45dc862ce20bbb041d8597478d97b2185f4826a2b6431e69183b5ac86146634ff1d909a082a64317db0edd8cc32864324c505e4825a4661a4d21851987eec75421e3b05b98d382f2430bdb0fbd8a802d24308bd0edd85eec2fb60a3b05ed82b9c2e0e0cf9057c85b6415b20bfd04dc85d02f443354d051d9a88618761707067c9488615f20cb91cb65088615f220a90b3857086143a1fed04a7530862a6a1d350686550863e7a16e30f718774c141633a8b410cb2743c6a326504e3824c43c762876bfe0c2d9c56023ddeb7e0c559caf82083b0fed55f0612ce15670bed820ec3b766bc1847d89a3297832e8116e29f10414760c3b0b83828ccc68276c1063982e543c6a7ec10bb38239c10761e3b05a387eec1a2a1d690b385fb062e7a0b3d0bb485774a68176c18519953044b4a3ddf0b9e82dcc6b5e155d0f1a87dec2fb60cbb0edd829c42ce2158513ca82742a9831e5d0b9e82d9c11ce17db0f1d87dec3f760a710b38834c475617f41845e8798c13aa1e0b11008565c69fe083b0f2c8256415fa17870f0b89892a6834f0104d458d06ca8225a51eef8ca742e7a1dbb1dc08d6baaa8338c1042b5950614660c7305ca878d42c2a3aa112d28ca72a28326ff2220858bc2e3a2e813720c28ec2e0e25a4bb20c28cc18e60b950f6e878d4167a161505b38ea842fb60a710fbd8e532f88309970bcb85f6c2a761dbb05b385bec410144419a7f88804d902089d0f0e94c04b00267013ec09be0414164f80b7c0c5c742b7d4f81a2c085d6c3eb60adb0f858322c2b16169b063582b2ce6022d7f0f2a98c02fb03171d0b27576061a1209a4b6c0c324c3dea0c430bb6834247db54581840091c042d361e9b0acd87c2c19161e8b0ba5821ac1696171b0f6d8346c3d5a0cdd0f8985bcc2ada0b6d042a822542d2a09a13d0085c22f9030c250ae083362d9030a3317408b714d0020a3b0639830ec172a3ddf0f1a85cf4167a17690aee8ea841352329d2780c7dec1a2a17db0ea359c062e3a1edea380c7cf4e60217d305e98304c6bc17301977f87cf2a603171d0f5f58c063e7a0a330f1987dcc18e625ff340087874b0021f13066e9e8042eb61f0b0b6582eac3c360b1b0b4d85b6c3d5a16f30ab689ebc3dea0c130f3e5e80643fe169b0f4d8266c2b361f0b064585a2c3d16162b0ab587b6c13961fab0b798d94414aa27feac00c5c74197d68019740828ec18763ddf18de5800611260a090ae9833242b8a16a493ffc20045afe08d513bf8770c3d8624031affc2b0419b125ff8f6f859bc2e3a0a5d1805487fe3e7a39d3177fc7b0c15861e7c937fc7d5c3c6e0ad71a7f85c7444023836967fcec5c10ed34ff84cb8765c2f2e17db051d854ec3b760c3b0b7d89a324eff1fc9046a822542d2a08c514514f5fe1a0e25a496bfcad3c2c663e7e92bfc218c3d99397f845e87cd4116a364e90bfc31743d993e7f85198ee2c74b6375f18ef888046c7a30df0b16878b4447e1f0b0b8585b2c3f96169b0b6d8f1dc3eb608db056d8322c2d16158b0b2d82dac2ab60acb05b18d4fc717e1f57061b878dc2a6e34cf0f2e828ec18763b5d0fdd878ec11ce171d0b9e4e2fe3f921f3d10d78d9442b460c13050189ebc11aa0c150f1485b742de6348b12194d4fe10021fc90f9e825c42ae21d71043b8ec5c159209551d238b1dc3c0615a2911fc296c3cb6175b05b185f4c182615a2941fce74c19e6099b046a85a2c1396365093efc200474d216c9112e88f7e13e231249eefc2d9c11ce17db0f1d87dec3f76268c98efc265c3b2e17970bed828ec2a761dbb061d85bec14e216710698826a419a23f5f146fc58b461bf32f51b818f1da7ebf092f0eef89a326ebf1f3d05c787b5c16ee15ef0f678c17c1a162201138f8265c172e0c130bed878ec114e1f270bc688dbc16c608e30b51878b42c5a1def05f78e17e10ea0c5d06664c17e7c3e271f0ff18304c6d3e1f0b0f2d8238c3c5a162d0ef782fbc2e3a0875062e8ba0463523825051d85fd471d1369f8f9e828cc2d361e7d1c0487dcc11c60c730f16858b4132e1def05f785f6c2e3a0c5d1b8fc2d9c2e79271f851985f4c11b6168b0aad87dcc18e608e304cb858b42fb60bef108fcdac43f5d3e1f9fb782d9c2ece08e70bed820ec3c760b2706538215c3f76178d0b388cfbc2fa608db0b458556c11c6162d05f782b443f5d33ef8f9e8304c14ba22ef0f3e85a6c13361f0b0b45855ac2eb609cb05e98d94419e630e31977c205411a922ef9c048902411c616a30f16858b43bde0bef043a833327edf1f3d16b78304c14ba173d0b8e8833c3bdd236f8f2d8e02447c12d6f8fe485f4c2eb608db0f8585a2c2d9616db05b58556c6ca227af0471823543c5a162d060a877bc17de1e290f2e85b742e7a16f3068e87c4c2fdd27af8fe482154112a169516c748ebe2fa616a30ff18c6ba6b5f0a330aae82dcc593a09a898d7c245470a521af85278563c171e28cf0b27828cc625e1f0b1e3b880bc11b61f730b458556c16c616a30f518763c3c9e0ad10b38876ec177617db041d82c9c132e0ca70bc6831cc3cba1ecc9897c796c2eb608e30be987f8c2e3a162d17408793c14760c5d043a8c6a4174e08670fd68f53c7049202f8f9e822f41466169b0f3e8760c7012) (ReplayFast.packedGroup 6 0x6289ae2885d0285130c970f4b85f6c2a760bdb0bbd8c602a9130ae70f738279c2fb60a3b0a9d825ec19f6093b3568582262db616f2a044c5d04eca24908af84d7824cfe16f098b9885ec29e130a1310e085dcaae1316132f1859c2619ba4630a384c970417b57b0985ed824ec2fb6153b06838325cfc1163098b1d87c1c2e8209b9067c5b42614764d098b8387b9ccc1155098f1a99426158e1ec73c84c5f6c14760ae72b045242617b6093b0bed854ec1a0e7e0984f39ffc2bc131df132045b8263e761e60a704c2cac3cd669a0ab04c5c1ccc130a973ff85182614660c7304cb8565c3b2e17db041d828ec12f61f17061d8f204b7220bc9242882d4ac81317c92204c25ec16f6177b0bed878ec2a760ae70f8387a5cffe308bd11209aa4410660cf90fa182ff2cfe31df10be4825ec2af61d7b0bed820ec14760c8705738265c13f609870fd38215c2f761ec70fb3878d4162a156528f8527c6101a1e60b8f8c2fd43bd951f1840087cf43ffe7cf10fcc8216418b20a590bab829dc3b9e309d045756bc6117a0a330f3182414140a1d731d2a50bc611a20ad6be78d16c4ef6258f10b2e87da411a2166eb278c338c2a9a216904ad563c692e267712a1085a8c19de7f71046887da2fee30a330aae82da418e6090505ca827e2cee34b710e9982c3ca1225d510f5f52dc62cba71d13f3087cf4117a1fe3060985dcc2d46166d067188c443cb60bfd0f858760c442149718b22941c4dce2467105198587cace20ceeb738c28cc3ede0c1f2b38c2e5411a22724a338d11c4c8e20b690a9e9c74411ba6c710f858796c2eb623af0eb15b1c63e7a169b0b6d888243cf964718b2e87da288e30c130f5185f4c11b6168b3838c556c3ac55071a0388d6843ed1407185198557412ba0c7305ca82fbaef630a330fff87bfc2bfe0c3f186f85914103e176f05ca823442f620c730fb487a143ae60904bad8c5f4c17a60c133ee8516c6145a6f3128d8566c614ea1740b4d8c7ffc2c8a268d040f546c63ffe176f0468859c2fd630a3b295857ac63ab20b78b758c7cf4182617d30fad8236c1916168b06358556c2c4a0a030eb154ac62f7615870f6385ec4140a1e850f1a532c63f9208e30f2d87c2c2d9616db3f18878a2d1630a231f82522c682c27a60b858c25ec16ce0c970be4854f42f5a1fd2b798c28cc12f61d7b1f2085f6c147617f304cb8abb2d66309690bb48c952e663165d38e854cc66b161d850b3150cc68a620a3b0ebd82f242fd21fe90f1a8eb542a7945318f6387d9c3c6a0a190a9e524c6a2620a3b2450544c614661ec70ecb89c8afc6316952b18578c614660c7304cb9c8c42b2d56318b6e85bcacc630c610524518c611c616f31c928796ad46309dd0af6528c6195a173cb918c5f6c10760b670ab38aa92f86317db051d82f6c3ef61d7b2a18c5f2417920bf10ba083224d0631df104d4520c62f925bd105e4540c62b12603185e4926442bd97fd18fff8324c12fe15893be8c2f2412f617db04238591c6dd15bd1b0688f202d7a31df10be452f4618e609970bed8f5fac7a30bc91f2287e92fba317133d305774614761ec70ecb8dd12eba30a33059988692cba30a890f449fd42f3a31ed90ba05674645ca153cb4e8c28ec1876330cb8e8c28cc3d8e1f670ecb878d47a42153cb768c76ecd24276d18bed82b9c448166d1840087b84111a0bc1053c5ab462f9240d105e45cb462f420c8904d4879a42f617cd1845e825ec2ef617db0a9d82b9c3d2e7390a268c22f417b6093b0bed854ec192e09e739c85834615124e50a068c2624bca17f51a72885d02bea317f30bee5bd462ef647510a9d82f0c3d2e0832a3a8c22f412f6177b0bed854ec15ce1e9705fe8208c10657d518f499e982baa30aad17405b546115a2af4a6a8c2a5cb7220bc3041959546132e1d970bcb85f6c1476153b04bd830ec2df617c905e4979462e8216892728c57c413517651864b85a5c3d2e17db0f1d854ec17b60ae70f8385dec2e8250a1051085f22b8a30bdb061d85f6c1476097b067d911462f920bc90ef885a241351485184c485d02e0a30a33067d87fec3d8e1f670ecb831cc172a1edd1360878d48f233a2d04d45ee467c420b3cadc8c22f43dce0a9739c8c2ff410660b030fe950e462fb60ae6bec8c317410ea173d05b385d9c2fb6083b05938329c54515991a14885a943eed499186339c6462fb6097aa8c8c564c2ed961918f4a822e44d020a3b054387e1c3d8e1d850f1a87be42c2a350114885aa46117a50a1112087a0c186562918b328329285230c430bb687764181e0c530ac482f2412f617db04238591c198a1fa4a448d4c44f4c17091852e85dcaa12340910faf99d82812308010fe49ff841322159105c8830dc2d6e1eb705db8300412020a0b318894c462aca4160b188c7cf4ea225a613bb08a5a42aca37a8ba88d58447b4a0ce30f2d8556c3e16168b040d85e2c11b64e110eaa82d943aca0cb10ef05384617a67611847987f32ac2316a30f9e9e98418061ea30401854dc15ae0cad0568859c43b760bbb0bed820ec164e0ca71b818f6342f1a17d3059b87b3416ca095d0eab82c7465c17fe1a1f0824fccec16fe1840087cf46c3228c10471822343e1a1e5b0b7a87c2c1302169b0ada879f287c308010f9e99d8412460d23059187abc17fe176305058796c12b6155b0f858322c2d16170b0ff5827ac2aca6ce1044687c342dea0cf504c0855fc136a1e1d043f832b4f8824561364089b24169d6ce184008aa44c1c20b4f0f0682284113a098122b082304195a154d043f5838610020d0d0b609c982bec31e150bb95bd8615ea1e7ca7b0c56d46c4977618f9e8300c5c3167618ab2985828ec30801057a834342d820981059087c84105a08f306215f5862ce21dbb05dd85f6c10760b270653897528ac338811262828ec3be20c3b0ebd8d82c9e41616185058c37a82c3380904715f9866e0617d2af30c7f243ffe0a69042e5d9863f920ae90b1859986710230e105e45e9863e7a5a618f3e8cbd42d354a61997a85c2ae4c3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa33171e933a2ad737ce90fb987e528d730a332450828ec3ff61f670ecb8795c70c24f69066a92ce4a9125c510b4482774488216190a9e825ec14ba17db06398319cc1734f390f18826c42e820bf1239c53ce6117a0a530ff98750c17d94739845e82ff42eea7460b59cc2bd410594b39bc4c9f4e2e67315bf0ff682dfac6731ebf0ff6855fafa731d6f0ff6825bada731fc9344c85594ac721e45209c9c4e43dca15e505af91762e27330df0587902443d7d4139840087cf42a6a1d350f6f8d8641a195639840087cf49b3274390a9a874d494730d0d0b75857ac3e161e8b040d8336c17a608f339c45d0e63f9270d90f728579416be45d90b22825142dde0c6f3c0c8317cc7b209a90fbd833ec2fb60a3b04bd830ec2f920bc905f885d04790209892aec58f6691420d3127b4828ecc3221e15382895766123e5e590b2f5176618de7ad904d487dec19f617db051d825ec187617c905e482fc42e823c8104c48247ce6d2165ebd6cd22849ed20a3b066a87fec6b4637030aee82f4c8ed259a90b4489b04bed215d1048f82a4c1a622db10b775236681d21e34b86cd62642c8a78190f9e905641a461f6f060f8758c2ab6168b046d9956413521f7b067d85f6c1476097b061d85f2417920bf10ba08f20413125158b2acd22849ed20d31051d87854c322705128acc5a7c7faa157ea0acc5914128a6e58af2cd38647fa96e59b62c922849ed25ea1051d82a1c3f0e17470fb38245cf1320d150fd7829749342153cae2cc5d6c97d16c5984d487dec11f60cfb0b7d85f6c10760a3b0a9d832ec3b76097b056382d9c2f0e1567061d85e5c2f920bc905f885d04131217a1063085ec413a25d993e7487614fb3317f90f1a5766617de6e190bf7536663d7e1edf186f859143bde096f2a4c826a43ef608fb067d82bec2df617db041d828ec3c76153b04bd8341c158e0b670bc38559c187616870bcb85f2417920bf10ba0826242f420cb931745526691425ea1051d9e2663ee635a2ac4cd16a4a12168998f9e831f42dc61ee304f1876dc191e16bd0adf87b4c2eb61f5b046d8336c3e160c8b0b4587a2c2e161e2b06358556c115615eb3a8c8555462a175198400944643c8a66d1194a831e4130215a10f865c466128a08e2a88cd04643caa3150a08cdcfa410017e1984509786619820980b70cd2fa49c330cf5040087cf42eb60cdb0f8587a2c2d361f8b0af5834343e1a09b50f5a877843cfa1f2106498f6a2a83317210f908269288331f1317815e066195a386133308931465c269d0a80cc5ff417f960198b0c89b04ded17fe9855697544dfd324c53330828ec18761d7b198690c843b7639d5163052fa63e260bd2b9f4df204104953e9845e85c1c3dce219d23c48e63adbd30aad1c30828ec18761d7b0f1385f24c3d20bc8b4f4c238c4cd26c70b8f4c2a4c12720c42b0f4c2fc49142174104d4829843ef61e8d0bed82eb46e3d46e984498274af5d32ee104e956ba615121e95189452ba6151208b91c2e826a2c5d37ce91488878d2f9d30a3305ca903a465694ce984d487dec11f617db041d8751c16ce156705198345416660a5d1552503a6bea20a32bfb4c2c0c15f15f698f299df42ded309950ea953da692620a5d219855da665ea081ab3b4d8c2417f9476985e98ff541626091f05449df42e6d337031fea54da6125215a905059e9a2fad309690bb4875a48ad14d69845e8340c15060af8b2b4c760c3cf945698be4855ec3af6083b051d827ec3ece3a2d0fb4505a6458231a4bf34c20043e7a274f194a879f418f20a79061c88d3af4d30a3320d4825a42ed21615048a85f2412f6157b0ebd82dec2ef617db041d828ec3c76153b0ed382b9c132e09fb05e387e9c162e1f670f8387a5c18e643a905199cea4745a153d04d6857ccdea27c28b9d4c7ffc2edd53a98456859c2c753258d044d50ea63ffe4da91d1685dbadb530b8d0fe6536a63ffe09ad0bb7986a4d66145a985878559461bd59a98697832fc2cbe0b7f060794242c3537ff13fa4506a6be125e092a1492aa4d7a2097b0ebd85f6c147609670fb39d744e6614aa9845e87ffc196e090f0aaf825fc3fda16bf0ef885f2412f6157b0ebd85f6c10760a3b05ed8211c3b4e0ae704cb82cec3f4e0b17042b85eec3d8e09ad0f1a82c5498521fbf0b16954a42e821e750436829b416d20b5d049087a0c1a2555298fff9c4a42c8a081f0bb7824c411a217b0b894c7f24117a0a332914856543d120c7305ae9de2461820bfd0f1482ee4198a63d1058982b748c6152298fff82a7c2d264cb0be14c21b418da16750689530a610ea1d5d0436550a6a91259492164826242b124dc90f1a98a24146615f10be4825ec2af60b7b0bed820ec3c761f470b8b827ec3e0e53c90fca877ccb39153c9851982e5418e676c92aa482d743ed14dc98f639b624147615f122e4c75ec2f9179c98f6887da2b39376c905ca9f6242be217c904bd875ec2fb60a3b0f5d85eece69176c9b724857c42f92157b05bd820ec3c7609fb0fd38215c3e0e5348a164c2f2412f6157b0ebd82dec2fb6083b051d878ec3d7609fb0fd38215c2f761ec70f8397d243c697f498ef89ca82be9308bd0519877c4f6921df3063982d74c2917b49a9a482e54fb12158139a4c2d44de115349845e828cc18e66e4905ae87da4ef12082112225552610423a1105bc856943aa5594984cb995442fb6098904bd82f22c293778905fe8590c3e860cf8b724c28cca5120bc904bd855ec16f617db041d878ec17b60c6704b38265c13f60c070fd38215c3e0e17410639822f4c0921df105ae9de2417fa080d05ee82fb2c093155d2fc49fe263be21f68afc4c79a411a25aa13bc4c8c441226166cb3c4c2bd417994789855c8b602f7130bf505fe56e263e7a16e30f718274ae71308010f9e874d4166a0bccbec4c28cc3be67588b6c4c2b1c6b021ec6bac4c28cca5120bc904bd875ec2fb60a3b05ed8319c2f761ec704d387d9c2e821e350bf982fb410c217f52d44859742a795a898f3185ec414e20cd10b5654a261312) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6415288a9f454852a49958fbf8753c12fe548904498274cfc620c130f3e971443b0670a5122082ff43bb20b7b0bb7878ec2db21f0705bc50a563f921f3d051987ffc112676a104e9918c4fc6208dd0f148304c2b52161d0f3e858343b0670a50eec91c54133a0b6f0a9e8f88496294715a8bc82e3c3b1e41e5258ac22f42e0e1ee71cc782de2862b536927925f4563f923651273282354ea2b0c150f1485b74ac6266250f499c392d22b1fc904499b992e22b1e09059c5445614661fff0ef282f943abe1e5f0f1a8224ced420ac70f638571c8c6217db051d854ec11ba0bdb0ebd8339c167a5415050e82ab410bd541592208213ac82b0a33240a93f943bca0be52a845205614661fff04ce856743efe153d05b39e4243ecd4fe5a33298d94e7ca4e652d3282e3ccb4a329537bc8593ae7cb76e528f28253c171e6e253d84826a413ba1d953412834c42c320b890ba08763c93cb6ed10ba885ec2a3cb365137728235283cb0a3b3f72d2e143b2a35a2b772c7f24dc4a2842bb72c7f242b521e290b6e958c43d267d51387282e3cf6121d8f37688200411a23e0b0bd882ab42ba209310b27820b42e8268e58b7a923963e820980b872c20046ca20a09046a877a41062098126428236413e216c50fa485b842d821df5048182f343d460b8cb1b2c7f243ffe1d4f1b2882354bcca08f337129f994135215a90f14828243bd215d10bb78234482cb6ed10bd85f99660861fc8af32c7f24dccb7e311021539963e7a7379063c99694c94146658b2494da4c4c95a658f9e9f5443cfa7e31041c9c292c4cb54652e3285ff4cf495c658f9e9f5443cfa7e313d525519614661fff04bf95224b29244091120831cc1792098937d29d94414260c32b7d2c22f4a91261250fc982ff2cf4b65792cd282c4ceb4a4409329282f2415ce16e70bed820ece16215670ff485f72eb4b54893292556963d0a17b0b2d2c200418f22245347c56696ce1276a50bf7875bcf94a4409376885d442f9217b106989fc92ed4b08bd2a4482ff43f266524bd52c20043b0670a5049c826043e8246092a529f296881240890be482f2419127f24aa52c22f4a912428905fe8284c528168a58f3e858e4e14b080104d28310c13421f08bf92c26a4468217ad2b8453c963e8a657911008265c3b2e17970bed828ec2a76097b0b7d98c96c44a17c8a192c20043f924045055287a8413d2096d0f8459496117a224105fe820cc2d2e76510f1d85604c6116125aa44826244482765104195b8963ef60cfb3b12c5f6c14764a24b312c7cf42d361e7d0f4998222d44b080904d2528961a0e0c970f739ffc2c44b48a1341850896ebf20bc8be12c20043e7a0859062c89322e84b0cdd040087bd41886082d0550858c2d04b0a3305fd85fec2fb6083b056382d9c2b2e1e3511d0854f2ef8b47452de28263c189e59c5245856f16146615892ca48d91417920c7304bd875ec2fb60a3b05fd87b1c3ece4b853022913142a7959c58f9e828cc131e1d57062798ea411c61e5b04ad87c2c191616cb05d585a6c3f3616db06358eadc3cfa68c5051d87fec3d8e1f670ecb92e14c08a0b3d0a9e831cc898b099505b9876c43c6968c58fe485c1c2e267e310f1487d143ffe161d057a8310c3bb20c152f5887f128e8b1f3d046e827748c8a098f0eab8313cc75228c104718796c2ab61f0b0b45824ac1036169b0fcd87cac3cfa38090b899a7a4152a08010fff85874fcd20af5359c8310c15421538a322c28cc2b1254892ca482f2418e6097b0abd875ec2fb6083b051d87dec3f4e08570fb3826a4a6d216d5045e9df4412a64f8505fe581164f0a4b84a022c22542d497f85851d830ec4bd96f858f4a876929f0b0a5d0a9e8277413521df13eb49de22b70b0cdd0f7a823b2970b0a33067d87d9c3b2e09a91da2854f2bb0b1f3d3c82829142c8a1e4504a282d542eaa0a550f2a8555416ee1577398285924ee0a536932bc9ffa4f032440905fb87fdc17927885065e87ad4c90a1f77264287c2c171616eb0ef082232990b092b053582ce4194964858f4a92ba4b5d178858f9e9a4143e16169b0f3e8760c15ea0a6b058d87e6cb3220b1337fc5dc16440234ff2ca4832b4155a0c0f0ffb9b86417ed7305967f87d2c19161e2b06358a7043e7a22fb0f0183092aa0b1f3d3282c5f4c10061d62bc82d441418164890b482c58ac10d60cd9117d544162ffa5c0533b05041616ca0876bf02c22f4187617070f1387b9c17fa20d50fe1856343fea08c30ba08788411f152058464875541591420592c68232af80b0b652cfc57016145a54050548878b417ed54058f1682fdc117a7ff9051d830ec3c4e1ee705fe87f0ccbf220d4bffcc7d14baa15ff9a27c828cadff35b9122689f34414760bc90be4833ec3ece40d1060787bd4a3221d6d0fbb82374151259d0b6fcc26a419121740bafcc28ec151224e0b2fcc79d42b1a79f98ffa85d02b3f337a93bb08a5a293f30a33067d87d9c3b2e3a21059e829742cba58f8a77cc2fd42fea0bfd04ba85d028df30a110b8885d02b5f30a3b357cc7b9c152e4f78b97cc2ff4a5f30a33057387b9c2fb60a3b05b3833ec3b2e3a21059e913e612ba1e5d2c7ccb884135168f98fec8260291f32fe5387cc20441a221740b07cc2d642eb20981061c879f2def30aad25e053de6117a4b7926a8830cc2b1a1d8d0ba185a0c17f94b7999b2822f2e6f3080105b082b84130143798f8c8b4442d915d79845e87ae42d727579bce882ff2aaf3098b1688595e6dbd2517905169bfa470c169798ec287be42ff217b0a8bcc282ca8f24e790ee787e7ce8f2165ea73cc20043e7a5c790fcc8216418b20a590bab829dc145e0d2f0ff68c2742aaa201cae3cdcee4da716c798f6f87fb417bd74798ff69b4e2a8f30a332a4496524b8a2244104bd875ec2fb60a3b0fbd82fec18ce16570fb38e1841352168904ee8e6d42a7a1619052e982e418e573b9a35c826a43ef608fb067d85bec2fb6083b051d854ec12f60ac705b38231c2ace0c3b0bcb85f2448820bf11e4095ae43c6a) (ReplayFast.packedGroup 6 0x1e5d2ffc85c0c18e60bfd37d6c2e5441c14fad8f9e9d2b43d4643ad0f8585d6c17a617130f3e87a6c19160c1b3b0850eb63e7a081b0b4d9b6b6dec217cca6d6c5fb4143a173d0eab85974a2f179ad858583394dda241ad194e829c41a623b94a0d6ccda4195a62ad0a9b5bab6a55a0b950f1a8585413520d3124d0927942c32174106309a5e2a55b42ad051958ab6a95a74aca156c31cc6b461e150eca9f9d4135174adb6ba8758aa95b16a30f8e9342414761d97062b828cc3ee60c730b09902b614ba5f60bf96c2e64a59a0a0b3f169e4b42fda532d0f1b85a741a3a1d57059b82d948831532db8e69f4b4113a1d56be96d42444402163d1a7f87b5c16ca37032816514b6dda22af4bc96d00b42c1a612d04728755c143a71ccb096d50b4dc5a1d56bf16c2d1415ad5e2d997a829aadc5b1f450ba9918b44402662da9b4945e28c5b09970ecb85e5cb29217db051d854ec166e097b0b7d87fb46e0648311fea8575aa85b1f45301682d94143a3703281687b5c9c9a7f40a816cf1446f61602d850e90242805b5fcd0f1b5ff36a79a08bcafe6c22f4fb9a0835051a88804132e1d970bed828ec144e219d19b494f36fc0a0a2304c187632fb9b1f310fa28cda4baa20a3b0f1387b9ca39a71cd29a68592416ca2d7eb8e6c319461bd51cd845e92b3411ca1d57060e90334166e17fd3aa69ad3417fa1537106a85ad4c9e14acdbf0285ff4819952cd84b08282cf19a4ccd050e822443aad4ccd84488755c16ca64cdbe0296334f4c178cd8548878dab19b1f3d1b0c8238c3e1a155b0bc18b312819b08bd04719e9843cb61d830f8582ff4103616750be6823d470496b4d9cd4821d42fea3824a9a6d35343aad634da0b082254d3d209a504b69c2929a9b536936f45d5363d460ad71e4a854dc195a0ad10b38876ec3f7617db0f1d8265c11ce220115c285cf29c9b0cad19b4854dcdaea08e2a326c28ec1876624cad26d23e4692a5af91c405c9362ea21740a926d7fe41679624d8bf0878442e817c4d84199d13418656c4d861d897b49a11744d845e828cc3c26161305fe8764c18e5684d98858ef02909b2ce51de09b232a09b1e5b0aad87c2c2d16169b0f959f9a29f1b0a332f8682ccc991a1f9f0f5f828bc17ee1e373ec6859143bde608d04b75f636d91a0a2d2ac6954242c2a096eaac6c28cc162a0cd505ca877cc3bde728d0661820cc192e0a970b4b85f6c14761e3b0f5d85eece3a21f0705b485ec42e621fa1067c5ca363f9230c10471878a43cb60a311f905b236da122e80a646c2ab4692a6af9051d87b1c3ace1f671d1082cf42ed21edd246c58236ca120b950b0a878d2be1b6bf5051699c329e1b1f4904d287c847829670d99b482ab43f3e0bf737068330c146651f532849ec249a12440d066a828ec10660c330bdd8561c198e1d670ecb92e1418e617dd0f398314cc0ea1f94af06c2ab413bd6e0d8519947d4ca127b09268483354147617bb05438561c3b2e700d0639932c41626440d0fe9879cc12de487504688ed02881b0c970b4b85f6c3c760ae729ba5c0362c8a1def3f3a825ba801b1fc90f4d8266c1916168b0ad58272c2d561e293dfac5be414620c84b5fadbad414760c3b06238251c3dce0a97367a822f43e6a08b517128277acbeb1fc90b6587f2c3c520a090ef4527d614aa0cf32658547d6146665090f1a8245418e609973b128765aedeb5af50f1a828cc122a1769184256bd614660ac70ae385f6c2a7609970673831cc2aba173cb67ac22f414665b213e20996d418e6155d048a85cf416ce1767047385f6c10761e3b04fd8215c3f761f692784829c4618a0bfd0bd082ee4198a08530fd254dd63e0e224137da94284baeb5d79067c5b5d63e7a1e5b04ad87c2c1916081b0b4d87facd2eb17cd057a879f43d4633c0b0bac23441209417585aa8d7f2fceb08d13c3a579d62d461d62b73ac5bccacea30a90b6d559d610021fc90b7987b6c13b61ddb064585a2c2b16088b0f65879ac14561e290504877a4134a1f49055088e12f0eb52b10bd882b6479394875851987f4c3ce660758556825bc11a255a504825bed6192e76d1045e828cc192e16970bed878ec3e8e0ae704cb87c1c18e60cf9057c824543c6a1f953adac32e415727578b2dac28cc5b8a7c41063985574122a173d0f1a82d9c7bbe17db0fa387e52dd6b3aed051953ad6b64224c4bb5ac59143d9e0acf12d28585411a27eb10b8352ad63cc60cfb0fc38245c13520a630eca82e12d96b08bd0fff990d43e6a0ab50bcf820fc147e153f0f9f82df419fa15ef0bef904d416167d1505279d4d414761d7b043382f242f9216890ef8828cc135216fb0a9d85e5c18e61613052e87eb2ea6b0a33067d8765c18e61e6f3f72827741352155d289ac23443be24568a09ac7cf43ffe08933b508274ceeaa46313f18823741826161d0f3e85834e14a1dd90f37930d414761d9711009fb92986b1e630b8385f9c644964358fe4822f414667dd5296a8228c154617b30fd9875fc143e7d150ba78224cfc621e290ad496f54147663d4adeac33ec3f0e09a90eca834c43f0963d5861d90f563af62440beeac22f414661de305f1876cc1766177f3e8a8233c10021f3d04498274c8c627e31046e8304c3cfa5c513852824e44882098104bd87d042fb617410633826242bd952d58f9e828cc3cc6759504ea82f54ceaa1fe50f778224c13a67e313baa8304c3cfa1d8338528776414de4b15051d87e1c122e2624bbaacd944aeab6915046a59d5614661fff3eaa82c2c12161f7f04bf831ccb2927d150ea75f556fa2a6d54aeaadd4543f916d55aeca820043f921f3d045e828cc3ffe1e6304499da8413a646313f1890c9411ba1e29060985b142b52161d0f3e8235415ea1d8338528e514175217a938f487764130276610fa085f34171a09b50ea685a8ce72a099d0ff782dbc962a0a3b0ac387e1c3ece0917049e8298c108a09b10498834142e8216d9049d8a31417f97395a792888043b1e1d97051d92c52bb2b1f3d045e87ffc932975958f9e822f43ffe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x158f0ba79eff413aa0bd5068588804132e15970ecb85f6c10760a3b068387a1c102e1787061d942f4f48659bd0fa085d042aca61610b2282e3c3b1e4e43865c824c4962a0cf9052182112f4870d210ba0955f43b1d4a438b7c8e522e4872a910bb085c2c1116098b146087c2c1916158b0b2285bac3cb60a4b060d8766ca0fa1e0d0eb185934109a4c5d05e685b742c614f83845e828cc2c92089d250185bf43dfa1f23045182a8c2afa1f7d0b599380c16165a83047185914143e08ef33ee828ec18761e7b0ebd922842f920bc912209889417e208fb1e4085d0410766631049885e1ccb415a83840087cf43ffe1e5b04ad8556c3e160c8b0b458206c3c360b1b0b4d87e6c3fd60a9b0bcd827ac3d5a5bdd051d833ec3ece6d030f068228419ea0af52cde875fc3cfa08c1056087a8c12061d4d0bce829cc10ba153d0ad48cfe2da0708010f9e834343d6a09b50f3e966f416421f2104168310c11ba7dd10a9e859142cba5bd5050f5380ecec276038b22915f4143e08ef05f899f7461c217c8a501c22f4f7fa0b0b068588804fcfa453d04cb8565c3b2e1797058285f6c10760a3b0a9d825ec3c0e16fb0be482f243be2622504d48590416fa0cfd054485ee498697bfd840087cf4a1221e550aaa985f4d5fa43fd845082bd4b37a0cc105609bbf43ac61ea30f3e9e7f62d36159b0f8587a2c10d6175b0fd582f4c11263ab70fe25bbf63e7a1e5b0aad87c2c2d16169b046d8f9a43cf96afd840087cf41a1a1eb504da966f416421f2111b79d3f299fb38090f3e5d3f63e7a70fd0f3e87a6c191658fd860d9a3f63ac6084d0be65c3f62e263da8a87ec782c440209970acb8765c2f2e17db041d828ec2a761dbb04bd8299c3e2e4c350b7d82f24117216890ea9826a43dda08d1041e859c2aafb0ad90ba8834128afb1645050f823bccfba0a3b061d9c6f49869617d9b0c8555489b97e7d845e859643cb209590f97826bc2f5e177d057e930d414760cfb0fc38765c440250910b229dad43d9e09a90eca834c43b09647d8660911f615821624bc3ec2c2c3d3a6e253d84950f4f1b9507d868687cf415ea7fbd8f3e87a8c3ac56fbdbada822f29f7b0a330ef282f943fca1fd70b7b87f3c2f3e08df0b6f832cc17321f45050585594a3796dbd8f51922c29b7b0931065c826243b0a0bc938c882e1ab37b08010ef08e794130171bd865c85d02a37b61610b2287bbc14de76bd042782394cd7976bd9548979749eb966bd845e85924113a4f3d0bed825ec1a0e1e87040b98cf43fb6093b041d854ec2f0e09e7285e858142db258bd85fe82ae419f20a4305c2542f63cc64d690fd1502f63cc61d850fc282ae414c54f3d85ed82e1cc67a157b041d8261ce67a174104988c972e67b0ad90ba882812c67b2441370c8797afa7b64dd0baa85554a0794d3d8bed828ec17b643d4b29ec2274c649453d845e88804132e1d970bcb85f6c1476153b0edd825ec1a0e17a7068b85bec2f9225a50ef89889413521f35055a82df42bde0d310689829c4147a1facb61ec28cc3bca0be50f1a550f61466099d0ace822dc3e5e083f067f85bfcc079503da26e94172c07b153d05b387d9c2fb60a3b05ed8ef049a1157dd9e4e85ec2cfbb15872dea85854c2e95bdd861d875ec112e0bc90be48910410120bf13112875fc79021f7b067a875b416a617db046e9c2c2d3bb08b937c25277611224314b8eec5b243d9208010fe487bc447be1e28b76ec29742c26166cbb6ec7654934156dd861d88294d1b946dd840087f2412122f70b56ec30ec77814add840082514518222c106058d864feba088d0f86826d42d420980b26ecd864a0b944dda3ce87cf2f1bb25ed362e9de72d1bb0bdb049d85f6c2a760c9704f394072febb6f5d2faec97f472896f5dbed082ac29ebb1f3d0b858262c3e16158b0bad8766c7da60bd2a5aec2244113a5d84a9aeca3045522425ca1aec7cf4bcba43ad0f8585d2c2dd6515d15488222c13160c8b0ac58306c3b366daca8aec20043d92088d0ee088ea2bcbb1f3d332e87c2c3cb6175b3282599762e162a91212e827ac2bd6168b0f458556c19b65504a12ec2004111a4f610f865b1763d3a4408a62ec7cf42e16088b04c587c2c1916158b0bf58306c3b366974a82ec20043e7a088d0f8687ad4136a4d9ca7cec224487c1779da9b482f2460ea09a8a3cec5bac13d615eb0f8585a2c3d16169b0aad8336c17a617132a82879f29b3b16f53acec2bd45701559da14e9bb44813a0d310eca85ec4fd3a0a3b0b8387b9cd63a689cbf4ec7fec150e1f870f638245c3b2e6ead0f1a82f6c127608050bed854ec1a0e09e7285050a76dda2409d04d48585411a217b104989a27414767e750f8e9ec22d13b0c3b0b8387b9c2e820ad9285050276117a1f7b067d85f6c14760d070f7388904a1427b1d867c85b645c696b1d9120894d2963b08010fe487ffc3e020881064087a44132215910ec882e442c5209570fab82f5c186e1f37065b87adc176e7f2d0522859142eaa15550f6b82b5c173253ed05488ef0411221e3705ed830ec3aae17db051d876ec3df608a705b3833ec2e4e1d97110090074195a1537050e93eb2a03b22410f8e9f132803b4fed0a9b93eb42fda49f8a7f6c2b4418e20d310bc6826a42c2a095d0fb485cf42b5a0acca9f6de6b4deda0835056a8575411ca1d5732f68cda44dfd65ed845e828cc143a34b70eac9fdb469fe4fad0a9b8d33c15a20a3b0b38830ec2e0e1ee70edd82eec2fb6083b0fbd82e1c164e165704c3834142f460ba3063982ff415720c630fbc8211441c20d31049897fe42f1a33c90ba08588478497f6d865693eb42a6d6f6db1b6955b4440234ff0656858f42a6e4fad0ff682874166e59490eab58db63c6e336929f4828ec2f76354d2178859c2aadb160d28b6832b42a6e4fad0bf682874cc5a1d56a8b6cd3fcff824dad045e93eb42a6e34cf0568828ec2ce217070f73876ec177669210bed820ec3ef60b270b2b8329c2f1a586d0bd182e8cd6420bfd06028e842b0db08bd051987b342d9a) (ReplayFast.packedGroup 6 0x6eb326905c5ce117a1d8d277c8563282e70a3304ce82e742e7a087505b385d9c2fb6083b05738329c69aa385ea539ced7459ae5b211970589ce3a8a4bc0a139c7a547c697c7395a09decc3ef56c73b6518cc3298e7097b0ebd85f6c14761f7b0bdd859c414e24873866887d4454015073861d85c1c3c4e0cf90ac6876342cc259b0bbd9c5f6c114e385eb3d9c7a3477aa0a712dd9c21842e816bb38519956cc133a159d36d99dccc127a08352d595b6ce2c6a1fd52d59878f2ab6779b30fea942cc568179b3845e902cca56608350fe18288ce5f161b38ecc8239417917eb3841d87e9cb7a56eb384ae85cf29d670bdb0bed85e9cb7a566b3859e87fa44aa97ab3a61993532b5675d530fb35aace3c4e4932a559c765ce16572b39462824eaa5674fd321e988804132e1d970bed828ec144e1ee730e9592ce3d1a0a270f1385f6c147609973859c88048da550b38fbd910cc19f540b3a1e99d4cafe670a330fe787cbc2f5e4bd0bb99c28cc133a159d0f97833fc2dfe17bf0a9e87cb416ce1f670bed828ec17b60ae73c99534ce141a1e8cba99d30cc8da652f9051d9e4ce3c4e49d2ac99c5e142daa0c44a499c7b9c93a5713385a2829baa26708010fe48266c3b36168b0ac58272c13161e2918a0826028c67169b04cd8766c3e16168b0ac585d2c1396098b38ee5f0ce3ffe5c3385a285dbad8670b450567530ce146a220104cb8765c886717db051d8289c9aa56833845e828cc3c2616131752580ce18ba08750b9e87634604a1f66a7e9c7cb4a5f246d321e9828ec3c4e61d2ade9c317410ea1faca5e9c28cc1216160b063958f4ecaa643d3861d8cba414760cfb0ecb97fe4744155d38aad85a2c11b646e8bce9c21d469aa7d90b4e9c7d94906149d3845e9954cd16261d3845e876342b1a0c75053a93b4ef3f20bfcbb69c76342b1a16753dc451b4e19f61f670ecb9493474414ad3a96982d142cdd52d3afa98313c1122089d2e69d834c3dbe50d336269b174dc4a0a3b05e485f242f763b8d396890222a1a715c33fa95834e155a4eb53ff45fd4e9a9a662cafa9ded4c3dbe4f53850e9dd4e2b864138aba9c28cc3ece1d97195a5ed4e2c1a0aad3380927e414760c3b0f139c3e49aa57d5397409754e14766d538f139354eff9a219cbaa9c2274189d55538b0699c02caa716110f8885d02f2a7161504d45654edd6a3860b4a9c20043f920ab10b588794412a22c94bf29c2ab4b4995e53840087cf43f323d52bb29c20043e7a1fff2d49824d42a6a0b350b3e828dc3dee15f706178567c173e1fdf061f878fc167e1e010b8087af4111a16eb0f75857ac3e160c8b0f458752c10961e2b0ff582a6c19960cdb06058d864148a16450f228251416aa155504f7859bc19b20b993cc9820d411ca0ce51a5b8313af3277ae30fe482f4c2fa646930b6495a4c3e2608930444820a43aa246e304a655a4e13460a730f2651a4e189e7a9384489bb8ab52708010f9e87ffccbc617990fcc8216418b20a59046b829dc3cee1dcf05e7820bc2e5e08af0b57876bc7f4a6712a849c7dec19f616fb0bed828ec2a760c970f7385e5ca039671385cc9cc4c18ca0835050582394fc257313850594f8c8a263bc10448830ec131e0a3b05b28765c44023d52a289d304cc2265e130b678d3d462a208e911ba5844e2aca309d3f09cf54c131d5e1384ea82f541a16220104cb8565c3b2e17db041d828ec1a0e1e87040b85e1c187650bd06679b04e97c608bca609c22f42c8a15550b678333c613a098f1ea98275417aa0d0b11008265c2b2e1d970bed820ec14760d070f438205c2f0e0c3b285e92f8eaafa4e430ba054f8e16166ae336f185914abc616ceb6f1d578c2d9e3e313e125578eadc60cceb2f1c7ffc83c6090f3e9e5678e12f616fb329e5278e2de608dd3f725478e3e7a0af52d305078e3f720933257157b8e414a2200b771c2274cc5a0d0b229e55b8e16160ce52ace51b8e3ffe085cbd71c2c2cb5c7559d3571d5b7477814ae3840087f24fac61e7104b8855c43ae20b710aab859dc19ee09f70b0785c3c151e0a01068094d8c2c920c0b27b182d543caa1555398253d8e91221ea306718796c2ab61f0b0b4585a6c11b60b6510ff54d8e10ee1d99047292d72fac74add3e9e825849f7a1f4505cc99e8c2a821d410bb887dc419e20ca9044787a3c9cc62a91146085d54e4854e63863b823941392097b0abd82dec2fb6083b0f1d8265c3f4e0b170f8388804d8ba0a0b30be82274cec208bd0f2a855543aee6fa3068685ad414da086d052e8344c2db27f68b7d1c200411427bc30660966f2cf470c0b24d18319411ca176530be93d0c2f1e63a38f9e8224c17a6175b046d87c2c2d16170b040d85a6c3f36155b23b09fef2934708bd05199688c13fa15fd0af18778c17c61db30fdb875f411fa175330be93d0c119e089d0ab2985842c8a1e550f0f9d28c15dd6ca38edd9f0c42f7574a3b7919828ca24617a70fd385f6c10760bdb0abd89104ba4560a38f3185974147a69231aa65bc8edc4651230b2e9e48c3fba6d23068685ad4136a0a6d2cde82fc41a4217412e289748edc32177eb691c23d419ea177f2e2887bb493222440bc91c798c71026923bd10828ec2fce1e22a891d5a843f5a0af10b5a9ef0c1a196e238bd387e9c2fb6083b05ed87dec2af65430ad11c22f4c7861e4104a085e443f2208510adb85ec43b760bbb0bdd85f6c10760a3b05c382b9c130e17070ab2985842c8a402384eb85b5cbf8767c305fe82ae42f0a57c38521833e2cf8716d926b487812f78708010f9e8783411420af52361966f2c7870a332fa1856743b3a617d30e15370e113a093d2ae1c2d9c3ece08e70bed828ec3c760bdb0ebd87eec761961c3b9218553c113a1565040087cf4c2c21e5521fe9cb0a8d870ac13cfe879f43d460c131bb45cb0e10021f3d068687ad4136a59bd059087c8491861e7d0b4d87a6c3e160c8b0f2d963f291873da905898324c15261e7f28188327abe874f833ba15bd0e3e3a6c8ca7a1c2d94ed797743845e9c90c149e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95f067f85bfc3fde0b6f0568878b4f33609610b38876ec177617bb0fdd85f6c10760a3b0f1d82f6c190e0b8705738329c2e0e08e70f66874f4174609d5041a82ff4582269211d0882ae42e820a4305fc824c42f09799ba64d859c4784a0bbb0b5a820ec111a0ca704f587b342d1616a338385da6e4402569b84cb85e5c7b0a17db0a9d876ec2df655cab94dc28cc119e174f063950a6e3cc60acd35e583332d9371e2d33b05326e112248caba4dc28ec2e0e17e70f3187d144b4a1f7906728788ae1370ca104d25426ec49a6ad0b04dc58541409409b8b388ae14a7955f1b840087cf43c5a361920d594d74eb3a1f0cbd8dc2d9c11ce17db0f1d87eec80d5531b862e85cf416ce17670fb38239c2fb6083b051d878ec17b61f7b0653875ec3f76624d066687b34ca7a1d75066885f54f2420a70bb0dd686ccc35561b866887da2cc376c1b312682394ca795a1b845e87cd4196a0ab505be83334159a1fad056889b82d83717af21f95306e736e0af8ba0dd2c741a5a1536b20dc78b46c321f0d057a9bf82d037701b27ae5206e3c5a6160b80dc7cf42e161f0b0bad85f4c10063b70b7f5d66ac3c9d4feb850596e244c92175b056d8e9a43e16158b0b8585b2c159636510b6491b74e1955debb3d587b7c17ee085f055f826fc3b7e162f0bfb8277c14161f452f75822fc3c3a52ab065f57bae3c3a0c5d065f949acded64fab3fe08d3fc699e1d3d051d8237418761ee70ba08ed7412621dbb0bed82e1c81d61f1f06848ff542d26175b0f858786c16361ead05b6503ae3d2a15b92015946aaded709612c1587f842e820bdb0fed830ec2fb6083b051d876ec3df608a705b38205c2f0e1e17067d82a1c2e4e1d3d38b593fb413521ef9060c9a0aae2d71e6304948334418e21da10ba087f6c187649cb041d828ec2aea15670b939fc842f1a4fed12bf549ae3ea21d7504888f0942ce21dbb0bed82c9c2f19546b851982f6c3ef60bfb04cb9e4842e8209a9063982e247581406b8538859c4bf571f5106689e4829f5748f30ef75deae3ed21e3b0efd59eaebb5617610b7094eaceb56080124d582602a7570c0b3ed587874181d7dab991892fa2bb5775ab05059832a9b571f8d2de55d6ae3c5a7752aad5c7e0c2e7165ab8faa8d9447d4a72aaacd5c34b483c569ab845c9c6aa93571e2d14605c6ae3d2a0ba4a8d5c321c170e550aa0d5c78b46c3264caaf55c7d1419ca484d112087b9c13ce0a3b0a9d8ba0412763bc0a555c59842b1972ab8b168238aa557162d220c58aae9456385ea155c31742e7a0b670fb385f6c14760bdb05738789ce1f279d2ac55d742c19ca3314a455decac17b60c3b049d85f6c1476153b05138229c2e4e09e71a6a85e3470bd7b2b8f3185d0476ba09310edd85eec2fb60a3b05c38585c3c4e1f85106a8298aaa5708bd051987bf43e460ca30447826fc70be171d043a83174114e0ca70bed820ec17b60bbb0b139c3e4cf657a2b8bb8833c43d1e522aa515c329ce45738c10b9e548ae18ba171d043a821b451523a20b615c79f49857169b04cd87c2c2d16174b04e58bea2b0573e850ef75a0ae18e20cd104d4857743b2a40bca015c22f414660ad13eb082e8c2f460bfd063985fcc18c60844ade5c34b4eca56bcb85688218a979743d31de094f2e2e7a31a905b38239c2fb61e3b0fbd87eecab970a710b38878c4756179cb867291b2ab3971d97051d9ab7293970bdb061d85f6c147608a7067d85c9c1352095d0bc689092ad9717411580876ea8d97452d0fd78d33c14760c3b0b8387b9ca142224137de833e2b997174b0b7594572999709971a7f85f6c423d64cb8f1685bd43e1978cba1e98ef02b1970ce522965a32e1a627952a465d422c819570cb8f0e82dfaa19746dd0b645832e3c5a64cca065c55948d166b4b352593d2e2f32172f0b57876bc131e5e532c458ef02d69708010fe487cf42a6a1d35041b87bdc185e1fdf0f1f82cfc189e170d1de085bac2bd60c3b0f8587a2c147616cb06658765c6ca216c90f64888043de249f90f14878742c120bdeb525c78cced16628b0b2282d54f316478b3a259962c98971e2d258e5d12e2e9e08cf0aa78563c3b1e0b8f1de082f6c187617db051d876ec3df608a705b3833ec2e4e1d97110093fb28f1716770b0785c3c151e2cff1de085d2c159643d30f858562c3c3a169b056d91c04181d658bad85918cc73a5798b8f2787fdc125e167f0a9b85efc18fe5b0b1de092fa4177e1e1d18855da2e3f1a0d2d258e9078a8d171f3d063e829f43b6e0c8f2dc496c2c3e9d628b840087cf4d11617990fcc85cbc2d5e1daf04c78ef047aa6588baf71830ead1171e330f16904e461bd508b8bf682874b842174f04678553c2b1e684cbb85c7d148e166d0ab385c2a4410bd470b8b1682a448ee55b0b8bad82b6c44ba1f0b0ac5824642e160acb13ef5742e1522162eb685c7ffcca160b993b055542e3df21d84b285c7ffc54b26e0b0b1b877dc2f3e083f051f854fc3e7e397f06968777adc171fff34059d82e2c5a1fbeab05cf6b43f92175b046d82b6c3e16168b0ac585b2c14d60b6b05658d944112a0893046a830543c520a09066482b142d49680bb805858b418fd700bbef9977ccdfe659f33df95ffce1a4e153b04435bfce1466099d0ace8783c3e5e08e526e15efce3c5a089d0b168203c125e167f22b9822fa87e77b73045e5f7cedbe65df38b16874dadbe775f30b168203aebe765f32af9c58b42a6d65f3acf99a7cc2c5a17beacf9c58b414bd69f3b8f9858b42cfd71f396bf820d4cee634b711539ebcc2fa60bd31e3b877143e16156b141f5ebce10021f3d0bad87d6c11b60adb0f858322c2d16158b0b8585b2c3c56155b05658d94416c627df05018d7fa91e72ff70409828542fa6175b0fad8236c3e160c8b0b4585b2c749d67738b168793a8ee71e2d045f5edce3cb22144adb9c7d148ae56b738b4882d5a96e708e529f45cdce106a2201126282f24a6420996aeb9c28cc19f61f6715a0826742b3a1e3ca2b9c2394f5657973a5398f77c76ba) (ReplayFast.packedGroup 6 0xd050ba687da4ac8e15f10ea752b9eb74e466723b3834c412621741056c9939c14760cfb3ca994ac2c9cf08bd0fff85cec2e0e1ee7057c82de47422168505fe9591c5c2217030ea787a1c124215f1163051d9e117a1fff0bd8876ec177617bb0fdd9a4842fb6083b051d878ec190e0b87057382cec130e170704e39e7ec3c6a15f914888e84419720bfd0ba085c0c12425f3b3d4382fc43a9d4667851987ffc19aa1d9505ca99a9c147617070f739dc9c44825f3b3d438753ccf4e17b10edd82eec2fb6083b0fbd8265c13f6085704d4831cccfe217a30bae85dcc3b5a1f68b3d3c24c42b0a2d4d0ba056e9e14660bdb061d85f6c14761dbb0f4382b1c19f61d970bd8834c4135216150f1a82e543d0a0c730bd182412e34f1fff04729a11c3a9d41a78fff87efcb7960d2d04b096a9aed4f1d850efc82de2cd4f17bb067d8765ca5595aa78fff8798ce4861d4f04729c89c8e4e16ad0b5387a9c134e15a70bed820ec14761e3b05ed87dec190e0b87057382cec2e0e09c73b93985f4ce4e6126bb93c33e4df7a0af8b393c7ffce24d47278fff9b09c653a1dbb05dd85eec3f7669210bed820ec14761e3b0fbd8321c170e0ae7059d85c1c138e617d30939c49e3d2a63a3054f5849e117a1e350b0a826a41a62291137de832e41572174105fe85d442e060bf104905c89e3cc609d505ea9809c2d5a64273613c30ec772a0a3b04948d532c84f0a33194e876ec177617bb0bed820ec147667c6b013c28cc2d4e1ea704d385f6c10760a3b05ed99f1e170e0987060b85c1cd8261673285e5cf1e173266470516832b4963a41e338438777c2cfe1ff704978297c18fe17bf062f874dc818e09d505ea820d4146a0d0b1100858f4132e15970ecb85e5c2fb6083b051d854ec12f60d070f438205c2f0e0c3b0b7d9631c2c8a0bef0ab78ef04f18f50bd36095631e90360b650f328793c113e3bc134e95031e8a8e0ce526a391d1c148a164505f79eb8c2add47479b0c9c51ca6ba6d47040087cf43e1a088d2f8d82bd43b826c2ab6a3ca30455214d478aaa87d149f3a096537f55151e14166147240d8319416ca71478f2787d149f39614785228591416aa15553c239591cf5261e4eab23de41cb9f56647b0439c21ce83659ab0eef859fc3fee092f052f831fc2f7e0c5f0e9b9211c18ca0a0b240d82d54f08f08e537f59a11ebe767a86a423c7ee43e8a5f8705859ab8cde857f878f4a8f892bf0f0a0b2ebd96e1c113e1565344388804d50e5a86adc3c7994d10e22012d438591416aa0bef0ab797cecf50e1e4f30c3828ec18761d7b194e876ec2fb61f7b329e5c61e1a420980a8c3c7764bd0d61878bdd8d5346b421670af43c30ec2e0e4b1505bc8760c15b23935059c5ea1e5522658aad43ddc2ca1216a8785198591417de156f0f4a822e4d0421e150b0a8e17418e6354d04d4828ec2bba170713db5a21e69fe55fb05f75c21e12ae59ab04075821e3f1a156537835fc1e16ca158eaf83c5e846ec16f07a6259501cbdf61e710bb887dc4b60d7b0784b09962ab60f0a0b2d03825843e8a481b0b2282d543aee0ad10b3885eec14761d7b2603831dcf20f176115488222c1516098b064585a2c2b160a4b060d82fac3b360b8d0fe487cf43c5a5e5d313d5681e3e8a641b0b2282d54b9f61d77063b82b4411222d452603c2394112209c8aa03c7904128217910fc88214418a20aa90b54856dc3f6e1f450638876ec177617db041d82e1c15ce099704c38329c2dae08bd0519997ec18e641fb05fe957ec13ae0b95055c87612abf71645240d597ee3cba17a30f665e7ee117a41fb05fe82ae43b0a5933056a95f0a83f70ba30b6c87812bdf708bd240d829142c8a0b550baa99dec3e6a0cb504fb8d184c5f60c5d1e1258bee12c208910527973ee10021fc90f9e878b4bcba5ccb0f858312c3bd6081b0b4d82e343cfa435d33c482bd42bd21f0d0b18857ac194237a4b3bdc22f49af616590f2c85f3c3f9e1f2f0bbe82bf43d9e6d7b2ebdc258499356d7bba4d8d33a9af708bd05199296c8cf61f2304518328c15461fb3050f8f68411de67dd051d830ec7782167105dd820ec194e217ea33ddf2eccf766c7b0b72833dc1122658b0427589ee3cfa435d33c4857a42c616c7b9de08224417b60c3b0bed828ec3b761efb045382d9c19f617270ecb95eec440277bb27f685bbc919577bb86379232aaf770cdf246559eee117a0a333b5d9332cd57615e30ef182a3c19be1d7d047e85ccc15661e1f05778d33c14760c3b0b8385f9c152e61bb058583394c17561bb8f319962c3c46729b047294884986976bb85198779417ca1fe504d998f6c3ddd6abba6659ec6c440242bb2ced87eba85770ad1281d5f2ee12c2473b045e828cc161640bb0af18778c17661e1f1a678339414760a97305dc7c743fa540bbbce59632c14dd5f3b8b858262c3e16158b0bad8766c43fd473b845e828cc3cc6643b05d982a3c3afa08fd0b9982acc3c3e0aef2665878b4699e0ad1051d859c4187617070bf3876ec17761e230bed820ec170e161704c38298c947617410498832e4986a0ad50422528ee15b20af90aea82394aafa729b0b518aa442e16743b8f858796c3ac5643ba6ad9ef6c3f5e1eef05689332cf636503ba04d859c43b760bbb0bed820ec3ef60b2704fd8329c2f1a7b5abdedc28ccb3b61de505f287f94136663db853782b442ce21dbb05dd85f6c10760bdb05c38585c130e5a5aaceddff0469fe6fc11a67828ec18761ee71dae9e5cc3b760bbb0bed820ec3ef60b2704fd8329c182e178d23ad831743a7a44db0fa8833442e8209a93c90832e43b2a51aaa26dc22f414661e63056687b3419060bfd043182ae416661d750ba0824c43c3a51ab0eca85f728eb70ad13dadc317414660acd0e9e87b342f460c730aee826a42c2a15ad0fb45356e13aa0bd50f059656c15a2495b0b385656e3f5e0a6f3fa05256e14661dbb05dd85f6c10760bdb05c38585c132e0987110087f943dde0a6f2d2dd02f4e67a3c9ca52dc22f41466099d0ace82e7410e6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32f5040085c2c2d966c4f04c05db3e2c56086b1a9a59b3e18ba62251ed585cf2b59f0a0b2bd05ab3e192a0c84a567c2004129609cb055882f441302416936275b33e112a08d4a667d5064100174cf8fb98224c93c564cf840087f24794e1ec90b6487824141209810b78878a4675a16caafa7c20043bb216b9054285d04186248e4a3a7c58bc3e5a092eada7ca304c69e1f0b0f25897f4d2a5634f8b659a13a869f161904d45f53e2ab60b5b0b458562c1196154b0b6487b24100216b1055887b045971714f85b28d3441991614f851d830ecf49d7e4f8f6387d9c74420b3d05199654c70c217f319365e93ecaa66d52ad27d3bdce2e56a4f861d85c1c3c4e1ee73fe685d049dee4aab047c5b13e3f921e2904968c502a89f08010fe487ea42de22cb904585a13efb426952a427c20043f921e4b0ba585ac415621ec90b6487ea43d820ca10b748ab028f1f08bd0f9a822d43d1a09dea5c7c55142bdd738f988a85de2a71f15453fc358e3e3e6267972f87859dc2f9e1eaf05d7858bc155a698f3f838592487e5698f8fdc9463a931f0bc91f2287692a31f08012e85962ac3e8a0a0b2ea8828ec2e0e25a5047285d942b1e15cf1a5b9582c16aa0a5532c59a7dc3e42172132bb9923c2fa6375305e95923e2eb60adb0f858562c14d60acb2abb98a42a11f6d51056882eec59820a04af87c7f24e21e0a2904fb8323c17ee0aad2587821dc19225b72a587c302cc61e0c653bcb58c3e3e8a0a913bcb9754419ca0a3b061d85c1c3c4e1ee71a5b93bdc3ab275f70ac65c43e117a4657380787cd4116a5e0faf068277c3e8a0a911c125583e19221e8d1c128289c2c4e1e27049385f542e8a17db041d828ec3c761f7b04cb82aec2f761f671d1082dec167a17c90ab48ec92e01f7277063285f542baa46f7055699fdadfef17650bc753fde51be089f0fb28793acfef0a9123fbc22f4baa20a3b061d85c1c3c4e1ee7277b90fde3b1a158d3afb8788413064ed2bafbdc7dc3ef216610ba0517de2c5a370304499da82d3ef080105608b792e3ef08bd277b876342b1a1f7904ba9bbde11860bfca77bda2c4117976f78b9e95bde167a66f7852e89b128def1f9f0f5f8282cacee080105198339411ca17650b2787c7cbe7634b70eac9d9dc3bde6337333b9582c15820b55052a8260412de0d210f0487c841142717732bb9b5dc7c167c413fe09b09c1776173d0ba0820ec2ea20987068287dcc79a96d778f9e828b4e1fa7fbcaabbc7b14199165778b4d87a6c3e160c8b14c5859acc52171778f2d8556c3e16168b05358236c194a09c50be95d9de2c8a48f2ab3bc2584ccef08e50bb28593c3e3e658b05aa9582ae4ef7157259b829142c8a0b550baa829543caa61570fcf87afc3bde096f2d719795c3e7a0a333d8392f04c66e0a2d32c597cecbd6e0a3b0bdd833ec2bf615870fb38765c18ae1f73063999a9c6b461e150fed858ec3b2a083b0f1d826a43c8e0a472338981d4198a0af10b519cadcdd624cfd0eb157ade1876170706238251c2fce6f172d5b83314e56d5ab78f9e902dc996e1e7cb95bc5a6c3e16175b05e99f2de162669ab044987c7a996f08010ec192c543bb20cb9045c85d043e3e1f410549826042bea3da8a05bc20043cc617fd0f518304c3c463a110eac82b646ed217410b609c61a966f7ed735718302cda6d63378ef7822fc3a8a4d96ae9bd855c3d7d6d378fa29f94c3f3e1ebf3b1b594de2c061d4ca29bd71444882097b0bed87dec17f609a90eca834c413ba7716af1bc2004164208a104165d8de3f925eab3d4b994249a127b093712828b4195a164f051d822fc2f761ffb054387e1c122e1d97062b9caaccb5628c10f2d8256c2ab61f0b064585a2c2d9609ab0b4d87fac119661d70474878a4623273d70ef79bab412dd73d78f9e828cc8bae16a30f51825bc3cfa1f730ec1831ccd06640aca2ebc7f2493ae575705348bca293af080104c0830c4eead61d784d4856a49f197ed7b0ab87e7c3d7e0a0b0fdc87d14a1ae5e57346b92f043bde58d7045f9caac2c5a1e5b04ad9b6f46e061f0b064585f4c13561feb054d9835ab1af0c5d25e55a35e12c23bc135ab960aaa1af0a2d186f5835e10023e853dab95d5c5bca0b213babc7c844c015757840085b0411821d4cbdabc29ccbcc22f28b5abc30ec147659531c3082e547cd943578f2d8556c3e16168b0b8585a6c3e5673791eb25155e3e7a1ea30b7c879f42fb236c0b8abdb95c82ae615785569de5a82af0b650fa29795e93ba164eb72bd595c155a1f452d265595ef52e09650b275195e3e7a16e30f718278c2a66173f0b5e856fc155a7797063285f54f0ae1e450baa879549d2e1ed2bc2bd7e5c12c20a0b0f698236c2d16155b2ad99caac14fd5f97850587b4cb6166d96bbcbc7d1415227d52b3cbc7cf42c1a46970b718278c2d7a5396b9cbc32b4956553978ab29f65ac72f53693d4b995e2fb2f419705058b2c2db2f08e50fa75365e195a43d33cb95565e195a0ad1204d5165e2f760cfb0f6396f5413520d310eca9f6642f6141978f2285d543caa5b89274bc7d6c19161e2b0635904628d2f1e33364b5ea5e3e8a5c96ad4bc8804132e1d970bcb85f6c1476153b2cf15f25e4c8a1738ae4bc2244f0f96c978fff9cf1c13fe1dff065b82adc121e0d0f06578557c3abe0a3f0fbf95c5cd9357f1784dc82ff2be2f0c3b378bc5c1c3dce7726bb8bc5a242c3157178fff829142c8a0b550baa85554103e176f38d39545c12c2089126d5973ec3a9d4d178f4c8326413515517845e9f05c3daa1dd50f4c8326413521f7b047d833ec813a17db041d828ec1a0e1e870bc3830ec3dce6c133b938340c736e094305218e84417f20b84be0bc7ffc834e1f8d056892b9c13aa0bd52bf382f6c187617db051d876ec3df60cfb0bd8834c4135256470ea787574ff1157e78f319a79c2f6241650edd82eec2f7669210bed820ec14760b8705738261c2e0e17e73cfd9b04c9ad21e2305fc8e842d3cf1fff0698824c42e820ad93273828ec19f615fb0ac39861c1352) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15810b10934caabff1649047294dfc101609d5051a973fcf5fe17c93f7f9b1ca83ff17dd049e5fbfe17b60c3b0bed828ec3b760cfb05389c4bc2ce17aff84bd875ec2fb60a3b0bdd829c42ce25f0705f48c312b9ff0bc904bd875ec16f617db051d878ec17b61f7b0b2385eec124e4c730bd289a3414e216710b3f8267c3c3e162d0b2296dfc1986737eadbfc76342b1a0c212dd95cdfea55e45f6a9bfd0dfc3e8a6660a1bfdb9fc92fe17c930bf85f243e8a330d2d9087eec13521e3b0ff48a0da92ff1d7b38bfc28ec3e8a3880b0bfc7dec2fb61dbb0fa28cc32dcff0bdb12e099acaecff0bdb0fbd9b7e2ccff72ab0b168dc0c94c21e5b04ad8556c3ab625fd2f1698ea4aed21f0b064585a2c3d160c4b0ea587f2c19d61deb0b4d87e6c2db61feb0bcd8232c3e56176b0fa297cfc3faa0835056a902fc2fda53bf21df823942a9d53bf8fff823943a9d43bf840087cf4117a0a330f3182394171e6ff72ae987dcc11261fe3060985bcc99627e310f3e823742b52634d0ec1824e4aea61dd904c0828ec3e820c3b063d85c1c10ce1ee70ec785d043fe20bfd0b6c824c43ef217030b368297418e61597041d85e1c3c2e60bf853182112817f45f727fb5fcfe2a8a1feeaf9fc7ffca7be08d53daf9c57cb67e159905cc8753ab67f0a33329f856743b3a1eb30aa7879fcd96a0c9f0ac4980c416260c152658594fe3ffe443f3aaf8207c12fe5489261f82a7c3d2a158905e4825ec2fb61f7b05fd8591ce47e16f32658823742b523dcd04d45c8fe3e7a08bd05899ff4410ca1e7d0edc94062987f1fff22fb9937c2c1a161ca21fc7ffc3a9e0b8f04a793cbc84de164f2d4f9ea7cffbf08bd0bc787a5411725eaf051d830ec2e0e6f1705bc87c0c736e095318d154f7e3ffe1e1938af9e37c2c1a481b0ff69137cc9be1d4f05c797084b53e685f0bc787a5411721f73296f8274c162608f334f487a8c3d6a09030eac82de41a0e17db04238591c47f952df8fe487cf411a64cb10ed482ea42f5277c50f51994dac9bf755f39cf5137ed0be765ebc6fc7ffcaabe40df0fbf82afcd33e0aad2ae15037e3ffe755f0b5f8207c8ebe52ab04bf95224d6bd475fadaf9ed7e3e266708adafc7ffc2c396b5f8fff93bdcd0be0a9f045c8562419f20bc90f83878ec16f5755fb7979fd4aaabf1fff0ea782e3c2a9e164f05569fd04c4e5715f8bf694aac90365e5f3f2fc2274fb015e5f8fff85afc123a097ebb2fc7ffc3efe1fef0aa78327c11721e95212f85fb4163a52ab0f3f5097eef3e160d2cd587fb43cfe158930d99263c12f617db042383312d0bf0a330fff917dc2fda5e9f23cf87dfc3d66779f0ff69b2d2ef3f0abf34cf82ab4b565479fa957858343fda739f2d4f9fd4ae73f1fff0f31825fc103e6ca32e288910412f61d7b0bed828ec3ef609a70b5689a32d33f0a330fff826742b3a1f7f055f82ab412795e9f8fff8753c2a9e426f0b2787fb4f53d469f9d089306af53f1f73365a56a7e13aa0bd5041a828d444021e0b06859bcbcadde09970acb8765c172e17970bed820ec14761e3b0a9d876ec12f61efb068387a1c102e17870f0b830ec3dce16870b7d977bc147a0a1d0fc787d3c169e28c10ff6832b4a17a1e4f2f16897f4e5561e5b0ead87c2c3d161d4b0655826ac2d361f9b0bb59607c2caa421f05c79dc9cd82643ef0f7c87e14b43f09b10698824c4135217410bf887da2843f1fc93c0f85e3cd83f741f05748d302e83f1f3d2ae98224c182668a4bc0fdc07c1179581fb3f782354dfde77eeb80fdc6bcbe9e0b790f8182ff4bfdf164318d15bfbe3f927bf510215dfbe171e6c130ec759fbe10aa5bef366785e3ab7df71af21f794fbc152a0b8ea9f7db04c11722fe0a1f7c22f43cc653ceaef7c29c42ba20a1d0fc79abbc169e31513cf7c796c3e160cab2521527be152a34c0b8f7c28b4bdde0a351100878b4fc5d5eef8f1687d142c5a58d7045f55bbede5e0a1d043b51bbe13963945256756bbea09a72aab577cd3fce6e60b8eb977c28ccf8827b1b29e59f3be167a1e5d13625b3be143a0c1d065f5d3be195a7f40aa77c5c54134964ef841a88804414a53e8ac77c7a6c19161edb23b75c3be3e7a08bd0eb185a8c3d461e7d0ec182ff42cea16d933b7c244c2b05476f8fb995d4c11ba3ff6b5b7c20043f921f3d05198758c2d461ea30f3e82a4c13a61fe32056831cc3dba153d0bce85974135208e90f1487bc42cd215510526826043f9a16a105e6559be14661f7304499fb946b460c730eb18274c3fba0cd51f16509be155a546ebe37c5be48b5e08d326589d1be182a2610aa37d61bc14761d971100927e2b0df08bd061d8789c3dce4ef70ac6876342cea1e7527695bebefb4228c116889c73aaf5f08010fe487cf42e2a08d50b7c89914190a1f0504c0828c42c721e290f3e829a418d21ea30eda875328b5f09d3054a966be3e7a26452ad587c12e35f5d75057c546be2e0e1ee710ce93bdcbae95eaf867d87b1c3ece1d970f1a8e8b48d5f09a904ee87dccaea56aafb9bc92abe18f26caf053c54abe3ffe63a90b0e85a4c112a6708b657c2004c1f21f3cba57c20043e7a45571eb283374bc6e0981056085b045b5617d90f3e8240c11a631c0b797c20d4b52d4f2fb1c78202c13aa0bd5041a828d444021e0b06858265c2b2e1d970bed820ec14760d070f438205c2f0e0c3b3717828b4125a47cf25e7944bae25f1e693d90544be77824c332097d9e5cfc5f569b2f17c58b4117d6e2f8f9e970bc2dc61ee305d785cfc3da608db0b458556ce232679730ab856fa845f0ad90b6c99da2b85f642f0f57824fc3e6267972e9b590becec2164504a291f3c9f9e46973817c77bc2c5e096f1de08d3fcd8260cad285e53f3e2c1a67cf2e8589692cf9f655331e751f3e117a1f35045a99e5cbc1d4bcfb3cb9cf3eba167f32a9e7c290c14c563cf8556930ca879f0b65340d9f53c11c56dcf8b17994f42c9d75cfb7209f93aab9f28c111605973e3bbe16913ce7c7cb4c96559cf86059f684beba71cf855882f443fa2) (ReplayFast.packedGroup 6 0xbc617a3087cd4116a65cf04ef6f186117a0a330af182f8c3b7e5bd30f96b5d03e8c308bd67d085e0414820afd0b1791d3c10ea3a21051d8309c141a560ef430c22f414661f230651826fc3e5a62aae830c22f42c1ac0610f7eb568380c3dfa10bcc820bc3b5ecfa0efd0f1e84126a0c2f059fb3e86195a739746d0828eca7961d7b0bea99b3c2f91c7a1d1d0832b4e72e173d21e9828ec16ce17670ebd8219c2fb6083b0fbd8329c182e761ad1d0c2b8c151e0cdf05ff85dfdbb431fed2d679cf1bdb4355cf2ce76b6862d6e1db7258e63686195a624d238485cf3ab4308bd051985bf43e460ca3065694c6bf3430cad4b506e6863c761d86ecd0ce1142a7999a1851982ccc14ba575304ee826a4122a7f88e8d0c5c54dfde08d4f0d0c32b4e5dda1a1850e91a5b8343dea10fe982774f7220a96ef50c7f4c192e0a970bed828ec3ef61f6704d4859742e7996a1845e828cc15c615e30ef182f8c2fc615b305db82a3c3b5e0cdf059f82ffc3afa08fd0b9982acd2e421dbf7050ad2843e8a3881051d8570c3af66797050e986cc119db4a1841a828d42b866797050e87fb4119e177f05e4980c4d946097b04ee829c42ce217db06338c31410c21decf050c7d14f5fe15c333cb828743fda08cf0bbfa3c84106acf21ae28891031e433881051d830ec11ca2440cb90c5834abfe08cf7ba082025fd82b52105138789c2fb60a3b0f5d87dec2f761f676190a7e0413520a35186a70c861252ad210bd097c1c3f620a3505b485cf35a4330c50fd8859c43a8a1730da90ee885f2421f451c4096c841476086779007e487e2420be90ff482cf411ce1e3b0fdd87d1414e1f12184d487dec11f60cfb0bed820ec14760cbb0edd82d9c2cf60c3b059e85cf58c421581053085e84be0e1e8d0fd885d156e81c621842485d042dda3f84dd10c202c13aa0bd5041a828d416cab4210bed876ec2f4e0a710b3897c1c17d2f42104d4823ec107609bb0b3d8791c3f1269ab0b987d0863cd2f200da10c2f6c14f61f7b0b038321c170e164706338585d4f8209a90ad4b80842e8230c50b3882eec10761fa75e40780863cc617a1063097c1c174a0bbb04cf820ec3f4e0a6358008ba343c3e171573e096f4c2cfde7c18b169ca334f8308010fe4823a417d21fe9053882eec2f76083b051d8261c3f4e0c170b83b97041a420b890ec485dfc133e0c1d1fea8f29c2eb61f0b0b8585b2c130236510f1485bc41991e5c18ba0a0a05d382177f062483074d35676770f0f7a7063dda1789064696f4c3cc61fa30536955f414421ef905bc902f42f71fec18661b0b04106a0a354b60824a417d29f810538b9a05108256cacb60eab04144e1e270bed828ec17b61ebb0fbd85eec4d1a340cd560f9a051082174105ed8ee542fb6080706838576415f1c2c1cc60824a5b182158d0530ad3042fb61dbb05b385cf416d2b8c0da60c29ec618a08490b7682cf411ce1e3b0fddae3063e8a1670ec60dc5fc3c4d98c1d46087d153f01a8c18ec68563414c2bf410bed82d9c167a1fe90b76826a4109234a9047d6fd0617b61f7b0fe385d041352b08106108e383ee831f454ba06dd06119a09d0eba0dc8ac3f4d9741cca082f6c3fb60c3b0bed820ec14761dbb051382d9c3c8e08270533833ec71020a710b388202c13aa08350bd28267d3a8208d10577675066a9a09a90f0f878c4183216450af6824f42efe0a0d060e87a342b1a08cd0661917dc2cfd99418f31ad204101609d505ea820d416ca87814fc0b51042e82e6817e20859fd34821dbb0bed87dec17f60b870b238585cf24209a90bd28298c2c32b00104ee8267c2efe0c1d22fb6690614e21e310430824c413521e1f047d8591410760a670ef6923cc183a177efe20ed10414e26d513c9087e842fb6080706838576416f1b441bf5982eeba88315814820829d43ea21e8d0b38876ec2fb61f7b0fe38319c13526a3105066210619861d8d061087884844190418f31b7c041776083b04c38305c3f46557d057767e06144e16270f1385f6c10760a3b0fd385eec14e216713c9083085740187818494856a53b020a270f1385f6c14761ebb0fbd8319c12ce17bb0fb389a3414e216710b988218416d21ded20ff676063f92da810ba0b9a0533020a710b38824c419a21e1f0b3f858b42c8a25fd0f1483254e51999818edd82eec3f7617db041d878ec2c8e0c6704b387e9c11ce17a504cfbc8042cba0af1049ebc2043bda177f060e83424794e560b05aa83323cd030cc30ac6821842cc20a711054833e3b5031e6305a8859c43b760bbb0bed820ec164e09870fd38305dd9021fa34e4060a063b1a1e21057c6f2063cea165d0fd6672071902f200f640c257414ea178d1e126320614420d0505776d20671020a3b063d85c1c128e0c270f138219c2cced101050582d953202f5017080a7c03e10317f50bee6c2063b761fbb0bed878ec3ef608e704d482cf413bae000ef80ca95415dd9f01ade9859fd96020a710b38b5c043ceaba00eb80c5d04f2421fa10f18824c42fb61fa505bc826a478aa0cbb04028274396031e630edd87eec2fb61e3b0fbd82e1c2c2e08e704d48298c167a09dd060c828642efee001508094aabea030c1d0bbf857b43bda17f504ee85d043cea0a6d2d9087f045f0199018661ba4063b1a158d067c82be42cc21e210ba07440618ca0ad5608078406b642f200d080ec0042e81c101ed0087dec2fb61dbb0538859c4b6fe0cc30505a5804ecee1e1f1f0582bbb2c030c1d0bbf877b42fea0c8d0ba0ae8063f820a6ced00d1ffc2fb60b870b0b95ffd6402f2018b2e95a8364031e6304d48298d80021fbb0f1d8239c167a08dd04ee830642efee0010ba0ac004b7a6167f44008330c2b1a08f50bb283074e602099f0f4d834242d260c8b0b8d87db310030a0b7800c3074a555b0018b228787d20030cb90422780062b020a0d1fc27000614e216713c90830643c620c210af6934caafff5b212dff826a28fff1dbb05b388202b7ff7dff0473878ec3f760a710b3887f04f2417dff859e827743fe2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5b04ad8756c3e160c8b0f458752c12560cab04d585a6c3f3616db0ff585e6c2ed68bd1051d833ec3ff61ec70fb38765d88620c550569918c43ee608dd2ba9710c7afa2178f60188595560620b8f333f87a542b621e354b6891e4360631f732ba9823748c6216f92cd7700c63f92b7d1046a820543c6a09950f4a826a4171e15a95768878a36fa30b152f5775f4797a2d1a105c78225411aa08150f1a82e54aea608dd0449918c357a308151ea672f462caa476ec5e8c7f24187617070f738ef042acaadd10bc7b3b442caa667f3a0f820a415d2e050d6e8c7cf4117a1e2538d7b07442caa667f2fa782de43ab21f0305fe8760c3cfa1ea30f5a8240c3ee652dec4e8c7cf48d3e0b790bfe877643cfa51e30621707463f92ded10f149d1bddda1ded1d76885a54ccfdeed1bfef82e3b5da30c953dfa73b46eb42178f68d0adb46112a667eeb68c570d8da196d184ee85e250c22153ce368eb684143a4f2efd68ede4410edbad18fe48796c2ab61f0b0b4585b2c11961e290f7887d23a5a30d05346585ec3c5a30c0b12c687cab85a31745068260b4617ee1f9f2ce76f346132e17970bed854ec16ce16fb15fc633462e5aeda0fa68c28cc2ee21f710bfb85f2464aa36453323825ec3fda17db05078265ccdeda8d1b797a144391a30b9918859c3e3e1a354315868c25edb0a20b7ac868c2e64c2ade0d186848b35341a30c3b28d7703462b86a1a0c068c26fc3e5a0c7edfa8d08bc1179df518519856cc3b66f75168a8a55442cfdf7518577a55442cfe0b450605acd442fda0b6545a89cc042d361d9b0f858562caaf2484ec5a8da06c5a2243ced9a8e4545a6a36faf06619cc042d361d9b283987c2c2b160a3b0f258262c2e4e0aa7168885ac414a2087512f0655461816e551fca89cc058aa328c1168896d3bf2a3169b04cd8766c3e16168b0ac58792c1396098b16889a54ba2a31f2d48a8c76fddb4209e16a888ee9302a30aef7f28e3944145aee516728859fbdca30d2d2aff876fb9ca3092d7cd06394768a21f8d0f988798d2d420aad0edf85d4c2b8641e30ff685dfd9e425c5104bd855ec16f617db041d878ec18ce0bc70fd387c1c3fce1e23067c82be415b2dee10ba087eb418c21fdd0af66d1462cfe1f317cd065146117a1f35045a820fc2a7e1ddf3ce78277bb0a317db0f1d82b9c3e0eef90e428c2f6c127617db0a9d8341c13ceef90f028c7f242d960cab04d5a42443c51bf91866e85bcbbf2308990b4c826a3df2308bd23c48e63c15f18f9185f890223ef230c0d04f66de472f22d7918ae1ab6832f230a33668885b943bca0be50ff2833dc179e1f5f046f82b7c16521f290659826cc141615c30448823958723b5915e888297c83c61fed0f2f8dc955b231ec736c4828ec17e245c8dac8c28d5db4273c70ff68797d2e221f8d12fe978b4e5561e5b0ead87c2c3d161d4b0655826ac2d361f9b0bb585595f92217db05ed87cec15ce24410abd875ec16f6083b051d878ec130e0c170bdd87c1ca17aaa9105388574493de1eef194e829bb55230a6f6548c22f4e67a1605048285d042db209b104c482ff4137249f0fe48c7f2419761dbb04bd8341c3d0e0817122082f242f9250bd0fed824ec1312158905f8820ec2a760d1f04dd85e1c3c2e09e7044abfc45c122d091b60fb4683212316f93567782463dde40bd04d88241414ddff11845e859c414e209d10b98858142db20bfd055c833e487de0b84cb88c297c18ba0cad26e18237596220bdb0bed876ec2ce20ad1053772c4648821d7b051d8c5442f761e5b053887c2c2ba21deb040d9b6a37a230c5d5e08928c5da230b67269e87d9b9a239a1104489bcbd4a21b5118b8591bbbaa23169b04cdbd0443b35a511dc888570d0a2308e50fa290c5372230ae52b6e9424c3e8a6c5d2a1872446c49ae1110fed830ec62161edd7b08784461466624d05ed830ec621617db051d82ec43df60cfb0ecba668418e5f611841d828ec2b6217fb1360a984619f61f676cd06184614ba1fdd2898833542c319a11845e828cc12461f23065185c3c2d5e175f0bff855f43efa1f330b5985d4d8821bc118fc68317511c19c118a9e8277419da09a90ef8821b3e8231f0b0b458562c3c9609cb04c5a9d83882315c37570831fc83c61fed0ebf822443cc608e53651971459e42097b0abd875ec16f617db041d828ec3c761f7b05fd8581c3e8e0c670b8b827ec180e0b4705e387e9c162e1ec70fb387c1c3fce1e2372f0859748a6e09a90b44827755bc21f45057c833e5bbc2081904ca980657dc217b8eef0c58643c6a33113c906b78613aa0a35051e858642ce27921041082be3cbc39ee104ea82f54146ac9e10538824f4183209a93050823bb93c3083d70f0ac783e3c31d652d776c78615f2dee10689859b3c3c31df105f890344135279210b0c6fb862cc20becef70c78843ee99ee18a9e87d1413ba0af9067c826a43be2fae10f1a87da4618a3fb7065c87e53f5c316153a50857643c42166cf570c317569c2a2e16ad0820d4146a0cad2e28931cd9e41a2e186569893417b60c3b0bed828ec114e0b67067d87b34127a0cd119fc6d387bb421d7eea70c24d4186e082f0bcf820fc2a7e17df0ae187fb49e5d98e185199bcbc18e67f850ecb62387c6c20cc348708570d78c190e1c07085e4418a215c360b060386117a0a3357b087bf42f661fb36ad06bd86117afb610f9a822d42f3e083f63b08570c13bda7619ca2acd838ec31f2d145285a33f6c315c365b0bad84ee660abef5b0e198410becfa0e5b0c58bc8e9e169130196cd861562416905e8944cbc6c30a3356d0aa5842b3a08b70b0785cbc3e5e095f0fef820fc19fe16ff0f3f854f416ce1f670bed828ec17b61e274cb0a9984157d99618f9691be482e5a961df3085e4418a21557046b85f5c146e17375330b0586126e08750f968ac837cc3b2610b72833dc179e1fcf05cf85e7c11be16df0f2fa198410bea661f6d087fb4cf2d86618f9685cf416ce1f670bed828ec17b60ae70f1391be4f3a5b261845eb4185d0c2) (ReplayFast.packedGroup 6 0x9790db24ee9243da6175b046d8f2d43e16168b0670ad443749317ed050eade443e9dea49ebc8878db549315c360689cf1c2fda1fed7d68ade44b8428b713f279422c147672ef1460978b43c9e72ab12fe8796c12b61d5b0f858322c3d161d4b0655826ac2d361f9b0ff585e6c2ed68bd0d424c2b1c3d8e17db051d82f6c15ce17077024cef04e35da0498b8ea43438093bb7163b86012762120c7effc4c7cf44c021f6305c187ff43cf9af8984568d33b9f1371bd0ec263e2612620d310ba0b42241351978984cb8765c2f2e17db051d854ec12f60c3b0b7d98934c649ab898ae8927bb97131fff784487efbe7130b2d0f8cb1543a7131fff047285d943a9e0a9f060e9582bfb131fff64c48753c3e8ac58929df95224b49e0a27049385f6c3c761f7b05bd9426b8b130bdb0bed825eca77e0bc93f7f85f23d313153b04f393bdb93131fff0b169caac518265ab12fe8796c12b61d5b0f858322c3d160cab04d585a6c2db61feb0bb587d154d121765054fb9a26112a7754d344c22f4daa60a3b0bdd833ec14e215d15e4482f6c127617db0a9d8341c144e09e7277b82be42b1a1d8d04c19ee2379131fff13468207caf5e0a9f744482b9c2fb60a27424487a342fea1741152a85dbb09131e750ba0878c4135215a970287a2269dee71af3ff99c5cb11131fd570447c227c612a088d844c5514ee4dd0898eae85fc4f391e089861aa022341137c336f84a0226daa6ff09851d833ec9a2ddf09b6a9828ec2f76b5095284824ec2fb6153b06838289c13ce08bd277b876342b1a0cf9063a9bbdb36133651060e85b2c3e165c58c584c30745a22437926159513c42c9e3098bea87f551a120bdb049d85f6c2a760a2704f393bdc10ea1d8cc684daacc1476b5098bdd833ec14e2487329d46942614e25fab29d461427d2121ea94d046e4263b1a158d063a9ee23d213c909061a9aecb9213f1093b999e6cbe2130a3535d96c426117a0a330fff87c8c194617b30fd9827fcf8e6f6096b0467826170e17870bed820ec11f647fefb04c28d4aa55b6098aec87de3ac130c5d74306582617b6719105e485f24dcfe0a353f7f6e826127a16350f1e66827c4121df70bcf82a4528a2478f0b1a8c094bae592098b48821dbc4130a3367f882f943fca16f70fe787ca413660b99338587d148556083536a9828ec2b7617bb0eb387d9ca7520a710fa8a40242fb60a27062e821d4127a1e8d2455bc2042e61900985ed82b9ddfe21741277b8349c3f42153b0443833e3dfe30bdb05739274b9fe308bd52f8859643cb209770bc085df418ba08750548aafc42c6a1fd5061a9b904bae5abf1a559828ec18f61707051987d1416f20835047285cf416ce17670bed820ec164e0ca7060b85e3485367d911212879cdcbe195f1857685863cbe31ff1108c697c7f3e2b9f105cc9e6cbf3e3d9f15cf8c2e64f455d9f1b1e9858d4bae60a3b061d9954b13e30a330fb38765cf9de3a20c8f8c5f242af6083b0fd382c5c10da0a6d052e8344b3de30d0b1100828f4132e17db0bd38345dade30d130fd665bc63c160d0b3f9969bc62a7a0b670bed87dec17f6434eed78c20d4696d9af18519977456ee1aaf1e978a83c565e2f2f1bf2f93cbb65e308e5063b74bc6117a88f10ea085dc43ee20cf10f3b831dd41e217f70b4e8772412f6157b0bed820ec18ce0ae70fd3b83c417a617d3058987c4c3fc60a6d0b3a8283ce3e20bfcc478e03c49e5ec0f15078822742c9de0f184968dc0b41e3172d2d67703c62c1a8f70c078c20043e7a1f99042c8316414b2082f4bb88263b1ee34f2f0b4e9f6036ee30c3b32a9946bb2ee308e5184e79dc610024c210f9e71dc62d22169d218a7edc63e421738ddb8c570d96e2169d04b77adc63e260a955fc872dc721a2096ec5b8f5e4502620a450b22879142eaa0a550aaa8570c9e5e0a1d56b8a35c59ae21f4ed6b8c763d9ae3c911218a635c7aae2f571cab89ea4c169dd571bd4982e3b2ae3d47172b8c22f4195a3bc104488793c17b61fdb061d824ec2fb6083b051d854ec1a0e0ac705b387e5c2ff60cfb0ecbac4c413ce178f7138a99c42ffa1ea30f5a82ff4157217790eac8304d7761a671845ebb1c417faf2710f9e85b642ef21dd9663882bd415260c42f938c7e6c3e161e5b0bad959bbc4e308bd0519a31c5d8e20bfd068182c0c815a363cf638c7cf43b06cc71ac77879f318e31ea306099574c3ac5d471a18a832b43c9eabb10bfe87a8c3d6a0c135fd8a26c4736ec071051d85c1c8d3e1d59048185e6c1916095b0eb1701c63cae66a70f6e9beb37f630bdb0fed830ec2fb6083b051d8341c158e0b670bfd833ec3b2eb131234f85e3c3ab2bbb1848182e6c3e1616db23b76aec63e7a08bd64d882f6c3fb60c3b049d85f6c10760a3b0a9d8341c158e0b670bfd833ec3b2eb13104f385e3cb1de1e7d0ec182bd415260bfd0b6c82de43bb20c43042d85a2c13b6476ee4d8fbac5136389313490828ec3ff61f67335387b754c22153d069885ec50c229eb18ba8ab2c3dd63ceb10f85b32c39d631f3d045e824ac2d361f9b0f3e8760c15ea39b70f818340de5620a3b258a9461c11720c43054985e3be56317bb067d87fec2b0e1f673353b4b443dba09b10ba8a98442a7a86115658c2e242e81ccb18f2d8758c2d46e4b1051d87dcccd4de4b18f9e828cc1176170706238251c198a9b317858879f43b06a7311b1e7c2c6117a0a330f4d8322c1a56166b28c387dcc18e6a7311d0882ae43c861643056c9a6ac2e82178f6b98c24c411266a250f3069cc6117a39b7258a82c0c1972a5310ba066cc6132e15970bcb85f6c1076153b0edd87a1c2f0e16fb4698b0cc6117a3a11055c8290c15b217410498964cc3bf217b0c698c22f4736e4b150f81832e4e49ad2d0d298c7854815a557d5cd08295b72631f730f4995d4c11ba09dd100a9b9d312630c3b1de09a88362631e950f1a8e8b413520d314b68704c61122a8d0c098f5b456f22fad10eab87e3c169e1f4f05058570c51824f2f06568793c3f721f4512fe978b4e556)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c0739e3aeaa411ca097b0abd875ec3fda0cad0bed820ec14760a0f0fe38319c132e165705e387e9c10ae1ec71100bfc6419aa35a30f6e93ce5ef21ff198519878d4172a0c73052e9de243eea086cc78cc22f556321e59066b85df415fa158f27978239411221fed12d2930d57b920b2ed58cc22f5aa3217910fc88214416ae09d70b6b82394112217b10edd82eec2f7617db041d828ec170e0ae704c385c1cbf85d519a797b586412c208911de087e3c171e1d8f2e109422c17b60c3b0516832b4176217db051d8793c3d0e1d971100b95c42baa6ff70abcb0b44b1de16a30eb18796c3e16170b48747586751a21f8f05c78763cb842b169041a82b542baa6ff726cb878b43c9ef1695f74ba7a54432170b6a748222b4433e6e9460c85a6c3d361f0b06458796c3db6f8e90449ad7a318331f3d045ea37a43fc60c130f3e8760d5bd2e01905fe82b9c3dce09e70bed828ec2a761dbb0f7d82d9c19f6093b4e74780662db2afe905ed85f6c16ce153d0f6e9ca6c3b4632a4d7f4c798d37d21edd394d8768ce122a5310fcb85d042fb60cb9049882e1c2c2e60becdf4c54f416ce1767047385f6c10761e3b0fbd82fec130e1fbb7e74826a411a2609b0bd88f004130ae5e8d6f4c29743ee6729ac6f4ed7a4aba6d5e8daf4deba50cd1d5e98f9e82a4cff79e5e985b385d9c2fb6083b0fbd82e1c13f65a1f04227a7a6132e15970ecb85e5c2fb6083b051d854ec3b761efb05b385fec187692e8df74c21ac18d61f0b064585b6c12b61f5b23b7828ec1876bae9427479ba70dd20a3b0ecba33a30dd30c3b4674aeba6132e15970bcb85f6c1076153b0edd87bec16ce17fb4974c5bed39d2165d0feea0ba61352fce98698858653d6217b0ce74c54f413ba09a9046889b8b19d390e90b4d87a6da9d31f0b06458796c2eb61edb4274d1ba5f1d31fe3046987dcc2de6729b0eb18237414ba16a30a9e95504e12190e9840087f243e7a8d6904698304c3cfa0af579b482c342dd61eeb0f858322c3a9616cb053587e6c2db66c710ec59c7a4864a09812b18827142b8a1e290aa885f03e6d3080104da82604e3d209390fcd8216c18b61f0b0b4587a2c3cb60a1b04b59c26cd1f98d69840087cf4aba61d630f51879f415260af504e985d6c19b61f0b0f4587e6c2bd671e9129282c33e2d3bb291f056c5a702d21e2d7ab89f1045b8a68013b20605a613aa0bd5068588804132e15970ecb9d3bc2fb6083b051d8341c3d0e08170bc3830ecf18d866984009333cc8fa0980ed34fdea43aae0877046782d5c3f1e174f0ac7831dc149e9f49279787fb4b8421e2d76d0a7ea43c9e25fd0fa2a81a554920c6537fb978b4e5561e5b0ead87c2c3d161d4b0655826ac2d361f9b0b6d85dac112a8729333f8ef0418760a3b23b7681a644021d97051d830ec778215652d4f67ea6195a43d357d4c7d147782769b39777dea73552f3290aa0875043ce217710fb8823c419e20957057b8223c3d1e0b810f16822f4113aef4976d0aeaa4195a080f14608dc0ce556f1e10f2d87c2c11ca4c07044887d1412560cab04d585a6c3f3616db04bd855ec3af60b7b0bed820ec14761e3b0b238265c178e1fa70f83888042acaf6a9047b9a7742eee16f922d787f8c11a60a6d44e88260c3ee9f6a9844a91dbb6d530a3304bd875ec7c8217db051d87b74132e58a0dd54c23941122f4d0cd54c790412821e910bc887e4410a215570beb856dc3f6e1e2d044ebbd243fda17375a54828d4440209970bed876ec112217b0da54c22f43e8afb290656874dc4bfa72ab2f168796c3ab61f0b0f458752c195609ab0b4d87e6c2ed608e5044885ec43b760bbb0bdd85f6c10760a3b05c382b9c130e1d7b0b83986cc2b121dd70f328225480468729e84887f23f6530c715d94c28cc3b761fbb0bed878ec132e08e73b7b7cca7e452da296194a38a413ee1d9f419470ca63c5aada0c194c22f51c5208b5055a877f42a7e1f810b2082df419fa8cd133cb85fb5a9c208e50f3187d14112290c958648ba0414761d7b05038241c2e0e17e7261a9114417921e230b7d8562415f2153b0bdc857642f2e50fd18de9d9031c531e2d77a485fb4117a08e55bc887964135e3c20c314c7a6c19161edb1a58768a6117a09fd0afe8227411221f314b507c8a6117a0a330516ba925085209fd0afe8578c3bc60be30bf182a3c19be1d7d047ebb684e78e17ed0448a50a611ca1f4540a8690a6106a0a3540a8610a7df92e7c9041a888042c7a09970bcb93cbc2fb6153b0ff6825ec2df6bfc9045e87cd4156a0b7d4f786ff279a220b2f044891143df9308bd0b7e87bf42e1e175f76d09cf1c2fdab790f3e4fef242f9e1d9f044eade43f79308bd66e4859643cb216770bbe82bf5db4273c70bf687fb4165e08e50fa28224416f24c355ee4c7c1c14761e3b067d82dec88a1cdc9845eb7d243e6a08b5055a8590416fa0cfd5fa485fb5a9c25e2d047287d14112290c95864acb24160aaec90fbd823ec19f617db041d828ec12f61e07261a82f242b1217b8d764c798c88a2097b0abd82dec2fb6083b0f1d8581c18ce1fa70f8387f9c3c460cf90bdc856243bda09ed0feea7043659315ef0ab2879bd89920b150f4a876542e3eccc904bd85f6c3ef6683148f873326179244510404833ec14764c350eeca9326112609a4e264c28cc3c6a1e150fb98d68c18e60a3b0bcb875ec2a76f0c98b7d9114361930ac7506487b1b21930b670fb3a83262fb60a3b0fbd875ec88a1bf49844e93cbbbe93b7914fa4c5fb5de931f3139e36bd2617ee1e370b27826fc2fee162f04ef876fc10be09370fcf876655a9209457ea489e9566921565557885fb5c291b3498516a0b4412c208e5218a855942fdaaaf0fea4c88043b2e0a3b061d897b4de5dad498fa2bc525d292083511008265c3b2e17970bed828ec2a76097b061d85becc49a6dcef4a4c2395e5e217ed04489fd4be2930a2d6f2485fb50292e149847290c548c9a7e4ec0a4c8804de5e464d0ecb779261122412f1100825bcbc5e7b1b215d7d9262fda) (ReplayFast.packedGroup 6 0xc43047a8912b07f308bd04cb8565c3b2e17db041d828ec3b760d070bc3830ec3dcec331146aa6cc34bf3169b0f4d87c2c19161e5b0695859ac3db6dcf9051d830ec1176170706238251cbe2e51870662822f414661f730eb185a8d36620c73539882ae4742216430f2182b64d35617416b9887c7b0df31d490ba4b2be43f8a16251d5b8234c1349caf98400875641582469f0bfe8336325f30cc3398097c5c3d360a3b064587b6db9f31f734e7ccd68c3d2a74cf0f8f733e619ba8628c67ce6de42c9df4f9854a82354182a400cca7cc24d544f209ded27cc5835e1f1c4f9865582aac2d561f0b064585a2c3cb615ab04cdbfe2311f3d0f9045e7c3e6117a90d1687cc7cd4116a5e0d1c12683e6128a0b2d0f8cb9543fef31f8d42846fde615b216d1304d67de63e7a9b790fde87abc127e0bff0ba990c5544f20cc30f5fb0124be2e0a3b067db2145e1a19b798400a4de43d0217990417876bcc1a6a279051764de74cf2ad79049a830bc9b2e60d30aef87b7c1a5a5cd2f6bce89e43c6dad79845eb25e43cb20959057e896942e0e1f07051d878ec16f617c90ef88d404956a0b95613c6a5e6c1360acee4bcfc5e544f28478f8bcd8e5cc1a60cc32f8b828ec2f760cfb0ffd82a1c3f0e1ec70eb38245d44f2096f59dc82e543b2a66a725c2971442fb9a679845e828cc13fa15fd0af18778c17c617e305db82cfc3afa08fd40a86c9e63e7a1ea30f3e8564ce849a2798b06a96e384f308bd0f2c82564148225a5068387c1c2fb61e3b053d87dec170e0b7b0ec2986cc88a20d310524611e6bc1a397efc3cd4ac585a20a3b04c385c1c10760b7905dd85b1c2f6215850f1a641e618164204f03cc28cc14ba165d5e68831cbff73169b0f858796c181672aaf7dcdcaac518242052bb48796c12b61d5b0f858322c3d161fcb0675877ac2db6179b0bb5baee797726cced5dcc77e43ef1cbb9842a97553177322012ce5a05a367731e350b0a826a41a62e5b90bd885d44100a767f149282be33b730cad26659ff048575cdb99eef834c4167a173d0f6ea1a632b73096538ee796e6edba3dccd2dcc20043e7a1fff0ba98282c2b86f4b90bcc87e6410b20c59052c85d5c11ae0a770f3b8773c179e082f0b97822bc2d5e15af0ed782e656572098f05b28287535720a450b2282954bca616cf06678ca8c9e968168cd5cc7d14199e5e53041a93d2d02d23cc8d95cc592585721e2d7b24855952ee1c2b98522859142aaa08910b678333c11ca309d40b485fb50a21f4b98f9e87ffd9e720ae30b7187b8c2a661db70bdb8323c2d1e0baf056f85cfc15fe17ff0affb7ce43e9e1d997f9c99e5c2fdab339399c7fce6128a172d5b2477ce616ca0a1d27f582e649e5dcf398fffa4ce4124609b70f8787abc3ebe093f047f82ffc3dfe9b395aac82d3b367316490ecc87cc4cf2e17ed319cacce70292c911546864ce63ffeb55966aca7565fab29d390654b55641a1d9d39851987ffd6bb2099d0ace8767410e61f37045b87cbc107e1f7f067f85bfc11661eb30ecc87cc4cf2e17ed0ff6879fc3c5ac3d90bdf87d14117ab8390b2287fbc16de08910472bb4442a7a09d505eab08e417b61fdb0bed820ec12f60d070ee385e9c1a2e0827053387c5c1792158904c4b88e412fa3a116f70b5bc3c4731d53060687bb38473244104bd855ec16f617db041d878ec170e0ae70b0b8261c182e1f07285eac224aafa43ef0ba0824c52001b83992fe82394bc5a72ab0f2d8756c3e161e8b04488752c195609ab0b4d87e6c2ed6ed1126e1854f417aa156559ec825ec2af60b7b0bed820ec3c760bdb0f9d8321c15ce0987060b87c1ca17acbd95b689d97b97b30b0504fcb2a4416ddb3d985e485624193e08954394999fb87b30cad049e82d9c3ece17db051d82f6c3af6624d122085f54dfe5b5d98fffb556413fe1dff065b82adc195e1d5f051fb9564cf2e15990bf687fb412fe1fff0f3187d14112208e52e289b28d9e42548904bd855ec3af617db041d828ec3e761f7b05fd8321c13f609a70f16b6b642c8a69b16dac8207bb5b308010fffbed64103e28c17bac87e34bc5a31510f2d87c2c3a961deb040d85a6c3f360b8d5a6c82f5419aa536904d485a25b1b1b4d9d26c826a43be21d5d2b0d69366100208e9049485a253eb2d8d9e46c85744f24268e50be6723663e7a08bd0bd8858643ea208dd0ba082f34cf1208f50f3e879842ffa7f16cfacc7ffc162a0995054f87994e83df7598f318d1043cb61f0b0655826ac2d5aab8905387ed663cc6268d6dacc5ab566b217b10698a3e2413520bd529b46cd663ea20ad1066885d043df209a90eca936f3fab31fff0ea78553daab19d598fff8257daab2155ee6acc7ffc2c1ed55904876d5663e62c0d0eaacebd241732a558f2acc251519a1a5598519bd1642dca1de505f287f9417ae1fd7067b85bdc3f9e179f046f85b7c16521f290659826cc109e089d389987cc4e78e1fed0f2f82244117acc59041a878b5872216450f77829bc9b7ac25905ed87f6c127617db041d854ec1a0e1e870bc38279cb17a16d926b48581384b324410ba0855ec5982733cee2cc341c3d0e0817285e8581398b308e556c89b0f3e8b308bd0519b69a4148a16450f228251414aa1e550aaaabe65573209fd0afe8578c3bc60be30bf182edc3f6e1e8f0ebe823f4119e73c70577822442fda08e57f286be66117a0a330b7e87bf43e4608a30551856dc111e157d0fbe85d3ce78e08910bf682394ec05ab99845e828cdb5321f35045a82ad42c6e1df705be833f4149e67970af7879bc2fda08e50448b5384a1fab0c94864b5a654b32e599852e8d8f34b330a330f31854f43dba09dd0639878543c6a1e950b8f944d413521f7b0bed825ec1a0e17a705f385f243f5a1e23057887f8c15f21d590b12821ac3e160a6b666475a66132e17970bed854ec12f6f0c8c34cc28cc14ba165d11fc76a673e92a299494caca6582621d57043ba3c6365331e910aaba3c6325331f570b3ba3c63453317710fb8833c417020c41063b85ddc3aee)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5ec632c2a44155a1f455d0482d9c3ece17db051d82f6d0d49f8658fe4b66943b867301056187b0c2da60cd30b4d87a6c13361f0b064585a2c2e96086b0ab5834ac2cd609cb1b28a8e954f4a0a090aa4878a4182a08d50692830934f4b080155d2821542d4a09a5056282ce43e421f48d5d2c20043f9208d50f8a878a43de21f49223e9db3b474b171539808334c2d361e9b04cd87c2c1916168b0ab5856ac3db609cb0b5582355cb4b1fc9060a878a42df216f30af483213b34b730104cd85a2c1396365144d2c2255e34b1fc9398085a6c3d36099b0f858322c2d16174b0ab585d6c2cd609cb046a83054c0021e28fb52d78641991b6a58b8eb1a93ad4b0bbb1660955f3cd4b4ccf1e0a976038d4b0a91213761a97554a08bcfd52c22f415222e81051d830ed554b17070f1387b9c87edf2a58b1182ab415223881051d830ec2e0e1e2774807f296117a1fff05a0859643cb209590aac8335c12ee1fcf0f97832bc135e17af0bc0829042efa0afd60528330d44f2162f0b8e82ab5264a17d50fea9742cbaa227c10fbc70297664a15650505a89e42c5ecb25559282ab5264a17650ae7858b4cb5630c139558796c3ab61f0b0f4585b6c2ed608952baa7ac96f3de3440d592d1d3d3a49cb258ac782394155a9324d992e89e42e3a162ec992ff494146a0d0b0f05a89e4e79dfd25f69282e64d86698c4ce92e6824125ded2585cc87d15fb89cd25845e828cc3cc61e73044187e8b2a4b08010fe48260413e21f490404828243c5216310ad4855442cd2082d0bce823754de1d1258bfb87d15a789e1258f78859a3424b16910ea7704962ce20a711fdb9ffccb6fdde258fff85925804a0a2d045687efc4bfa0c910acc9caac3cb61f0b561282b943e8abc255112826a5644a097b220485f6c132e4bd2d912c5f2417920c897612a3e43444b16fb3712854ec2f2e4bd2de12c24a42b527a697612e5e2497a5ac25a9df87d15484a94255068b2094844994258fff9cdfc153da4258fe487ffc2b521e29541282a7c3e2a83c5333f6a096d7a2c82584bd82dec2fb61e3b05ed82b9c3e0e4ef738d770097778a08e50b489b28c3e8a9fc58b38829c56f8a17c905e49fbfc6619b7c584bd82dec2fb61e3b05ed82b9c124e4ef72dbf6ef17bf220cfb051d830ec8df28888e5e2cd9456f098bc58fffa89e42d7db3c5aeb9927e3a78b17534c6264f162b5616ab1a6068f162b1e08914fbc60f161462e050fee2df93c14760c7b0f3d8251c2f8e0c2704338599c784216496a62858bc146675cf39c78330c9e5e081d0597bb315d58ae079063985cf42c260b670bb3b06842fb6083b062987dec170e1f470b0b8261c10ae43ef536282e143b2a178504d487ac552f1a6c5fa62824a4159e1e15157087dd43fe26edcf562c28cc16661edd4a6282e4c167a0b670bed82e1c2c2e1e63060682fb43f120be90bf494cc3d98b09975e6885f6c2cba371efa62c26a43f2a76f4ea62c588ce71d94c58bc9856541749a4c5e27c87a6c2df20c8b0ad583213b18b16f91b6066317d70a096163c2a43142b3e1d9f513ca5e143f3d90c584008282dbe8a1e810417a89e52f0a0a2eefa2c7cf5ee8a0c7d0b9fa89e52f0a15befba2c7cf58e8a1fbd049fa89e52f0a1ebee3a2c2a4529f2cb454da2aad142bbd9b45d13ca7214117dab4586569e32b968b1f8d71a262d1610020c8176bc6cd1610021681513c82fdbc68b1fb976a2820dc3dbe08910ae18313c143a5bcaf6a2e89e43c6e0bf704488ef042c9e0bdb0fed830ec16ca17db041d828ec3d0e0ac705b387e5c2ff60cfb05438765cfc9e162d05d8be1149e5e0c1d3677b49142c8a0b55052a879543bde096f589887c7cb1de476f0fb985b6c3db615db3f7287c2c19161e8b046e8772c3cb6175b044587b2c2c366b6ee922ca3046e0625fd3955bfee4cb561e5b04ad8756c3e160c8b0f45824ac195609ab0ff585dad088a0b055898bbee43e3d8445e842877bbf08b73010b4d87a6c13361f0b064585a2c2ad61e5b0f6d8272c6ca2af8577c2827e43ec6096f0b51aac1465de0904f7c2f6c1412ddaf858b22829543bdedcf904b76de16183a50cb0f6465e16155a70f917649f93b8f0b0c2f513c9742bf70bffb90b168a305c5a26aaef5c2ece14185ea2790b1782ab4eb9db3858400a0e143d02082f513ca4344145d8385840087cf549f294f978c2854d43a6a1edf05058570d130a0b65050ea66142c8a09ef0b37a76e42bbe0d2d251c666169ea6166f06969565c2bbd8985c2888313be30b0a0b513c87afc3c6e0bf70adf87e7dc20a90850ef7855943f72d2850b27a144576e20cc339809a4843d36099b064585a2c2b561edb0b5585be4152aeb710642832fc2ba217b10468951e3a50bec85398085a6c13361f0b0b45855ac139636517a7c67216195a58d6f642d3cbce3de28c11b818c304d9de08e320ba8796c12b61d5b0f858322c3d16092b0655826ac2d361feb0bb5b4215c34208bee842d5ebcf8dd9085858298cdd19f20b650fdc858b412decb0506619cc04be2e169b0f4d8266c14761f0b064585a2c3d8e156b0f6d8272c6ca2db05d5828235557a29cf8d582c2c54f131cb05845e93cbce5564a612bb4996ac840a30c13677830743cb6095b0ead87c2c19161e8b0fe5833ac3bd616db0bcd85dad520a0b15044a97abc3e3e0a3b045c97c5cbfde4b14d482c2354182a4cb1058987dccbaaa33a30f8f78416117a16450f2282d5414aa1e550aaa877bcc66e096f467ca4be49e5e6cef78b4858b54bf2ca0544d882f6c127617db0a9d8341c13ce7b1d057c7281707f2c405051d85eec19f61ffb0ac387b1c3ece0917589887c7c14661f733a67831cc6b4643ef0b6d878548b2e1f0b303a8796cbce9c4058519830ec2e0e0c4704a3833143ee60c73052e9f2dd5ff21d630f2d8256d6ff21f0b0645824ac17560a6b0f15831aca30e86f8d7fcc7cf42d461ea332b4a9cc36ff31f3d0f2d8556c3e16168b049587e6c2db608db28c385bccfc6209d3046eaeb44182608090f3e9a7743b06) (ReplayFast.packedGroup 6 0xa335051d87e1c122e60bed19ac22f42e0e1ee7277b82ff42db21f78ce9ac7ffc3d360c8b0f6d8224de7ca16f304bf823742fea0b89609a714d63ffe73010f4d8322c1a56166b0f6d8f0541126f3e50b798269412fe08dd040485fd5826bfce90f308f1143ff5be35851987ffca7d2e2d5051d85eec19f61ffb0ac387e1c3d8e0a17048b8765c9a2e9c35054fa9f54e6021e9b064587b6c3ee6089379f2831cca55a16f304bf859cc13aa08dd7e74abb5413519c35851987a541172d0350599ba0d41a6209a90b0aabb54fcea50bd0f798341c2fb608470b238960bd06b0a330bd882114a71e09f30bfca6bc3a06b08bd05198798c18e652ad0f0a859cd5daa557d04d485d041a62f6d50ec4821141a0e0a630bed8750cdc11a7d58fe487ffd7baa1e9b04cd8322c2d161edb04e587dcc11267e3179f285bcca55a1e2904bf8237413aa15a941746f7561466f5d504d4858555daa7e750b398d8f3ebab1f3d05198798c3b2a0d317b6a85ec41a0e0b070ba885f6c1076174105738779c19724ef70422876142ff21e3504f9831cc14c61d830f3e8304caba670eef76ac32e4e499aed58b0a82344aafa57dcfb6ac76541a6217b10ba89c6f4ed4da6d58fff8753c11ca4b730acc828ec19f61ffb586aa235412fee2d5496ab0b54153d92d5e412b1853c5ab093b74c4b214385ab1f3d0b49bcf9419ba16db0f6d8276c2bb686290f858322c2d161e8b0f2d8246c3e36085b0b258586c3ac61ea3593c87ab43cfa0b092dc262356a9124ef7672a6c3561986c851586885f2417921df104d482fc43b2a1fe9149a67d563ffecf54f7aac7ffd1eaacf5585568557b1eab1fff0f98b3254155a1eff065b82adc121e08af0eaf830fc115a0a0b0fdf855943ffe945506618770ce602169b0f4d8266c2b361d9b0fa287c2c1916168b0f458562c2e96086b0ab5856ac18361edb04e585aac3f56098b6d2a8753c2b3208e544aa822552caa0a9ec4aac7ffc2ede16f94b2a82a7de7ca097f672a8207c6d821dd9067c87c1c3c760b7b67907395696e6b0d16428828ec19f6509acb2aeddc5904a0a3b0be482f2419f60a8934187695610021fc91b28bb15411aa0c150f1485b74ac620893066987d4c756e95b92f1b82604d3ee0cc105127b15610aa27af057985b4c4806277f2f1b9a7db28ab1fff2bb48a3046e0630c13955bfee4c75275b10f2d8256c2ab61d5b0f858322c2d161e8b0ea5824ac195609ab05d58786c163616db063585e6c3e56176b534a87d152d2a365156ca82c54112a0a9f0bb2addc414760cfb0fc38245c3e7a1fff0f3187dcc4f5e0a9524fa8304c103e15a90f3e822e413521d830698982fb5b2b1fc9051987ffc11aa0815060a85dbc2df21e292658823a4112608d30fb982a7c756e59af0bb2addc4103e0a3b0f4a833ec2bf615870f638765c9a2e09a90639878d411a20b5d0b3987da585a20af10eac828932d2b1fff6f128753b4d2b1fff25579aabce6feea95333f9d2bc2c39ea95842a87cf43ffe0af30679978dc13a632b7060987ab42c3a5b850f3e7f2563b86fb84de4ac7c2c2d161e5b04cd9cc04e555cc958fff82ab42bfdf49584499f8c3692be89563b282afb292b4ef74352876342faa6a4f04ba9f813712b17c904bdbe59561a1e895e44ab6f9410bdc8958505be854145a0aad0fdc855941732e51504ea82f54106a0a3506858782c440209970acb8765c2fb6083b051d8341c3d0e08170bc3830ec3dce9b154c708593b362bb5152797832b4117effb91b818a304e55630c132d58796c12b61d5b0f858322c3d16092b0655826ac3fd6176b68429c0bb6a2b0cc37c32b81243e3de515c28a8593c11cadc14c28af70542eca1f1f7c3293cbc183a0cad045fbfee45182907939558c304aed265ab608ac796c12b61d5b0f858322c3d161fcb0655826ac19d61deb0b6d87fac2f36176b2bd7baee38c2b17c932e882f23f42bebe56df287ee416ca9c15045f82e643e8a43d357d48ef04d9de569b279788805f0cad1250bb287c7bb82b27a569e26705617321f454c0a8330df0ca1f1f0bb2b4494440209970ecb85f6c14760d07061d87b9dc0919815a7979b3bc62163bc138f78a3046e0630c11b289b3bd4fca7f410ef79caadff721e5b04ad8756c3e160c8b0f45824ac195609ab0ff585dada109a7e5dd94829c42ba2eb2566dc877bbb7cbd3650582ad793d7cbb3e50fea8766596ca164ef9f2c264d7f21b3e5e3528593c11cad125044887d152c1238c539b96f796117a1fff0f9a822d42f3e083f051fbd79617325e0edaf2fcd958eca99e548b299c2c155acc650fc6b73941416e9e4ccf2c7d7d22c9e9e5c868828cc3bca0be50bf287f9416521f29065999c2c17320aad0fa29b54c147616bb0add85eec14e216710ae8858b5f5c9d6e58ec6b049456020a26d372c2ff419f208c30ac67eb962e6215810bd087e8413a2b2e50ed28347c2e2a90e4d972c591c3c8e15470bed820ec3c76dc590b7393bdd7ea1dce5851985f543faa08350bb2b1a943ebe1f2904d98347cce160aad050585c542c5aa0e548728574414e21dbb0bdd85f6c14760ae7277ba1a9321cbeb2552629cc0341cb0bdb0fed824ec2fb6083b0a9d876ec144e0b6704dd8559c13ce0a71059e93bdc2e62f0810ac671d961466099d0ace82e64155a8c6542b2824f356cb1fd565b2c30d4c29ee164f9b2c2b7c15fe9164e9b2ff5942f3e083f25c782a44173288f8feb2e859415228d64eeb2c33ec1476ed65861d87b9c9dee6f16c6b2c28cdb2ca099d0ace9fcfd72ca699f4632a159616cef965a1c893bdb72cb0aad36d9765978d4a1fd5061a8ad0419f60a3b05569b54b62cb16d30669a19a322cb0b996352785962c6a5d72d0b2c28cc3d521f2904d987bbc2a8a670b05cc82ab414de8665277b82b9c13ce17db0a9d876ec1276329cc332f499417b61fdb642885f6c1076083505b38559c167ae2650bee74996653a2721435278996117a0bdb049d85f6c2a760a2704f39db4b38cb4ef73b697b1962d4a71150552731970a12)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0f4fce6d5ebcf8de75b0ece6c5d3d2c121f450477bfb3412f61d7b0bed828ec2f76167105388a95411a27920ff66c5f24d8e60bc8ef66c31955d9a08e50ba76bb37f92a17650f4fbe1944bfa28c12b058d944183a72ab2bb4bfee520f2c114ed66c22f414661fff47a682b8c2bc61de305f185f8c17660bb70fdb82a3c3d1e1daf066f82cfc17fe1d7d047e877fd5e9a09450505a6334145a1f2d0b3fa7d343c321fd50eccb7d44119d98cdf866878643faa1d996fa68233be19b9f4d0b3fafd34106a0a3552148233c3e32092d69a86fd3618babc60efa6c24b5bea19f4dd07ca50a4119daf4d855682e652d418f4d8fffb1dd50e9a16e50beb82bdc2abeab65635261d363ffeeb4d0bdb85a3de6ca15fef5a6c7ffd669a09b70f87a67943dfdb34d850587ffc3e8a888d0b228791416aa0a550f2a855550a9a0ab706878757c2ede081f707a828ec2f760cfb268b9b09cd361854dfe46be9342f221f91042882aa413ae16d70438993bc17321dbb05dd85eec3f7617db041d828ec3c760b8705738585c130e1e2729f48239c9dee158d0ec682b542baaa68d447a82cf3f49b9a8d05cc91fdc3ce2177104ab879dc2bee17290bbb875dc101edb753277831dd109a53e9051d85eec3f0e1ec70eb387d9c2ce20a71059e829442ba2162d0519b3e3481d217dd0f1a82fcc2ff20b854026822e411ed884d8bb2823dd331a16710538829442ba2162d4026c22f5af1a0a0f67c6828ec3c4e1ee74e3273e3614661f670ecb95bdc7441d78d8fe483424183a169341c6828ec3ece3a21059e85e7411bace8d0f7a827d49c12168b04e585f2c18561de97092878a3071b1e270f7393bdc3b1a158d0b5a823d489421f0b0ba585fac1936175b066492fa42ba61ef104b18204c8dc61d4cccc6c76ec2f761fbb0bed828ec3c760ae70f138239c9dee158d059e823d411babb29050783424183a16936746d12843eda1f0b0b8d85d6c19161e9b238069a36117a0b850b3c82ae42c0a0c8305fe66a36146616f70f94826cc3dde0a6f707a82e64147686650bdd93bdce566329cfe46c7e35d91a1fd70b7ba1423d91b0b9946469e8adfef18c8d8bc887e4410a209d70b6b9b5443b760bbb0bdd85f6c10760a3b05c382b9c130e17073cfd622363ffea50d0bc887e4410a20aa9055b876041082d50d0fea820d42baafd0d0438822f43b760bbb0bdd87eec2fb6083b051d878ec3f8e0ae706038261c2e0e1e27047393bdc2e7a1d8d0ac6b0fd418ea1f4d0506824141186b608fe86c21c417761fbb041d878ec130e0c17047385cf4b5e216d6ea86c21c42f760a3b497a694363ffeff755dfa8243c1a1e08af0eaf830fdc1ea0a3b0bdd833ed481af0890fff87efdfc1a1d4f6fc8a7f13fc1b0b65268b829c42ba2a60d6b068330c3ffefa0d550682a7bac1b1fff7ec4bc00412fda60d9b2885b2d792a09cafd06c7ffdf81a097f060ea2694a555aa0d845eb0495adca0bdb049d859d42fb6153b06838289c13cea6e4fe06c7ffdfb12e265398089a35824a1e9b04cd8207c153e0c8b0b4585c552789a40d8fff831943faa17650472a5dd4153e1d4f63fa8330ce602169b0f4d8266c3e160c8b0b45855ac2b561edb04e585aac6ca289a5044a8307419a608d504bfb9695c4ca081f693285dbb8feb1fff69c4bf62412fdbbf5f47a879c42ee21f710454879dc2bee0b810620834a42e529df54d048203b87eb08bd44f8828ec3c4e1ee75c84677d63f1a0b990ab2bd7d42c5a96f4fafac20043f921dc305619cc042d361e9b04cd87c2c1916168b0ba5855ac1a5615ab0b3587b6c139616ab797a823942eca0c77047b8d944112af1a5046a8334c182ae5a50f14bb19414120ac5278665bd64bfaccf5063b8238c3cb61d5b0f8587a2c2db6176b797a85d95cd1208f6f97ae4bd414761d97767a64bd6117a17070f1387b9c9dee158d0ec6833e42cea6ef6f67ac28cdcb323a20e67ac5724568a097b0abd875ec2fb6083b051d87aec157617bb04e8829c5b6ea1730f47ae83d556ca47f6e47ac75cc3f4588f5845e828cc3cc60bf30ea18298bc1eb0c3b5bba683d619ee0bcf05cfad253feeb1fff04ab82f5c196eff7955b2957cd5b420cc37d526ddd63c4e1ee74a4a65dd63ffeb4950eafb2e238eeb1fff0516a6dd4155a0d0eedbac239571299b758fff85d4ddeaa0a450b2287914128a0b550baa829543caa1555664aa7d54155a1eff065b82adc121e08af0eaf830fc103e176f045687efd4daa1fff5f1a87f5415aa15d50bb282a7df0ea0bdb0fed830ec127617db041d828ec2a761dbb068387a1c2bce1787067d8765c13ce4ef74d3a85ec5766a08bd0b3c82ae417fa0a330fb9831cc3b46167533b7669d61a6209b104d4856a5ee6a08bd0b6c82ff43b06ac75398087a6c13360c8b0b4587b6c1396f49517a06b1d63e7a08934638879f43d36099b064585a2c3db609cb3f188bd03f0ebfcb50edd82eec2f7617db041d828ec3e761f7b05fd82e1c3f8e0ae704cb82cec130e1fa70f338305c2e0e1e27277bb1ed41a62093104d485d057ef20ad90b4287de38f6b1f3d045ebc6d53b6a1f79519a8211415b21d830ea185d043cc20d210404a31c43cfa1e9b0645834ac2cd60b395264676d6117a0a330b3c82ae419720bfd0ba0825d42ea2557d0490826359a4a1da30506831cc2fe209a90fae877752be21facf8dac2004117a73010b4d87a6c3b361f0b06458562c2e96086b0695859ac1316aab50b3c82ae419720bfd0ba0825d43e82175104908260415e21e090664ac5943e91aab5845e87de5466a0845056c8750c2e821e61069082024782aa4c8fe5af22d56e6a1f7b047d833ec2fb6083b051d8341c3d0e17870f7393bddb16a17b10ba885d041972bb34ec5ac24c413621741056cbdcd3916b08d10bd8824c42e820ad9605a879d42fe20920e05ac74ec1676173b0bed820ec14760ae705838561c9deef7359e0087de36e6b09a9069885ec42ea217410690832e58a6adb34dd9aeaee43b09db35ce9a87cf43cc61f734638879f43b06) (ReplayFast.packedGroup 6 0x30c158966067781dac8ecff4ec7ffd81dadacd6476a6db3dd3b16ff7c7682afb9d3b1fff0b2482d95753a1f370b97820fc3efe08ff0b7fbea77cbda0abedd4ec7cf43ffe929d043e85adc127e0bff0f7f87afc2e3adbe4c94ec7ffdf93a082f0457a0a774ada0a2efe4ec7ffd7e3a1dff065b8757c147e16bf0fdcb0274e602169b04cd8766c3e16168b0ac585d2c1396098b1b28a827412c2dacd0bf687d15c13a176544d282a7bc13b83ed6a0e68277013a95b8e04eecdb5013b17ed0548b0f337e3b1fb96f8efdc7417ae0c3705db878dc1732b6a4fb8ec22f41466931d04fe8578c17c60bb30edfa2c743e32a0f9718e859fd279a4eb332a962c7617320aad0548a8fb52d41931d85ccbb473c63b17ed65f685a6c3b361e1d0f858562d1dda5800f68ee3075895ae8950bf6acdb597da0cc30561be1942d361e9b04cd8566c3b361f0b064585a2c3d16158b0ba5821ac2ad6175b0695856ac139616ab0fd58262c6ca2ee1d0fa2b3873dc3b17650b8e87c7b9c3bcc1d0f8fbb075509209614e0eb63143bde5f17045c87a5414760cf90ecb8341c440217db0f1a8211c2c8e081506629c6ac4efe69dd0589820242ba617c5066467077f6e20800f60eede15583b1e1d065f730761522d41cc60ec5e7c10be171d72e6750763ffe1f3175f6acdb597da0ac30b4d87a6c1336159b0ecd87c2c1916168b0f458562c2e96086b0ab5834ac2b560c1b0f6d8272c2d561fab04c58d945409289a5054faddc41476fbed040f85be46d820a953e4b7efb63ffeaf890fdf858b5b4a9ebed8fff99c04187dcbedb980acdb317db08010f9e874d42e6a0bdf706882c7b47db1fff0b8e877fb07db0a330fff878655bda1db362b6877fb5bdb1fff52f687cdc2c1e095f0fef87dfdcbdb171d5a4a697b63ffedacd0bf6b67b42e3a1d5eecf6c7ffd53da0b9904876a7b63ffef1ed0b8e8557be3db1fff05cc832dc187e1d4f0505b3bb4153e166559b6bc6942e2a4d176eb28207b9ddbff095bb863bb63c96174b04c5a2c23addb1fff0b24bcbb575da0923047fb5db43dfdbaed8fffb8bb4106e1ef70acf830fc3c7ec8ecf976c7ffc15fe17ff6bb6857fbc5db0a330fffbd3b509da17b30f5b85c3c2ebe09ff0b4ebedb41416936cfa76c28cc3ffe15b305db82a3c19bec8ed0eff613b731daf8ed8f9b8583c12beeb6ccc76c3275b599e8ed8eddbe594d241c8edf07685a75cedaf76d6d6687f7d0ed9e0ed8aa78293d8ad9c0edb5b9b4db52eda8f6d77b6abdb516d9ef6d8b488313b5edbe76d3f2fad2531edb16910ba77ddb62d520b576bb6c5a75b599976d8b488233bcedb16370efb87cfd76d9876d8b7fbadb3f6db80d140246edb77bca169d052766db6193a1d4ef5b6c7ffc3c1ecd2d0fbf62db63ffea124f9b6c5fb5ac59b36d85b2a75b3a6db1691063b64db62c5ab52cf1b6c7ffc2d7e09df04df82afc2fee1dbf4dd6675b61416a2791a689a06d72dad56d0edfa11b3aadb08bd42b6827f54adb0a9162b6c5c75b599856dc256be5b62e3ae894dcb6c7ffc3bfe1d5f051fa2f143e8a0a9161e6b79b5fcda155b0b458236c17a61f132f2f7f9b6bcbe9b094b36779b63ffe1fd5268b833ec14761ee7247993bdcbe2e081ecb36c20043ffe4be90bad87c2c2d960a6b65e2b49b42eca0a9f068485a4ce29e7e192250749b63ffef46d051d85c1c3dcea0d1277b82a7c19f25f17068485a4c3bb254ef040f7d1b63ffe946d3b3b8207b28db1fff57c49caac3f7dc46d8adba0ab308dbd3ad04ef826fc10be0abf0b17878dd375a16450f2282d542eaa155505cc93cbd875a0a2d0656822fddf5a3f256aac7beb63e7a1e1d065f92fa42eb608db0f8585a2c3c360b1b0b4d87e6c2ab61ead36c09fef3375be89561d6828b4195a08bf18608a3051159d3adb9e3825142e5aada176d070eb62fdabdad7ed6e89e43f3dbdadd756829142c8a1e4504a282d542eaa0a550aaabe6b50b5a6797042f87afd735985adb3cb8277bf35b679705fb6e6b63e3a080105cc99e5c3c6e1def6aac87874b0029ead333b85d95b5e21f1f34fb92fa41a121f21324767ab6cb16096128a06bab7855a0bf704ef8217c2c5e1ebf0f1bb8ab417320a0b05b287d14bbd6681b11008765c14760c3b1de09f8bcad3630c14456822fbc55b3f250505b5563855b1f3133cb60ab63ffe1e4104a082addc95aecadd13c85c74126dccadda5682ab544f20936da56e89e4126e0a9175a6792b744f2d62d049b712b613be84ad8b8eaf793f15bdacd490482ab41732c8d1279783074181d88ad850598ea46e069f2d06548223c2feedf2d063bbfcb62d3a0c916d6677cb79c5ad62ccf96c28cda65ac72d0bd987ecc2b6e09bf054e82e65bd9a1f457de671cb7765a16a94716824db765bab2d0b7f82afc153ab494d596c7c75cb9ac89549e682a443b7dd32dde96824dc137e1dbf055fad2559c5ad558de96ec4b5325af52d067f85bfd9a5b154f0b4ead253ea5b7e5f5a96f9735f25a174f0ecc83244155adecd6ce67e4b7912adacd06488233b325b16a90adb87edc16ae169d0648a3d33625bf3896716bd8b5cb9a9e2d5a4a82e641522decd0fa2a18b33c5b0a330ed982a455e99ce2d8bf6a58b31c5b0a9d6b167d8b62d5215b76b16c2a45b599962d85b282f4c3c3a1f132c00618b6117a0a3365e6b6f3411460aa30bd987ecc2d66a27904df82ab5b39a0b656fe682c14e5565e2d2bb4bfee520f21e5b04ad8556c3ab61f0b064585a2c3d160c4b0ea587f2c19d61deb0fcd85b6c3fd6179b0f9585dadff9a1e9f213982e1c2f0e17db041d876ec3fb66bc0ffe6d17dc183abbccefe6c287c68821e5b04ad8756c3e160c8b0f45824ac195609ab0b4d87fac2ed6f3ccfde6c2c2de549bbcd844a9b2d3b79babcd0b7fa89e56929abcdd13ca4f33979b8bc50b06b0f33e79ba27972e6a8f35879993cdda4ab6b343b7da3cd8f98a7733879b1fff04ff877fc3efe8f4d0b5f677379b9a0cff0b7fad2539b9b96a17d0ab67346ca20b6521abbe733cb9b1fff0eaf8237c2dbe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x174b0ee5821ac1496166b05758306c1396098b0b9d822ec2e0e1ee761fe859e42db20ad905fe85d04101a0d210f30826043bea080904f8a549562ca0cc8e1fec2004117a1f79055c832e417fa17410bba87d042ea2092104c082bc43c1276cf0b69833238bfb09310698826c42e821f41056ca87f4be1e73010f4d918cc19162de50b358224c999da1fdb677b1bf43ef21685050287a1c130e1d870bed820ec3c761f7b05dd85d9c3bf609a90b2ea73a38dfb0d07058385c1c2fb6083b051d87dec13f617bb0fb3a98443fba9ce8e97ec7cf4117a0cc304bc875e49e5e6cef78b4858b5d3d2fe7d59bebe3f42d460d031cdb8760d18e21e7d3a1d85a6b89fb084513ea85ec3f1fb0a3373be85f6c3ef60bfb05c38585ddefa0c7321f782974108a09310698826c42e8209a9068285fc4ef561d86f7bec28cc16661edd4df4859741352546b6b52bf3a3cefb1dbb0f7d87a1c16cec2d104d8a2df411f6083b0bc38785d6af98b7d8519b966539d1b37d85ed87f6c187617db041d828ec3b761e87040b85e1c3c2e0cfb2c77a55f585a209b15abec21143ee643eecabec7cf4117a0a330f318340c3f461ff91cdb82ccc2f621d832ba9857441a621e7d046e826a4182615a932fa8fb848dd1fe7ddb3e82f6c3fb617db041d87a1c2f0e0a0504d8876136cfbb27d0b0287a1c130e1d870bed820ec3c761f7b05c382eec2ece1dfb4e74876142cba394cd93ec22f43cc60d031cdb8290c170a0b870bc385f6c10761dbb0f7d82d9c102e08fb0fd18297539d1d47d845e828cc3ffe1e630b2c8796412b20cd704bb87f3c3e5e0caf0f57826bc2f5e177d7e52859143c8a09450f6782b3d44f2162f2e8582ab45d02508f4f04828ec3b0a1707069887de41986518f060e82cbd765216710468826a43ef617db0f4382d9c102e1605647a85cf3277b08bd0fffbf8f4148a164504a2aa6f4168216590f2c825642ab20cd704bb87f3c3e5e0caf04d785ebc2f020a410bbe82bf5264a0aad513c858bb537b08bd051987ffd467a16fd049187c8c11460aa30bd987ecc2b6e088f0abe87df413fe0a1f047799f7417320a3b061d85c1c2fce89311de08330d997a09bf05569ff04653a1dbb05dd85f6c10761f7b05c38261d797a09d505ea82e143cf21604de5ef22f4d0421f850b0a8bc047341ccbd8f3185834d92e1e23040e82c2c3afec8bd639ebbcf42fb67fc1059e9a0843ef609dd3ca9722f619aa1d9533d3a2cf42fb61dbb0f43abb542c0a09a90f3c823eccb42083b0bc37bcf78e7a17db0fbd82e1c3f0a0b8504d8834c43cf279537c3c71cf63b761e870563878d5567a1e05776a82de3567b0ad9040295f73167b1f7b05c3826a4cb4208d10f3cbe1e3467b1fff669e822dc3c1ebd3d841f87dfd3a7b16ff63b2a89e4157dcd3d8fffa94f4147eb53dd13c87ffd879a0a910b5f694f7c7ba82ad045ea24f5727b1f35045a85e7dd27b1f3f7af28583529f1893dd13cb58b410bed13d8ba9876fc3bde096f05cca2ee53189fe3dfe52bd8f59c7a092304db87c3d75b9ce3dd06e8330d6c79f63d867fa0f736c7b963d0ea0baf732c7b08bd051987ffd5fba16fd045182a8c3f6615b704ff8282d44f20b653980826fdf0ca1e9b04cd87a7c1916168b0ad585aad687a0aad55ee82a443e8a983d17648e203687b0a350b1a82ab41522983d05ed85f6c1a0e0cf90eecb40f3307bc1250bdd828ec2e0e1e27067ca0a047401d03d85ed87f6c2fb6083b0edd85e1c14e242730ae88287c2df20884d7eec7ffd2fba0ab70505a89e416ca929ccbeec282d44f20b650ee1b7c74126e09416b1676f763a820ca975eec223d47b9abdd861ab859414760c3b0b838789ccaa6e900f1eec750547bba2796b1685fdb07bb1fff045b8783c3efe16ff76eee97743e6e160f0b9787f7c107e08ff057fa89e5f539a5dd8400a27743d020a770417856bd44f20a2f7f96a0374131d89dd8f9ea077418fa173f50eeb877744f215bed0eec5834df02f364c0eec2005edba1f010640830dd44f21e370505b3a75d4b9f6dd8f9eb6b743f7a0b0f049faeb74169ea2797f9687afb75bba279406e76b7795ba160d59a28570dc1b9cadd840087f25f1ba168104b8855c413ee0a01068082fdd41baacdd043b85a752412daccd66ec2d943f72d4dd0f8585a6ce601d4dd85c585d2de6da5205066487c6417c1f8ddcc6e824d41416899ccc6ef43743dbee8953f2f87ee414160b657b8e74377f2daebed6b16783762acaff5cd06eefd75beb9c0dd8b06b58b301bb0a0b674e7fd761416ec5cdfaec5aa588d9df5d850587ffd8eba1e7104fb8583c121e170f513c82fddfe5a41057f2e71d763ffe935d0ea0832a412ae1e7706878223d44f217f77f96831dc16caec5cc9aec28cd06ba17b30ab2bf97306bbed5d0b97820fd44f2ce9d774e7b5763ffefe5d52ae820bc115ea2790517bfcb416ca098ed2aefc575d2ba0c372625878ddfe5a0b650eab7a57792baa27971b6725762c1ace9d40ce7c5763ffe1dff051fa2f142c1aa15de74e8753c152284ecff2ec7ffd2cbaaa5d053b820bc115e16af513c828bdfe5ace9d04c76597610021fff0f80830dc196e1eb7513cb3a75168aea5dff968755b54bb8a5d04fbbb17314bb1fff712eab175d8ba171d0487789763ffeec5d067b8243c2e1e0a8f513cbe2b558b9ec5d8ba9a317358bb175359a2a317610021f3d0fffa6e74126a1d35059a857dc173e1fdf061f878fc167e0b9963ce8583540ba0a2d27a98313d029208e52569681774f3a17ed050e9b1e4189eb6a91885a0524c49a24415d9485f543c5a0a710ae895da42f99a79d8f16904e38f3b1edf055687d141522555323fb66e763ffea27944cead674111e09ff04dfa8e7581dad6ed0ba768e76155acd9d0ebf834750092162d146098ea46e06c19ce6cec30742e3a52ab40246d6763ffec59d0bfb85afc157ea19ce2cec7ffd333a0d0f0fbfb3a75fd39999dd4ce832a54ad9a99de74ebba75fd39899d8fff877dc147e153f04efb3a75ced9a19de74eabd23833b) (ReplayFast.packedGroup 5 0x4dab06568577bd58708350bb28d2dc19b2162b0f8582c6c3c3a8becf161fa3b5c5aa329ce161c227544f29cc376eea0374119d9cc38baa829542e3a1ebf0edfa11b4e602ccf9560e6530e3ffe1e3f04ffa89e42e3a09befc61c22f414661fff4421b1d0c2dfa1efd049185ecc3f6615b70447878fc2ffe09ff58a185d3c3b32a27904df82ab4192208e50fa2a5825c5da1645050f823bcd946329ce3a1c7ffdd68608b70f0787cbc3fbebd3cf5a1c7ffd9a860cd704bb87f3c185e0caf05d7bf29562860a450b228563c3d9e0b990472822452de2a3c4e6a1f150c3a8215f70b47ac50d44f217f769b6b6b338a871fff68a1857fc187e0a3f58a18753da9061fff61e6832442d7db1438b24bd60ba2870b994f2182504146e17b76f21a89e5fe5a0936ef21f810c16ad9e43845e87ee43e8ab93d040087cf581bae2430a9a874d4173e1d3f059f878043d7a1edf76ee859142eaa155504f7859bd670608e569c18313bc487c243513c8217b8487d8430632820d415aa15d5047283395f086eddd0b2285d5414aa1e5570eeae60c169e164f0ae1aac63f0870ae35cc18233bb087e843513c876fbd087eddd0b22a89e5a27988438fab830dc3e6e1eb7606ea2d13c08708010f9e87ffdeb0609350a9a874d4146e15f7061782e7c3fbe0c3f0f1f82cfc3c021ebd7b6e829142c8a1e450baa8555413de166f05ccb03743dbed38359c1e2ee5a789d383841a833942b860a1d6d78833643c560c8b0f75b9dc42e1a0d2d04b09365c2bbdf583c9de831942faa1fd5041a82b542baad47d6deeae60e3ffef18304a085aa4156e15b70fdbb32b3e3071f310fff87ee419ca17655f41820fc3efe0cff4e9e6fa0e117a1fff5b4187cd4116a179f051f854fdd279b683da9eb6a0c3ebe08df0b6fb6b7544f2164550b28217bb50708bd0519a520c12461f23045182a8c3d3e0a0b513c826fc15220aad1c40a782414760c3b46418287c2c8af8657f2e6320e3f0a09311bea85d03a907160d45e26520f44f21f3d6b1687afc3b7e1f1f6d6e8282c2c8a0b55052a879543bde096f7b818258477820c3b051d833ece72eb3c55281822fc145a58ef3980a31c572621e7cfb81d365cc66ed2fd0b16a940de2d2e9e9728182f6c187617db051d876ec3f2e0cfb2c779cc05c60617b1046891abbc6070a330ae8834c54c2209a9046e87b742b520c7332fa87c2c3cb6175b237487f8cbcea7090f281f17f57205a503b677832fcbe1eccf939806e40e117a0a330f36ba7a530068603470187de415720cb90ba085d442f621dbb05dd85f6c10760ae704c382ff585a21da31b1e6380e1a0e1707637e85f6c147609dd05fd85eedf9d186038b3c85b65c4061df90ec282e1c2f0e17db041d876ec3df60b67047da2df3c4071f3d045e828cd89fa17b10edd82eec2fb6083b05c382b9c10ae1d8505fe82fe43b060c630639902b518e21fe30f3e89adc8dd198038400822f415861ec3398085a6c3d36099b0ecd963bc3e160c8b0b458562c1476)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x829cf451c20043ffe80a30b40859dc13ee160f048785c3d44f2a56d05fb6028e3ffeb7230be78567c3b3e095f0aaf85d7dfb5a160d52b66dc8e3ffef8c30bf6a1c8c185eb325065761c8e3ffe9b23051bbb2b4156d9b238fffacc8c2bee0d0f0b8ea89e42fedb3238fffa0c8c3fbe1f7f513c85c74157d83238fffa548c2f3e0a3f0a9f87cfddbba0a4505cca53e42c1a0a91423c6548e3e7a1fff4a61a448c15c616e30f718278c2d7a15ff76ee879142eaa1e550aaa93a5c2ba591238fffa570c3dfe1dff065b8757c187e1fff0fdcb520c2d7ef6232e19bd08bec471fff0632823942eca1d4f054f8282d753a164505aa82954bcbe16930684a888ce6021e9b23198322c1a56166b73526888e10025f3b1e539933c97d20cc90bad827c43e16098105359333be8471fff0505ab70c2c8a0b55052a855559b86081f0bb782a45c5aaed657476b8b0c14766d510546833ec2b0e1f870f638285c122e1d97064e8753d4f8666a705ca878d42c2a09a9069885ec42ea217f967c469f0e10021fff04ea82f55386a0a9f645a826a41a62f6d50bd88341c2ea217db0ba087cec1a420cb9629a87984be763ca7326782025ed49adc38fffa85739b871fff0b228207c1522dd65268b6570e10021f3d6161820dc173e163f059f878043d7aeddd0522859143c8a17550aaa827bc2cde0b9975f685834eaa616490ba98570dd5868bb97d61a76e42bbe0d2d0f0eb9dc417be15eb0f458336c3e2636b6fd61c25849196) (ReplayFast.packedGroup 0 0x20043ffee8a30f4085e64105e172f045785abd44f2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106)) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b63 : f 63 = true) (b65 : f 65 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 53, 65, 79, 84, 90, 110, 113, 121, 123, 127, 131, 145, 155, 169, 180, 193, 206, 213] := by
    by_contra hno
    have : (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 127 ||| 2 ^ 131 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h127 : (2 ^ 127 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h53, h65, h79, h84, h90, h110, h113, h121, h123, h127, h131, h145, h155, h169, h180, h193, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b42 b45 b55 b56 b60 b61 b63 b65 b72 b77 b84 b90 b96 b103 b106
