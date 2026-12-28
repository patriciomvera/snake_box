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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 738238467)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926082057)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000834017446539126980612) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863536647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 1187857))) (.fork (leaf 44531361898505) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114908697043081)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 86321931657349))) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117108525670533)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 18143619751945)))))) (.fork (.fork (.fork (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (leaf 128104447402149) (.fork (leaf 128105521160359) (leaf 128104447402121)))) (.fork (.fork (leaf 101716168319113) (.fork (leaf 128105521160357) (leaf 128104447385737))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130303739125901))))) (.fork (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131403384971407)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64324987412517)))) (.fork (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 1499191))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65425170161703))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 106115288604825) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 35738356146207) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687948871)))))) (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805))))) (.fork (.fork (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 48933166964745))) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 119311039013063) (leaf 137826103698209809360273604))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (leaf 59928551710789) (.fork (leaf 59928551710733) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306960662733) (leaf 130306960629957))) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653068499) (leaf 118211661586583)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 141302345490641)) (.fork (leaf 123709890961617) (.fork (leaf 141302345474257) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722695729) (leaf 62129722499121)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061))) (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 139104664461525)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65427854778423))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440393785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8389615723) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))))) (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985967) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4325687))))) (.fork (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))) (.fork (leaf 4211027) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4276581)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))) (.fork (.fork (leaf 4309351) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4538783) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 4522423) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681))) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 4555263) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661435084876)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))))) (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 37984780302) (.fork (leaf 38119047188) (leaf 38253281302))) (.fork (leaf 38387613732) (.fork (leaf 38924746820) (leaf 39058980934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39864483934) (leaf 40535769206)) (.fork (leaf 5128759) (.fork (leaf 5210681) (leaf 42820592185)))) (.fork (.fork (leaf 5292669) (.fork (leaf 43491762747) (leaf 5309055))) (.fork (leaf 43625996859) (.fork (leaf 44162933309) (leaf 44297167421))))) (.fork (.fork (.fork (leaf 44431401533) (.fork (leaf 5472915) (leaf 5489301))) (.fork (leaf 5505687) (.fork (leaf 5554845) (leaf 5571231)))) (.fork (.fork (leaf 5587617) (.fork (leaf 5636775) (leaf 5653161))) (.fork (leaf 5669547) (.fork (leaf 46981849669) (leaf 47116083781)))))) (.fork (.fork (.fork (.fork (leaf 47250317893) (leaf 47787254343)) (.fork (leaf 5833407) (.fork (leaf 47921488455) (leaf 5849793)))) (.fork (.fork (leaf 5915337) (.fork (leaf 5931723) (leaf 5997267))) (.fork (leaf 6013653) (.fork (leaf 6079197) (leaf 6095583))))) (.fork (.fork (.fork (leaf 6161127) (.fork (leaf 6177513) (leaf 6243057))) (.fork (leaf 6259443) (.fork (leaf 51948511827) (leaf 6341373)))) (.fork (.fork (leaf 6423303) (.fork (leaf 6505233) (leaf 6587163))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9904cc873dc3e1e168f0b00827742fba3fd10e8982c4c48623b510b1182dac2ed61f6b04d9876cc2f661f8b0e758272c3f960bf90af28233416c61db51fe4c54d42de92fc985fc880c43f1527c98e8e829a277931d730b05855442b5123c984008532411ba27b1162485c043d2209910f7382e5c18023a310e6e8eb26699216eb04d987e2c2ff21cd915a44d32611ba1d130589877f42ff21f8b0425826cc3b663b310bf58ed42569316eb0f75827ac13661db30bd987e2c18960beb04458252c3ed61ff90b11854542bca09930fc28534c12b217449624c532449123a891d188a62456a21ec91fe8823743ffe1d130f31857f453a209b30615824ac2d561e0d0f4e8e74253131eb305d9826cc2f6616eb1d9887fac4ea13a89846e85c8c296e0b1315a885bac13661eb29244c23746c1237091d1885c8c296e2d0905894dc26100214c9046e8777442120c7110e8879225a1316eb0ef5826cc18e617f305f98b822421324d110e88b82679a209489b04c2004299208dd05388a3c4746220f10e6e88fc413661ef30f6582f2c2dd61d130afe8934413ea3cd10aa4827042a6923f18f5985fcc17d63cd110e8855244ea214c90f75827ac2bd61db30bd987ecc13960acb041588f442f920b690bca87b4c132528f1846e85c8c786120f18a648237474621cdd12388ecc413661eb30bf98f3442c4621d10bb587dac11d615490ed985ecc3f6609cb0fe5827ac2d9623d1058985f2415a60b690bca491c67f6216229c38c744c50e309930b75826cc17d53fb185b58bec6136637b185f58264a4f6314c9046e8290c3c861e97059b82b742f9e162305b585dac3ed609b30ed985ecc3d6617f30fc58272c2be61fcb15a88f3441292154911e885f2416d220b18eb487fe27e6316810bf885dc42f91273184d98ecc616d616229598c99442a913331846e87fe43f16084b04d9876cc16d616eb0ad58f94242630b130fde878f25c6314d104ad87ec24c6308d10b944e8c611ba30310f1e8b0c478633fd105894b0c62b4609931218c80c417d5383185b58a0c613661f8a9818c26ac406309b314e84ff4613d617b30fb58c7424fa30be50aa285e5257a317eb04c94cf463ad225c091e8c20042ee216810a9a8328413e939d184668593253a30b6b18e8c23342a4521d18f79857cc17e609b30bd9831cc17d61f6b0ef58dd4279a314c9040c85fa42f9124d18bf98302c13660c7305b585bac183637518b1189d4616263b518a698264a56a308010eb0873842d013d51846e87acc10e609b3063982dac2dd617ab1f28c2c4c3c7a1fbd0b11499462be617b30fb58588a64a315a304c9489462f661daa9e28c55643dc92c518a6e87df460a124518400859842ec216809828c53f41865205185dc854142af21e789bc8c5d643dc927918b6185d642df12b918a6e829e414060bb89ec8c26ac3c792d918a6e8da44177a163905dc831e42ab21ffd1748c79e43a0936918a6e85ad416b2084d04be829e245231f730e79826cc18e60beb0a758c702512316231848ca78413d520918f31878f27e23161d048687e326e231fb30ac549c46136616ea9d88c5bac562309b30ea54cc4619261fc310904f4463d860c329688c2d6c6ac20c9b0a8e8a446398e1f5c9888c7c6c422317db0b944f84639d215b09708c56842a6136118f8d87b6a4c2314dd040187ff42e65321184d085ec244230c930eed820ec2a36169b0afd87d1c174e1cd50fae85d742a3a27a093f0c57a477421cd50a8e87fec3eba169b05634d7862bea25e18fb585ecc3f9529e18bd987daa63c3090d042648786408217289f70c5bbc29a20c4e9b70c324c2fb60bfb0a638569c434217290bae857a43b3a1cd51470c20cc3ea530e185a785344173d3f618fa8823442c9d3761953087ec412b60b5b0a8d8326c3bb61cc714d04d5861926095b05ad8546c19361ddb0f538731c2e521f530ece85d7254c31ea119904c98613661d8b0fc58970258c31f1b0ead4d1862c2a1f529230c53743baa17d50b77874747f431f5d1e9087e326f430b1b0b4349e8616661f529dd0c324c3b3a15e90fa9873543d4e35a18a8d857ea4b431f1b0a634e6863b3a1f5294d0c5ca413d2175c90d0c531c2b4e2ea1910087d726d43151b0f3d49a8629ba1d990e738555c17ee1d0f04db85e142e222e8105dc8c2863e3609ba9050c2004299216810be487c843fd208b09590c5f8466431e110ea048c86186a0c8c9e90ca7042d0d2d218ed98212c17f125218ed58e4862f661fea9490c7a9c6243151b0fa3484863ba615c29f10c256416892e21846e87acc444226c09d10c23742fe62cc11110c26cc148633009610c548c638217150bf58206c3b661fb3042585e2c488137c18a8489f063c2a1de89de0c2004680214c899e0c200412c234409ee0c2c343c192dc18b3c898026b830b1b063d497062cf21ff89ce0c5364117129c1858d8231a638308dd0f118548c148636c184598264a4d831eb305d9826cc2f660b6b0ff588302598317f30605826cc18e60b6b060d88306132608b30a914bd0629921fff053785f22768315190b8c85ca266830c190628852c27a830adb0f6d8546c3e361ea70a638c5064402175c90a0c53741706098305de4d90629921dc904c94e90611661f430e914c9063e9208c905848b1062de21d409a20c23842d0124418b3c82fe270831fb10b948256c4083151b0eed4fe063c7a16810bd5831cc10e53b818a6e854e414061d410fe0829e25b031583063c4d60611861e2292c0c546c3e36091b0f6d8750416121f489740c569c440238809340c7b6c13763c81046487f0417713c818b8d87b6c3a821d090fa44e2063ab617db0a63882063f6217b11780c5d743eba09e9043485ca25603151b048d4cc0616d61e229180c26942d0614b89680c2394114a17949280c5aec2b76151b064d8776c13b61729048487d224c030a850efc4e8063c721d409500c5ca414621d409100c900419253c0184d88301439f13401940085a0248031cb3055987d4a50030bb30bd98202c2f91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1305e9824cc3ea538d58ad485f2251ab17b304f58744a41ab08c91faacd8445d012f558b4d8571a6eab091b0eed8ed563a821d510b944cd5639aa0c150fa94f556163a1f5296aac79c412e20b490bc28a5563db61f1b0ead87ec27cab14c9060c87fa42f9126558bd289a8274ab0adb0a8d85dea64ab3d410fa448956100224690ffc4b15611ba0a430b1149156169a1f4d0f064a1562cb214b8982ac52e42f66098a9fcacae4417792f958400825242a92326910ca4ae56123a172899cacd7843a452395853c8ae442f060bbc9acac23b4116a080c9ccac326c398d29958e8e8b442632b1f4d0e614865611e216809f4ac7a9c2b4e151b0f8d8256c2e361fb1114ac5d443a813c95840085324502a0b15190a8f45411021e9104c887a5c43d209b30b758a7a2562b1f5d149087d4a462b158305de4f45679a217f30605826cc18e60b6b0b758306c162608dd0b118290c76a13a158bae8a8562b3a1728990ac200411ba1e9904cc87d9c79a22d210ff94a056100208dd1df2858043a0209dd0bee8c89277cb08dd12b28fd9465ca36650f2182b742bba16231b5282dac3ed609b30bd9857cc129215490bb88aa9265cb08010a6487a4413221e970600824044d32322514488d3227ecb08010a6482374148636650f488264418020901134c8eb24644925658400823742daa1e01058087b7417ba34f89b32c200443a209490aa48fe942ee229890b40822841642295904d987e2c5f5217f89fd2cf6944f4a38690b3c49e96674a167918d28762a674b26f91fd48e6927b4b3aa514d289be44d4a39a58b7589d42534b2aa518d2c26cc2dd63ea58aa282c4a5d4b0b210b404da96694a20789352c26cc55493aa593988aa96299217f30fc585f2417ca20b09a52c200411ba1d0105808d4941486162305b587dac136617b30e75857cc13d6094919348744a6a4b08dd0f1e88744135615ab04a4826cc3b6608090ff885bac15d622689912c200411ba2a450b6a8bf1440f21e9904cc87c3c4c0a31051de24bf16100208dd0f80883e2778b0801046e881e43d3209990f8789814458a21c505898534c72b121c58b7587bac13661db305f58272c132614c30a9a48b167e8a1d231662c2dac3ed609b30bd982fac13d623789062c768c16253f458fb88bba42a920b130f79827cc13661db305f58272c13261cd31c82824d2528b0b130b7587bac13661db305f58586c13a609929522c2004299208dd0fff8d3e43d3209990fb38539c12ae15f70bfb8543c161e1f0f044787a3c4c0a1cc918828fbe42bca298504d98a562530b14c90b7982fac13261da3058987bac3bd62ee90ed9831cc16e216a90b0d82fcc13a609490a6185824141e172d0b0e88c147b32080f0f668d412460b174d1a828cfa4101d35058476874d44a3139058b6687334779131058a6485454155215491cfc87bca4c0b14c917fc82c4c2dd61deb04d9831cc2fe61f8b05f985f2412920be50eb4877e25ff314c91afc855243de609b30bf987e2c2f920be505fc4d7e63b46154510fc4e7e613661f8b05fc4c7e618661f5290fcc9be413253ef98bca82fe450621cca937cc532417d60c1b04d9831cc39960c0b179c4d3e6100208dd102c8f5e4110220f98f4b878f45ef309ab0ed589de6136617b30b7587fac46f337a905894f5e6100214c9046e881e43daa33b904fa82f2c3f96082b04d985ecc3f6617f30565877cc2bd6154905898a1e44fa217c8943cc5324399234a8903cc200411ba16810f598f54413660a431d984cee6100208dd0fff82b5413aa16170eeb87abc2bde0bef0ff78207c3c3e14ef12ec8ece413463f391a5c8e56259731f650bca4d2e629a608ed159882dc450b220b98fa682bba7e731da3139c4bce62f920be50bca49ce641b214c89d9cc5324162616eb0f75827ac3bd62ee904d9876cc2f660c7305b885bcc2fe61d8b0fc582fac2c360acb05f982524707217c905f28cf42707314c90e6482aa42d5217950476857941326160904e985cb429860aef0e9a858744a3125d9926c82c4c2dd609eb04d985ecc17d61f6b0e9185d0c132614c30577874d4193208911dd449366299209a310ac8e56441b337b104d987bcc2dd609490e898264c18360c73060585f2417e225598bf888c6272b32fb114acc7bcc3ee2154890acc734c29a61d23047685dac3ed61db30bd9878ac2be6088d0aa482bbc16e228598e9a85874783120598fff85d346d323d9915cc88e6417dd2b9984008b8842d0123998ee6853ba7b3308dd0efa89fa41796082b0521826cc3f660beb0af589d426d3333e91ff449a6611ba0add0b6e82e8c162616eb04f5826cc2f660beb0fb58264c3e8616229f8cc21143a492f19848d85c6c2a361f1b0fa38569c6281231984c982d8c2fd61db30575494665c323b4110d087c6c3f0e0a47110c4b8663bb617db0a8d87c6c108e1f87110cc7f3412593c198596899a4108e20411da04e06616261e7d0f75876cc10d53fe98fff8245c3b9a0a9693f4c77d44bc21d2295f4c76cc3c5533e984668c7444bc21df496f4c2e8c162535e98fff8307411ca09d294f4cd324666131e992908264a43d31f8b0ffc4fba613660b6a9774c5bac3bd609b3063985fcc17e62ce89174c934443a22ce99e688552269d308dd053e821f451d30b131874cc2443a4520e98f65854d27ed31d130bfe85bac13660a6a9db4c58742ada336990d087c6c2e361d410ba887ec412b60b5b0a8d8326c3d4e1cc717504d9a6163614da9334c8684165a2a698f8d8291a64d31ff11e34489a616c61d129e34c202416c52c6984d987bca68d330a10ead491a62e420bf89c34c9cc43b1528698b94873546b421dda9fd4c26cc5f531d8b0b3c4dea63b46099293d4c24342f193ba9842782e1429a2161d0fd8829346b5337a10aad496a6170a14d10fd88256c2ab6151b058d8776c147627c90b944aaa64e6217f29954c588c61220b129e54c2fc42f912ca98f8d85c6a695338a90ed98a2a27153176b18e84a2a629921ff31054c7dc42f913f298400823744792) (ReplayFast.packedGroup 6 0x23b516feca27439da323c92fec5fcc55da09b318fec2dac2dd61d230a6982c4a6dfb1fc9107e888043d4e15a70a8d87c6c15b6171b187e8e3f62a2208110ea04c3f639da30dc907ec8ed466fa1cf7054285c4451393b7d8ad38adf67aaa21a099beca1f42e221ced139e87d2415b616db0f6d8546c16361f1b048d831ec3ab608f70e7287d4413621cd50b02858c439f2387d8aac8750250fb15f113ae85c4447793fbd848d85c6c2a361f1b0afd88684677b0c690e6a48ef639da35bc9edec28ec14d12dbd8e72823da6b7b273d14de85d3459b929bd9b9e8745411ee1ce50e6a87f9465ba16f70f0787f1456ba1d4b05a58573413661db305078c2f616d617eb1f9ec264c29860a229b9ec96745a79273d8afd82fec2a361f1b048d87b6c61b92d3d9fd68dec26a7b37b104d982dac2dd61d23058985d0c13460c329b1ec324c18d216e5196a87572647b1ea512ce8e7743e920adb0a8d8776c12761d7b0bbd85ca4108a0a1511ee8783c2b3a33dd8f18877a247bb25dd0b7b874942cc6387092eeca1c44e9939dd8af889d74565a17290eed85f6c2a361f1b056d85c6c5b3932dd84f287f94785a16f6966ec937450ba375c926ec7f247eea3f55186ec7d241192275d0e78875026ebb1ea5152e49d763a12279c9daec585439a92b5d864987db47a1a1d410e78823247d1a0adb1ea082c742a36099d119a4b9762ab20bb89b2ec756c2fb624349d2ec78c42e512a5d9b7087c6c2e361edb0fa4823242de2379d0ea04a17644020ba70b4d820ec795a17289bcec2c246739279d8b7b82c24154a339d8f07857c43a123d2c96cec75042de208c892cec768c5fda2a9d05894c6763b6a16f51f4ec7f2c5d3b17b30fb58548a4d3b0b1304628aa763dd61db304a548a762f4215a10f824b2762f621fb10b18878c476a9289d8e7b8c5b42e9a3e1d110087a9c2b4e151b0f8d8256c15b6171b15f68d4763e9208c91c8ec5ec43f6215a10ee0875027c3b3bed0b348afb47fda17291b708776c17b61f1b0a8d82c6c3db6095b0b2d87d24403b2e110bd84ffb615e220d497f6c7a943b4608e50ba24efb647da2bed8f768cfb6119a080e91f6c532459da2aed0be487ca46dc21f1b0f6d8232416e2099305f5826cc3c96286c9576c302c18e60c1b04c94f3b63fda09d29676c53243d4a1da3047285d143c9609b30bf98752c2f921f291b7087c6c3db61f490464857c472da15e50fe24e5b62dee16f11e404c5b629923bad0a9182dac2ed609b30ed985fcc17d6094b0be48264c29ca1ea50ed185d1250db1ea50fb282d1240db14d10fd84feb613662fad85b58548a6f5b0b5b1cca87d72775b0be50418877e4706215229ed6c2dac2ed609b30ed987e2c17d6094b05fc854546f5217449b56c2dac3ed609b30bd982fac13d6272c9e56c88043d4e15a70a8d87c6c15b6171b0e768fcb63e922f2d8464878245881272d8f5288de2765b15f11596c542412121e0f1e96c5bdc4e9a15631d8882892725b0c930574878543e920adb0f6d8546c3e361ea70a638c8b63ea61e1d0eae4f0b64e9a15631a16cb5d42dd5242d840085bac13d615eb04d985ecc3f6634cc9be6c200416d61f6b0a75826cc2f660c730f5985fcc3f961cf318664a7364a421e3c98e6c2564298921cd851c831e27d9b16210ea04bb363a8236cd8f04824c43bd13acd861c87412559b163905de4cb362be21ce90b12823643e0934cd8f5985fcc11e6082b1866c5a0467823e550afa87c841161274d85528558c3a252b4d9aa682d3a669b36a104ad48d362ea20c4d1ad487ec26a9b218d05a88556c6b821ef898a6c24341899214d9b7087c6c3db61f490b7482ba4549b175d0e6a88936158e169b0ffd4b1362ff60c9b05ad491362ac60cac9c26c53742c1a2f8d1026c25f417793f8d8b7485d725f1b14dd04068300c2c193b8d8af582c4a571b091b0b8d8546c3e360adb0fa385f6c11923d750fae4c63611fa09c290c6c2d443f613e8d84648d8444341368d86498776c17b6151b058d857ec3e8e09fb0e6a85d74166609149446c2ee457220b389046c2f0417713f0d848d85c6c2a361f1b04ad85f6c3f621f510b944f4361926171b178c87c6c133a17db0ad3886847aaa17289706cb7541001360d840082b8459e93a0d85c282b9a541b1d8b0fc58b702441b14c90632852cc2f29340d8400879843ec216809406cc6d42d01300d85f8877943f893ff58b5d826ec2b76151b0f8d8326c3d4e14c710d082a9c6ae935f5846e827f42fb139f58fb9853cc13661fb305f585b2c6d821794937ac20042d0217d90ad9876cc15153cf59b88852e259eb0b610b404d3d6100216810af08a3d63d6609b30b39483d62fe617c89fbac246c2e36151b0f8d82b6c2fb621a104648f5d62f52172896bacac4410493575916a85d724aeb172904ce8f55252eb0b4b0fe24c5d62b0a17ce90bac22e4100208dd0e6c8e7043c7a28550b404c9d6299209ab0ed5826cc2f661ef304058eed250eb1cd50afd85fec2a360c9b1baa82d6c3f613bb58be48f3442fe2094891dac761411ed3db58ac58b6d6446a09489adac7614149d25b5846e8320c3e061e3c98dac27442f9121b58fb9873cc13660c7305f5853ac56692ab58a6e8766417320bb89e5ac774411612cb5858e8e2d2696b3ee90bf9492d63e3609c69c5ac7e743ab928b586498246c2e36151b0f8d85e9c2b4e31f89d9acaf5443412b359b608748a666b1f1b0ad348cd63d4e1f529e9ac27b42dda0a769a9ac5e1439a925359eaa829a2726b0c930b94827a43b3a15b10fa9854742da12635851a85a02746b169d0a744a8d62a3616ba991ac77c42d0122358fd9877ca786b0c390a824b0d62f6a16809a1ac2f0c3a0924358b94878c42f6128358421831e2606b399505ad480d63f6235a90fc64bf563f3a0b5c9beac23443f1927d597408203457ab1f1b05834cf563cda2ad514c48ad425bab14e10ab08a6242d0139d58afd85fec3ff6151b064d85a6c3bb60b5b05638820255ab3c950b674cb56133a1f52916ac324c1126))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164306478307c15ba15dd0549822bc6a362b1b0aca8aaa479a12b1b97358558c3d8a15c51c8d8297a6a37089505228caa2723708010a6487ffc65d60b710fb8823c4128a0b130b7587bac13d61deb04d9876cc2f660c730f5985fcc3ae609cb0f1582aac15961f6b05f985a042f920a1d0bca8288c12921d610b3487a142e9a0a61049a8753c12a225a90b468767a65d716490af985ecc15961f6b0bca8288c150a174d0be78753c2ada2d6b15908fc0c56d70b5b14b58326c123a291096b5cf4342b3a2f1892b5ce20459523f0294b5c2d6c6ac20c9b0f0e8a4425cd71fff0e8985bac13d609b30bd987acc16e61d4b0ae5824ac2d561f6b162a82a143d0a1d150b1282fc43fe20c09162187a7418622cca96d5c237469160a850f42856543a2a089519a5820f41486164306478307c15ba15dd0549822bc3a9e28ab1a168744a515714c90fff8558c14be156d15e5826cc2ae61ef30f2587b2c2c560cab05b582d1414460b710fb8823c42e9a0a1d04a88f0ac2f923bc10ff987fc469a53c2b8b348c03417e23d0d05a58252456421db312d4856cc3b3e2b51049a85a3257971fff0f5982dcc3a9615cb049585aac39d63733180687f143d3a1f71193482d141862094b0ed9827cc2a922ccb95a8829d4169924cb8bb8856a42e8215489865c237410160c0b0bd9831cc3b560c1b15a5cc9443c79334b84008532411ba259d04c982fac2fd61feb060d826cc3b6617b3063987bcc3c9616eb0a8582d2c17661dab060585d14168a1d1305d187dc411e23e0b0be4859a4601a092f0f178233c171e1e3d0b408798c3be20b2f04a4855b414c22b510f10854bc29d21dcd054e8f4342eba30351f814d22e7116330a9245c882c2c45388b962a822bc16d6176b04d9876cc6e66094b0fb287dc41689330b9a85826cc17d6259d04c94d42e2ad60b6b0b7582c4c541614d31d984f82e11ba1ff70f7b8982e174609630f1e4a82e17463b311105cc6542a453c0b84008532411ba0a990f4c826642b321f670b2b85fdc3e1e16010e8085f7466661f291cf9876942dee259d16594e7ce4b3a31f294f9c2c74186531f3848e8b1cc6de62dbd17b94dbce29921cf715768dec47e663cd10be4826cc66a61ef30b7582c4c3a26154512ac859225ee732730e6a857ec2a361d7b0bbd82114132614c905f585fac183609b30ed9831cc2dd60b4b06058744c2f92166311314c9ce29921fe5165985bda58e70a85044a873dc11ee1ce50fa889ecc13253fb38534826c43de2370293d9c532417d617eb060d826cc3b660c730f2585bac16960c0b05a28744c2f920b710b318c03414d216f70b1d87f9418723e329659c264c2fd60c1b0ed9831cc16960c0b15994fcce55da3cd110fc4dcce299217f30ea58acce601a17c89999c934c150a1d15044a873dc11ee21d312ce8bec43c9622329f19c7c6c54652e33864982fec2b4e37fd0e6a4a8ce16f608fb1a31488ce29920993144985fac18360a610ed9831cc16960c0b05a287dc4171217c90fe2859a42dee1729061c87f943bb633830a8d857ec39a921d38ed285bdc4b3a37b104d98792c168a0993144985fac171234d38ed98a5d249a7285312ce8ad4c192a0993060d8769418e616f706058cd4a56a7215304c94cd4e29921f651bd885f2413660bf10f7985bac7d4a164890a9c532417d617eb060d826cc3b660c730f2582d2c18161da50b7b8c03441520b449429cf24c39ee3c9505308d68c4b3a2b9293c9c7d4c3c2a1cd495c9cabb479a2373d0ba68aa8c2a2a09930bf587fac3b6617b30425898043da20b311a4185ec4399a2d1105074f24e2bf235131ad1829844b3a289384c982fac2fd60c1b04d9876cc18e61ef30b7582d2c18161d131e688d84a6a27259d14894944e3da60ad314744a44e5fc61765064a8918c44252e138fb285f226c2714c914ac825242f92300d12ac4884e57460a0f04c987fac2f66373d056687334690630629ff1c7f9458c52fe390718ef8c55da3cd09df1c918c47c52be38e898cf8e6122152291f1c532457460a0f15718dec413661ef30e6585bac129217950e8982da4178a30429571c29846e7a1ccd05668d20c73aa17b30e6a82b2c13ca17949071c7e5448c636e10f8d82dec11f62aed17d88d58a46c717050a828240c178535638a648792c2dd61d130b318264c2fd61db305a582114168a1f710be48898e601a2da30b7b4b18e1872346384228549248c7174d169e4e18e79a228639fd685fca60c7259d1bd8826cc3de616eb1f528552277471e1d0fae4ae8e44221729050a89f8454992da3861c854926b4720831f618297469461cf712fe8f3445546151504768bf24101d2aa392ce887e43ee20b451651cbec43c9534a38afc89f0c4c46151b0eed875ec2ef616c70b94859a45a461cd505fd87c6c137623429691c5d944b3a156d0f078264c4bba0c1b1821831cc18163cd09311c256c2d7615fb0e6a823dc4b3a156d0f07897742dee0c3905dc8ce0c11f217290f18826c24f870c930fca828542c2a17290eed820ec2a36169b0bd382e9c3ea608d31a9e4fb0e7486365d0f8d85c6c13760b7b047d8271c46860a150b948776c2a36095b0bd887ec42c6209051046875024e8717b10fd8858c4452933439fd682faa468714dd0422896742ada1e0f12ee85bdc18720bb9063c8549416fa080305de4e90e39ee08ed04078890e7b5a31d09e21c28e42a092c438a6485bac5dd209b30fb8883d26087099305f585fac13661db30e658532c2fca179499c1c53743bb60bdb0bed8546c16361f1b0b5d825ec3ef60b7b04e382ee4108a1d590abc85494177a16030e824b20e510614dc9a41c79cc13161f390af04a20e137609c711ca4820e11da33ec9f81c5ec4431a37038b18875024e070a150f1887354589a17b09181c5ccc3ea53d039b7e85c4450ba3dfd064282a1439ee08f713fe85ca4765a0a150f188880c39da1f489101c324c15b61edb0a8d87c6c12761ea705fd877a439aa1d9d1bfec2b943ea527fd8eed8546c15b61ced1cee87d227bfb) (ReplayFast.packedGroup 6 0x344f8b728a7ca489f1d5b1b2e823443f61304f9b068296429713f8f8afc8de3a5f1f0c590b404de3e29ba17391f478775417aa0a170aeb831dc67aa258f8e77823b44fa9298f86258252c1596240e9f47c20047e1e170106008240416ce3c9516478b3da791f09b31c7b4b23e3b460b1304f5857ac2f661fb30fb58d3da7e1f08dd177b823943b460b130b7587bac13d609b30ed985ecc2fe60c4b04d582fac12960acb0fb58c70441ee240f046687d342c461f430f1e87bf44fed240f8a648f3442f2a15e505f287e142f921f710fa249fde29ba09b7053b856dc2cee14d10fd88256c3ab6151b0f8d85b1c59063ef78eac82ef25def3af705d18a1c416253af79bd8826cc2ad60b6b12454f3de12421648967bcbec471ed34f798e8825cc2bc138f78b3982dac63a215e0907bc200429920c710b3887d124eef0b5b0bd84edde56a23c9495bbc5ea46f5a1fb091bbc29e418f20bc11d004d5de29ba0bb9063c82df44cee0ae313088a8cc3e361e66933bc53743f860bbd042185b1c2a360bc6963bc9c44135534778a6487ffc14ca16c90ae48586444193fb78a64859943f0937b78ed1853124f6f17cd06564eede18621d4c95dbc200411ba1e5515fd880dc182e09d70ff782c0417ba2eb70aca8f4525d6f2ab70ed2878ba4d6f2b6b12b54eade398e175c955bc88dc4e6e0b130b75827ac136617b3064582fac159617390bec857946e6f2d0104c949cde2e7235369d9bc9d0c2ab62d11058d8747411a23dbc9a9bc768c746e15e51c3885f1413260beb04d987bcc399635469d1bc5f64151632378ed98af42446f0a850b4285f64590e0a8b0589876cc2fd637a8901bc23747ece0b130b7587bac13d615eb0ef5826cc3b6617b30fd9831cc3d660b730bf98322c18960c2b049582cac2e5616ab04d582fac2c16094b0435875ac15961f6b04b982fcc7aae1e97059b8577458aa3cd1054285a14590d3d57902b8e15c78ae1f8518ab8f8ec7cad3157854285a146c0d3e5784008895c6c0e269d04788d9942a421680912bc8e9c78cd3c5784008532418e20a710b244e15e192a36c70fc285d1240af08dd1c738df9c39ba0ad90efe82ff413b215d9158b8588c2a46174d1b8b8325479a208e7050b87b9c298a0ae705b8876242f9a0cad0b8b855b45ad62b211f818556c52d60b1b048e87d447b79371798ca8b404158a259c958bc20043d0a1595044a8c45c1802174504e28dc1c129131178400853243ffe1681180b87d042c920bf1060485f2418622c3b04c987a742da6245505114c05e29922ee904a485dc4795137e7846e878f47bce0a850b4285654590d3de7840085ce44dce3cd1164387b6440f236650a60879f43e8609929373c2004120217d90af28f25413262d01047287e24298938e784008532418e21671134e4fd9e100214c91ca38ac9c6cce0c710538859c4166e396696b3c7d34106d35678f79826cc454d39678ed18b28c168a0c950b248bec43de5366784008fa9c58aa34a70fb58548460a93c6784008a19c2a4208a11eda852e250cf2fa704d987a2c5c1a230097d3c20043d660c8b0b40820e429c23be491d3c200411ba1dfd14c485b643a2616810af58538479e93ea7846e8768c17462927046e8aa9e63d21e3c9953c56744ae922a7846e826ac17d62b4a9a53c20043d2e2c5505b587dac136617b30f598262c2d0214e111804ac9e11ba1da305d188b1c59463ac719138c49c524f1dfd1c384c49e100208dd0f1e856ac3b660a8b0fec8548469493227840082374162a0c951b638b71c136616eb0e89877f43c7a15ab0ed5876cc2f660a8b040587f6412023cd096e3c2004299217f306458f3443d2209910480887a43bb136c784008ab1c29913ac7919d8264a558f0c710b3882d12458f1e97059b8b1543b4a0b6b0fb5823ac115e09b30bd987ecc2fe615f304f585b2c79a21d130ee285f146a8f17950aa285922728f08010a6482374150a16850aca87454112a380717838290c3d2e0c8f060f857743a9e1da504578b21c3a26274d0be28297c65d6156d05b887dc411e226f50a90825243de615f304d985ecc2fe61f6b0be48288c2cd2174d16b587d34564225a90ecf4b21e100216eb0ef5826cc18e60c8b05f98d01c2fb12f078ed18b41a6e0f08010a6485a042bc21e910ac88233412992d0784c9823742fd6233b0ed98d81c15161d130efe82f626c0f08010b75877ac13660c73064582fcc3bb234078a90822841291380784008532418e20a710b388592413e61db304a582d1257f708010a64887ec19021671059b896743b4a08d7119d8d90243f708010a648d0ec11021e910ac887a5c180209010564827247c7608dd0fff898ec6c76233b04c9896743b4608e5058985bac3dd609eb0af5877ac13661db30bd987ecc18e61d4b0ae5824ac2d5609ab04a582aac2c360acb0fb5825cc17e614c51d5d874544f76156304b187a744b761e3c93ddc7ffc2c4a0c090f4e8b6ec1846154c96ddcd7a43e9a0a2292ddc237439ba1f431c0c8a5146bd20c350f86829d43c993abb9a5d87d0c7482381914a287c346bd134bb846e878f412c62b3b0bca85b14129215231fb4853d4299a15e0959dc2c543b121624919dc237417d61feb04d985ecc2dd61dab05898982c3a253e3b8ed28579a5c7731210eed4d8ee2d0a1f38931dc7a2c2b162a3b84d987ecc17d615eb11bc4b0ee499608009a1dc5ce43b4a2dab114d853245d363cd110ed82914188a1f65058985f242dd61deb04d9831cc18960bf30fc282fc42c9121db936d87e1418962779052549b6e100214c9046e8966c13661d4b04d582fac13261da3058987bac13d615eb0ef5876cc2f661fb306398252c1556161b056587dac12e6082b05f9853143ee208f10be48779417e22d010b12825243d0a096317cd85b543daa0b010af085bd4399a0c231af44be6e11ba1e3d0fa18e064528a35e90f868288a7b370c930f538299c4605259b8f7985bac16261d1304a2857142c912e9b8bf98302c13660c730b758306c46f1229b846e820f41486)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db50b408297c146a156d0ecf85734697e47c11bcf8fca43aed672184008ad44da421d77047a8748439da168123e085d042b9a0c8d0ecf5b486100216f50a609d502aa43080105da960842a4616f505b5853041366754106158f70282430ae506195f88680427c2127105b886176a1e3ca710c200411ba14b30e918ce544fd20b6b04d987acc13560bb50f1e908862c6a2c34be10c2374884214b33ea09d08611ba087d2c10877d28843582105da857d2b0430bcb0fe5826cc2f660beb0fb58830280431ea531e05ff063f62095b0aad8546c163608870b438c5328f833881106a87c6c15e2171b0f6d8a5aca50163c18a599e30453122d3d12898c7f413661d8b0fc58232c125616ab0400823742a461f6b047585ecc3f661fcb04f585b2c3a2615fd0f31877f412c616f50a6085a043c424cc10a64859e42ff217e5047487532998314c90fff85e543a9a15690f4e5e306ee8248c0ac60c7ef4d18333e305895230611ba099318fe826cc135622a70f1e82c4c61223a40bba0c237417d61feb04d985ecc16d616eb0ed5884c43a4553419c408d8443e914341846e9f5063c7a3fad04d55b50656a24d419fd687acaea8308010a9182dac13661eb3049585a043c42094cb8a0c53a42f9151418a6e8232415b616db0f6d8546c16361f1b048d85b1c13360afb05fd87504177a1cd51bc882882c483704104708beb4136617f31f2a991047d3a1df4b220c20042d8214b12c20c73cc18e614eb0a915c1066f9a1522a820c5694154a0bb6a020c53741926154305a182c129f0317d90b125de0629ba1fc30ece827a45c661e7911b15ae062bd2392d050a87f3aa7030aa50e8958e0629ba0c93065185a8c2a596d818a6e93606177a1f5915c85560629ba152d0496853f4a3020a690be08263413695181864985f4c14c54181859585cac4f6d5e8190d0878743ea54e818b8d87b6c7e59568190a0829e2cd031f51057898a02f5030c930ac982c745fa94a8196108fba4541952819c8e87d22c5031fb10aad82c6c123a3dbcb640c73a42e514c818ed48addae9030c931e0f8d184ac0144818a8d8256c72395881906a87d241752391d2840c324c16b63561064d820cc52216f01848d8776c540177018a6e8256c3ab6151b0f8d8246c2d8e09bb063c829e43ab2155905de854e43a816d019b2e87c6cea03171b04dd831e48a030a79051c8e1f2b2030a791a3487ec292031e6d0636879daa20316d50f6a85bd282031e6311535f80611ba17230f918544c296630e8ab00c9c0c39aa28750bfd858c419362776a500c7d1c5602334ea900c2d1cf8020b1b0e8d5f0063a8e0b470a8d82c6c12b6540185ed8b272c8032e811cea8d2fc3e36171b04dd8324c58fe21ff0fa98585439aa25ff04638731c16360c9b057d82d6c3dca1fa90fd8497fe3eba175d06348767478fd21ff86498fdfc556a334f0fae820cc649e0b1d0e6a8776c2a361f9b04ad85ec43f620905104685b427eff151d0fae87d1c398e151b064d8776c16b617b10fd8878c44c61257f8a6e87f0c2caa1cb311008269c783e0b1b05cc85e64397a097b0f138d0d278ff269f0b944b1fe7f7e2ab519a78fc0c3eba095b10208c93a7f7f0c930fa98585439aa1ce51ab08aad47e0523bf970f8bcfc181e08ed17408e6fe3e3609bb155a4c6fe19261f530b0a8267439aa175d0e7287d1c6ac2151b0bd88776c74b934bf8f5382e9c2a36169b04ad87d1c10762080979fcf07c4402379f0e76855b47a3e2d1f178f8cf7c727e14b3149f4e4fe11da0a9e949fcd57c2dd61eeb0ef5826cc3b660c730f5985fcc12160c4b0ea582cac2e5609ab05358252c17e63cd10be688c7c7bde16850e8a8225447bd33df8476829da47bf08010a64823745e9e329f0ed18ad7c3c7a2c87126f8558c3f0a2fed0fa2879643ee20b890b4085f243c423a34926fc200476be1f8517f687d143cb20b890b408748419593b5f86048589256bf1e630fda85ff4195a0c091b034d57e6e3e09ab0ed582eac136617b30fd987c2c3c961feb0b258a97e1326325f8400823943b460b13048985a0c110615630fc28bfb47f3f1f450f60825626f3f0c9317408e7546a3e1f1b0fa985c6c2c2a334f0e6a87d742eba0c690ece8d5842e523f03134fc776c3dca151b0e7d4ca7e2ada2d1f1e8f8264c17d61feb04d985ecc2dd61dab1b8f8bc7e11da14ee9b8fc2374463e0b130e8982e8c4121231f908f823727a3f08ed044f4b47e11da0b1e9a8fcba043e36171b19a78ee8a623f08c104ac4847e110617030f1e4b87e11ce091705738f07c11da2201135b4887e78ae0c569e0fc7a9c2b4e0ba70a8d87c6c2d36095b0b8d820ec59392fef8bca8264c3b462fed048987b143f0923ef8b5d8aad27bdf3f8f177b8234c11ca1da3058985bac3dd609eb0ef5826cc3b6617b3063987acc2fe608cb04d58252c15961f6b05f9883dc6ede14c30fa68748a6edf14c91dd7876dc3dce09cf1e688bd3c2f2a2b5104f287b3c3b1e14d10fd88256c16b6151b064d8776c3d4e17fb11008735439ca17291ab0859a42eda17c90bf28573c3ee20c090b2449ebe2b860c4c9dd7c237429ba15230b11823342e861f430f1e87bf4639e3aaf063b826dc14ee15b71d67859da755f3cd10bca82794465e352f110087a9c2b4e0ba70a8d87c6c2d36095b0b8d820ec3f62394f164e8534429ed232f8a6e8775417aa258e9a97c53746c5e244f1a1787c6c3b320b9904dd82ee26c5f160f0e8f8593c11da39d512b58735439ca296a9a17c913c3e36171b13a18256c2ab60b5b0a8d82c6c19360887057d85a1c2ff6090d0e6a8e73c4b9f161d06264e73e29a208d10f724c73e29ba08e7050b8245c3a2e0ae71d67c913c29a21f1b0fd88271c12b6155b05de8546c16360b35044385a1c63c12f4f84008bba412922c4315a7c23c46469334f8fa38731c2a360c9b0eed82d6c5939394f8b0785bbc5939314f8e9a858742f193e4f8fa387d725c9f2e310ec74d93e2eca17949327c2c4c2e8609a31a274c93e19260b1d041989c0c2e51) (ReplayFast.packedGroup 6 0xbceaa44c7ffc2a9e1f510fd85e2263e3658898ead829ec17f609b10e7c8581439a940898bc188c52fe130c930a638569c73421d5cbb84c2b6c3e8e08a70464875742c5a1712b584c324c15b61edb1ea08546c3e360b330f538adf2da130ba906348fa32ea13091d2dc855426133a1d5cb284cf66c2a0a17c2bc84c5f0c2e655909af0487c6c3db61f49057485ba439aa224d0eae5782617f614c70e6a857a43ab95609a30487c6c9d014609864982fec2b4e2792b504c5e8413114a098a6e8324c3ffe16630bd28cd0cabe20abd0f5e8754c29be57f12f88852baf013159d05d6560262b9a1f5cb404c546c3e36091b0eed87b6c801308c90fa485bc43a821e093bf8c2bc42e5157f1a6f890fc49fc20c9f21a08798c2cbe17090fa494c443db543f18b2a90d043cc653710b2f537c63eda54b10b2f557c6b8e216552f389a7c2f3e308c926b887d22d3e30c932378877b417da4eb12f8885cbc86821e63042f9dbc62e1256f18fa491844175946f18a6e87ffc99e20b990fcc85c3c440209a72f8882c6c3dee1f7b0a92533c6eae26771110087a9c2b4e0ba70a8d87c6c2d360adb0b8d820ec11921f493f48935c4be2243410f3182cbacee31fff2f8887cbc86821fff0f318317ca6e3170931b8c7d2415b6151b0ebd85dec7e314d71a0c88f202eae308dd21a0857f43cc6582120b887bb43eda0b1f0b8b900842be941718fff986c2fce31ed10ef4579c629ba0c930fff87a8c15be5f110e57929c43eda54b104af529c686821e6304af85c243e923a550e92571c629ba0c930fff9e6c43d4609530bcb82b7ccb6243410a64823743bfa152305b5826cc2fe61f8b2f888798c395e095f0b8487d2415b6151b0eed85dec3a4a09e5040a87f942e520c2f0f9482014106217c8b2d8c7bb49fc2169ebcd8d9ac49d6241b10fff90d043cc661b185b68317a83631eed0fb693f84a9620b1ea758c7ffc2abe1f6d3a5859ac619261fff3258857b43bda155f0eae8531c3e361edb0fa497c442e5e17093a58c217ca9631ea53988592c629ba6e3105cc87e64fa621ef72f9887d2413b60c9b0add8aad2be6343410eb18243c2a122ab50b5d856ec2a360c9b0eed8276c2e525331857882322c66317c90ef28b402fa630c933f188264c11a669310a92830548a631f530f538546c47dd69318bbd823ec2a361f1b056d9234411917e318fa48e95416496e318a6e87ffc8da20a97136097c443e5e7fd10fa482b6c13b6151b064d85b1c2b76603121a087bf4177a152304c982dac2ed609b30ed98312c12961f852628580c63ffe77d10f8f5ff463ffe1709062f8798c868177d1840087d2415b616db0a8d82c6c12361ddb0ebd85dec2d8e099b336885ca48682439122e885a0439e23ecca2e8c200411ba14dd0f7e857f487220bbd2c1085bd42d0208350b108dd543a820b59051059b46102a3f18a368d0b4486817ad18f8d82fec2b4e3354a568c324c2b262cb4a968c24243a125e90a168c7bf42a460b6b0bb5826cc3b660c4b04a58258cb1a178d185ac87502b1a31f8527f09fd4291a30c930bed82fec2b4e66510fa95fd4629ba1e6304c98234cc8a26a513da89c9443e917b51a2a897544165e1d090484875043f821cf118888b20abaa37e91058485f6c3a821f1b0fe08b20a8aa30c93048d85c6c2a361f1b0afd87d1c2fb615a70fa999944165e099d0a848f5d43ab966518484830542e520ba90e6a5a94629ba08c93928c2b6c13b6151b064d85b1c2b760bbd2628c5e0c14f2085917f6591461926152f058f85c243e920adb0a8d85dec2c0e16470f5387d4c133a0c150fd685c94cf2308610eba51e463e36171b1c8e56e4619260bfb0a638569c39aa27a10eae50e46100208dd0afe960842dea14c10afa5564612b677010a8d85b1c42815991840082b843bea15c10a5c5464611927e910fa45064612127f10bf48c2c24c1215e91bf8887502dd230b330fce53a462bb67a910b4d87a0c2d4e1f12bd48c537415b615db0a8d85a6c2d8e16a705de8760c3e255c918ee68ba02d92309cd1036532463d4e15a705d38546c3e36169b056d85c6c107608c90fa4982463a8215093f88c73c42e515f1184b190d02de23091b0b8d8546c3e360adb0bed9ec4611921f490578854242e5173118f319e302a6231dcd0f8d8e20286230c930bed874ec17f614c70ad387d4c2c2a099d1be0873546c7a1728a488c96842eb971118a8d85b1aa223161d0e9a87d743e8e08c70a8d82c6c110e168713d4598463f421d40a308c591cf423151b056d568463fca0c39134087c6c2f76157b05fd8541439aa1e790e728940440a154118a6e95a0442821cfd044956046194a1fc4b408c96843ab948118f5294042e0231e1d0619540465a7a5b610e9187dac2f6609eb106253f86192656e104b28559416ca17e70ab78735429661dfb058d831ec3d4a55e121a09d784c7824e20baf0d630411b955e18f528b4f4a3c217430a6185ebc3f1e14d10f7c5478611ba1d230fb585ecc13d61d130afe98f04672956e184008532411ba64610b4887a442b220a170f4b8265c2f2e0c010480852ccd6c21cdd23b08748c2ed61f6b0ed985ecc13961e2b0fe5827ac3d4a08dd169e8744c16261cd30afe82a347f9147618f528b4f4b6c314d334605ad8611ba7d613ea09d0844fd21ea51a745f58692c221b50e9187dac2f661e733c6087a542b4a09a50f988278292c31743046e90d0410fa08c30fde8745c15ce15cd0a6887ec412b6155b0a8d82c6c110e168719f18c674121a0b130b8b831342b4a1d1d05b387db45a216461a7508307cfc41786184009d684176a582113608548c2bea16f505b585dacaa426d210a60826cc3b6616810615829ac17d6161b0a90878342ffa63c10e868264c3fc61f1504e95d686804265a0aad0c530c132565a1840082374b04226c10a91877d42bea0b6b0bda826cc2d0209ab0b1a878f29d430801046e9f88418860a430b218323c2dbe1e230a5982dac2ed61f6b04d9876cc2f661eb30f1587f2c3d4a67210efa857d42f6a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62d90ae7574e62b5e089f0a7785f5cd5120a85044a87b3c149e47590e8f9e0e42e521ddb05ed85f6c3fb6083b0a8d82c6c3e360c9b0b4d82b6c2d7615fb0fa3825ec168e171b0fdd82e9c11921f490b7887504161215a1051c92162f0734e812ccc878c43e360ae52d089fc242a5e1fed119d9bf66132614c30ed18a512afb3721927f059f6611ba0a3d0b9187c8c11460b970a5b85b74153e16130b7587bac13d615eb04d9876cc2f661fb30f598222c12961f6b0ac5820acfdb2169518e85fb6610025ad90b42966446c1a08b90b4082a842be97ad98f428548ab5b34ad9044a8c74295b3715904005cb663a4252d98fa085a02c5b37cd9216cc76d499b17cd985898dc7c3b4631e8a66cc200411ba16eb0af5826cc3f6609ab04b9820ac2dea15f5051a830d413c21e3d0a908798c7ed177598490854842c496759b9888af8a8eb315cd1b7094d0441aa2d1123c85cd6629862d3ca9acc5ef4177963598ef48df04f3317d598ee697244dab320d529a087c6c2e361edb1c8e9620412b6214d10f052566e6221d12b8accfe7c2e8951598a6e826ec138e2c8326948fbdadcb31dcd1b7087c6c2e361edb058382324e4b21f48b52cc258c2bb217fcb92cc5bc49d021d410b9487e843bb6080d0a8d828b47c9d54598a8d8f66ac8b33b110f095116612120c3919c185ca2d0b314c304e952166a0b220510e6a54166192616152acc8c8b2ff330c9323cc93a0487321f1b041985bec3dc947998b948776c17b6151b058d873ec3e8e0b472ecc50e662dd2681127405766619261ee50ac98787471695599b7488324acb33157d053c516662dc66370bcccc205413c55999ab0487874b21149999fd6824aae3330c930be9820cc2a594199ade482ef2fd331d1313a68598c145e090931b855a6667c6274cb34cc7f2429667098bd4cc537412fa08fd053c52a66119216db0f6d82c6c3e360a3b0a638d8f414d14c9999e08f2d2e9330801046e8c13c6c1a1e3d045c852e42db22f8eb84cc324c98320ba90634873942dca08c9056d85b6c3db609db0aed8546c16361f1b064d85a6c2f0e16c70f53828ec180e0c470e938531c2b7616a70fa99386419267e191b1e875743f9a093327489e3a2fc331fff0aa757866139a1fb0b70ccba7411554e198fff918646c7a154eb30cc78342a9946198fff87f342a9e6c193684528663d4a7288b90cc2cdc902152198f0782c7c3f5e1e5f051b93f82d8337ec939d453066cd925dc93fb490064a6620adb0f6d8546c3e361d470a6392b44ea1140198a6e87ffc11be1cdf05378317c18da1f1f05788232415b616db0f6d8546c16361f1b048d82eec2f0e1ea704cd831ec188e0c270e938756c17f61fcd0e6a983a42b3e1f4d3d7487504116a092d0e96821a43e3a0a210e7e8298af5d31fff217482a14179e154f0b1887d44136142e9864987ffc91d215930b0a825e4f1d208692da48553af1d3092d0a9687cd414c548e986499c3a63ea608d3169e583a63a6a171d04965fda6885256a9243482c242e1261690e6a990a419261cf1046482b6c2db609db0a8d82c6c19361efb0593828ec2b767969048a854ccecd179698649858543ea67c692f5487c7414d1616985fd9a4a43e361cf13734c7b6c11914e698568829a2ecd37c690b0a9e4a439e208c9056d87b6c2a361f1b052d8756cf35142698ed18274af8d362a90e78823242db609db058d8326c14760c470fd3856ecb35148698fa482b6c2db61edb04ed8546c16361f1b064d8296c14760c470fd38756c17f615bb29d487352e7530af12ac054ea629ba0c9305789d6a42a661f530f8e9aaa2eb5359a90b0a9e4a43d0279a98ea897f22b35314dd064987d4cc5521f1d05349f4a417823f94af54c2f0457220bb90f128278aad531ea726488546c16125aa9856d87d22d5537d2905de8200c2a060c78b154c324ca8521f49056d85b6c13b6151b058d8326c123616470ea387a9c14761f3b062387e9c2b761d410fa985374d6520af10f8e9f4a4177a15750bce87eb2d6530b1d29949cca615e20a68a994c76a43ea26d813e94cb14418c60b2cb694c2ed42c994d298b1c8b602ea53167505de554a611ba17230f918784af2530c930a999c4a2d25315fb12c082feae2530c932a1487d2415b61edb0a8d87c6c123616470ead82fec3b0e14c70ea08735416661fad05d0879d4b852091d0eae570a63f8609b10bd882344179954298584990a6de221d40a214c5b1c138e15c70a8d87c6c2d360adb0bed82a6ca3217fc98ef283092bf93153104d85bf266242091aa7e4c246c1536151b0b4d85aec114e7dc8ade4c226c2b761d410a9c831e2a7931f1b31e4c26ec138e55c8bee4c571cfd915dc9857899722db931d9b0630537262d16174b27c055726194e7ec8b2e4c23248b930adb04ed8576c2a360c9b0b4d85b1c2b7616a73f64c5374428254110f89831e42a060bbcb364c2bc411920adb0b6d87b6c2a360b1b0f8d82eec2d8e1ea7051d831ec188e1fa70ead82fec39aa1ea52464563262aea0c60b464c59d42f5948c98400823743ffe7d490b4c87a64133215990fb38595c13ee0b0f0f8785a3c7a055b498a6e8324c3f861ef90e7c87f4c631943498fa882b9afa9342893cc496524123a0a690fa88213aca931d2306468afa42ed55949a42499924fc0217430ba79f9243ea20a68bf24c324c163a08690fa987be42c2a0978b324d29243d260b3727f097244113d4a49848e96e44d18208dd0a6e8268c17460c330ba182cb43a462c5105b582ef413661efd1ec85212619260a852bc49be24d712178f3dc48533adf130c9304179ee242e9d578986498753c2f9e7b898b0a87d444a696b89a6c4821a4b72208d31bd8826cc16d616eb13278288a9b13091d05345d6261626558984f585ecc8b131f6b05115e62619261fff046f8737c2a6e0a6f05f79aa24150a0bcf0aa7858543ea209b10fa9829a42c0a1fd30f7c5aa2667c67288a544c768c5a79728985898744c17464a08a144c5d34d6125488ae44c5cd43a816c898fff82a14593a) (ReplayFast.packedGroup 6 0x94d05da878f411862320a78ac7d443df177158aca8e18aae2b1f51238a59c562e860a22a38ad6224136215591b815ac563b9a0a4f0fa8940543df16315851c858e4b1497d159dbe8324aba2b08cd060785d343e9a160f0e8e823446f5a5e18ac8ad320441a96915854282bdc29ee2ab50e7287d44f11209baaf0ac7f0c2fb6157b049385ca417860a150e825e8562f6a1d4cad0ac7d4415e24a98a50ac7f0c137617c7141a588562fb6157b0b94828543c621704a60ac7b6c648174158a6e826ec138e3ef705dc5e056ab220b5104d85a0562f6a481585a085a02e02b559104d8540562c0a09b0b00ac2764100216250bfe8328414114fe5a5f282322efcb1ddb0bed8546c3e3616bb04538271cfd914be5a7409dfc2e7cb4fa50fa454f9610021fb50bfe875342e420c30b6f2c324c1276153b0a8d82c6c2bf61f4704d38735451c21d5cb8f2c7c6c2e3638fcb0f2c7f94124941e5864985f6c298e15a70b948f5543ab956e585b587dac136617b31153827ac3c254ae5a9b283214150a16850f42856543b2a08950b4a85d5cbeca15892c729e396cd3248a4ac72c8804783e56a90ae687734146e0837316c85f5abecb221f04f9876cc1116094b1f10823746d8e167d0fa25ad9611ba4b65858987ef4144553658b9c96594baca099524085759690220a951b6082fac13661f0b0f25825646d8d59658bde9899429664810b8b2c569418ad51658a6e85c6c13760b0704e382ef45f1a15830506825d43a061d410610821e2d4cb099532d25299614921e950f24549962b4a7ba4b132c5d34d8ca0891046685f5ad8cb08cd0beb85374a0ca1f1b0b8d82c1c138e0bbd0ac195e945f1950658bc297242c0cb46a50649501962f0a669923ac57e962e521e090ea053e963e360909108855e96116a0a0d23d2c25d43a817ba59a749d0844fd16ba5864985f6c298e15a710d085d743c3a091d2d525b6962cea1e7505de852d43a8165a585ca8db0417d62c69110f5a69618221d110ea05c696177a51a5864985b1c138e151b0f8d87d1c2fb615a710d085d748d4b1d1d0a8e96a9673421728b552c7a4c3d2e0b37162a8d2d479a142a58ff0824443a815ca584008558429c21680ba52c286448a20948b252c537412721e392c52de344177968a5843989142914b6e59379285d34dab236e0a052c54143cf2177904d85bc96296664c53d92827dc2b5e54c50fd75ec96100208dd3c9285a643d3209990acc87d9c2cae1f0f0b478203c3c1e0c6d1e8185a545bf97925a28293414ba0a5345054285654112a47592312831b42fae09170e8f87b3ce44a0a4ea312c5c5c146e1e9f0ae78793ce44b7825050a85ca43bb60bdb041d8546c1636169b0fa382d1c174e5058bc12da094b3322868b412c2b94db8a17290eed82f6c2fb61fdb0a8d82c6c3e360c9b056d85aec29b6097b0b8d87eec11921f490b78911643a826a090ad088142db8b14c90b3493a043c621f1b0ead874ec2f76157b04939de04fe1209b11b6687fb410a20b513142875041236151b051182b6c298608c904c982dc417d60c1b04d9831cc14160c0b1c6a5331629de0c6d0f775531618da4504b262c324c885256a937888c90415b61edb0a8d87c6c3bb6093b0b238299c298e36e10b94854242b3a392d0eae877a43c3a65850fa954d163d4a50450b948776c17b617db0a8d82c6c3e36095b056d85aec2bf61f470a6d82d1c2e3608c90fa48c9042de24d052e828f2043a826a090ad091d64848a0b1f0a978558c67c64a890f095091618da1e9f32229d114ff321cd4ba22d9114908a09b0b222d56643aba2d3d0ff682394a50948458e6a823e417715045864993a043e361d3b0a638569c3cce36e13242966642eca1f952742910a4de2215090ace8c9043bd21d5d056d878742a361f530b2399616930a0a310558875042de24184a4c2c537439c617330f0187eb2830b14dd05de87ad4a2816e8585da875329d0b4d052e829541415ca7f090ff692a14a50a1d1ea542c31b43d3e52858a9198a1616d6176b04d9876cc17d6161b04c99521629864268b242c53741926161d21cc96424fe121d5d0fa482b942fa6159d056d85b6c13b6151b058d8326c2f0e16c70f9d8311c2b761fcd0f169c66410421cb526c057416153e0c6d0f2f53416113e0c6d052f554163c9e0c6d052751416299267d90f52988142d0a66052f02829943cca1e6f38fc57816ec0a0b372b708227aec0b57d90beb9aa22cc0b0801046e85b543daa0aaf0ff7853bcb04216f4b102c200411ba5d392c0285b543daa0aaf0ff7990162dea0bcb151d820aab00b14c937bc829943cca1e6f38fc82a143d0a14cf0bc791d64175e4df90b948776c2fb6151b0f8d82b6c2e3608c90fa485bc43a823c8105849a7e29bf34e810f18966643e365a11057290c44d3f30a2f2a3c87ebae3f3178f297c85ca43bb617db0a8d87c6c15b6171b046487d242de21d411e4082c24145e56990fd754be69d0259990f8d87e543a762e3319f1876743a267e99290c854246f8245990f68828bc12c61e3119988533afef3170b0b658d1dadef357d9054291d6411ba567905218753c2f9e0a230fb585ecc13d671790b948776c2fb6151b0f8d82b6c2e3608c90fa485bc43a823c810584939e2e2f34e812ccc878c43e360ae52d0890c449cf308af13a68297aacf30a850f42991e4106e17570eab9f2e43c624e812ccc968443e360ae5046b90c44146e5479a16c89d32c8f37cb9274096664d7021f1b0e9d85eec2af616fb0a638249ccf721ee50ec787874ef021d5cb3dcc2b945c661d9d2cdc90ce4de2215091be087d248b320a31056d8276c3a82151b064d85564297615bb1446566e63c6243110ef48b3142be20909051192ae4132614c30ed1874bc3d3e0b130ab1876d42dd609b320c052ae617d6233b04d982cbc2dd67cd8be5cc5ca43bb60bdb0bed820ec2a360b1b0f8d85a6c3f36095b056d857ec3e8e097b05a385c6c174e08c90fa485bc43a820b090ad085e84136216d1219c941642a0a17790e6a50ce6139e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f5046e82ed49a5b1e3d04618288aaa5b63150a6e594b6192609650ab282d94102e1ed705fb826bc3ade08ef0fc9832642f0a14b30f52908b2ac5b1631051c82c242a0a1f493d08879ea945b080104f08a3d42d01622d851c87502845b63c105428733c3f1e642d0fdb85e948859642da0c68ad42885b14dd0ac4873b4eb9a151b056d85aec10f6082720e68746c15360b1b0b4d825ec2b8e63cd057c87564d79b0bbd0b1c831e43ffa1d04b1e6c7f0cf53209c2bee6c7f0c2a0a17050b1c82f0aeb9b091b0f3d907342db60b1b063d947343a8216311e21547362ab20b510e7c50736648262d9043757b369b1a1d9529a653b362a361f1b048d93052cd9b1ced27f251b3629ba22010f538569c174e151b0f8d85a6c12b60adb0b5d8211c2a4e083b04648aad415e24be50b94877543faa0b3d0b67878c414c617b10b2e878b2de9b0c9304b28559439a9574d8649857b43bda0c970e87877bc16be1f5f31a654d368a1a530cb1a6c75743e8e14c70a8d87c6c12362b2131e4555366e0609b0b2a6c29ecc42a1ce5278a565362e361edb0f9387d24119232410af885bc497ca165f1e408776c3b6a1f2d0af18546c153a7708b526c30e4c3c94a4d8b889e392e49b09490aa498936100214c90fb88ad3c2f916c4d8f0e87e8c1659744d850a9de02a89b171b199a99632889b08010a64820247e61684d8b8d8ac82909b08010f4289b046782678d2c109c6343bea15f5051a87c842d01678d85ca8db0417d60c1b04d9831cc3ee60bcb0605852c42bea16510528882829b1b582129865d63671fa730d3a865963612360a9b0a8d85a6c114e15c727ba5c636c31a518d94318f952c31b58410458506363d660bb32f46c26cc2f660b6b0ff58fcf2ad1b17110e7692b928d1b26c115a896c32b51b08dd24469a2d413661ef305e59123456a215b30439876cc18e6152b0bd5942d2891b08010aa4877d4138220e8a446c2374fe1a09b305b585bac96c97f0d8f598ad44b61a1fcb041585ecc3f661f6b0af59ad92b61b08010efa908842be9730d84f691722a61b0801046e877d42bea0c35051a944329a1b171127505d436cd321f49179685ca28a1b0bcb0fe5826cc2f660beb0fb58fcf2a21b17b53086c2ed47f01410dac0695644b7ea1e31050a826c4d41a1f1b04dd8271cebea77f4b506c74ec2f76157b05fd8249c2b4e7f350e6a8246c153608f90a8d85a6c2d7615c72b4056036ab225bf50b94873943ea209b10b189dfd43e3657150a7693f22efeb171b04dd8271c3a8215592b4056fd629ba1ddb0bed8546c3e3616bb04e388504ad026df5863c87564559975f590a088732abeb7f090b94597d6100214c90fff85c043e020881054885a443d2209910ac882f242ace08e70bf38285c112e0a9704cb85e5cd26a0c850542876542d2a1ee7057383264faea089115908245c1236171b0a8d87c6c12b60c3b054387d1c2fb60c870ad388804c16a5774a7bac850429da6b94abbad8ed4ceeb14d105d8878c4121a17290e728747414d21f5d041687e32faeb6fb50baa821543caa17a505b39e5d47fd22e1ebcbac537419261e6d15db82164c16a3c1f265a8745c489e14d10f8d87ec42e3609bb04e38256c2ab6151b058d8776c3cf608870533831ec13f21ec30b6187d4c177a16390ee187ee43e0a26110f18858c4c0ca090d12d48750410422034b7dad9ed4a76a2201305a8f07acf6b09171ff4945643e361d5b1b2e90d243f6153b5b05a90ed2c76b4cb50e8b50ed6783e14dd265a8745c489e14d10f8d87ec4137609c704ad8556cee02151b058d8776c110e0a670b4382434b56a1ec30b619d204177a14f915c856ad629ba0c930626821342a3a60650ebe87d4c177a6cb58b0a89842996b08dd369a8230c29862aa705da9e4d4129968b5846e824ac135650b5b71082532c16b15cd399a8745afe6b4b350b0a8735439ca17290f189de04f02a1de90ea085e8481494b35a99a8324ae66b4d35369a54cd63ea62e33057282854ae2a1728b69ad125414454d3584618530c11ba2aa73caa9e4d6646e152aac9ac787482416935864c99d5429666835361a821b48c6a09170f7685db416ce17170ad299d628c6b54d5351a873b416cd6a35a7f0888043cba3c1f0f738569467c665d4ae1ad564440d96c35bcea85dd4f06a17a505b3879b4a9a97835b1ea9c0d416cd68358ec282b9a906b3fad0ea55c0d62f0a7fd51100900d6cd326f24bfeac7a9c2b4e0ba72b548546c3e36169b0b8b82b6c10760c6d19f19e7c44e9a15e6b1eac5e148baa15a50f368cf8ccbaa1ee72c2a895facbab34c93c60517563cda56e0bceada754122d59d5b36a85372d3ab14dd2d6a85d5411aa22010f538569c2a361f1b0a838b20c7fd266d5a8b285e0c15fa160cad6ac74c42f0a3fe92e4887c6c160e09c7326a95354f4aa15890ad28f7baa9ab1f2528085935629ba77550bd282d9c2cda69550b8b85ef4d4aa565505de8745c5f1a083532a45dd56a2ca17bd34aa59d5614c214b32eaa9cd543cda171105b35cd562e220b670ad290d56a4ca6d5521a05755611220916b6aac2374b04215230afa87dac2bfa28d4bcaacffa4b2ab0bb504a65a55629ba152321a082dac3dfa09b305de824ac3e6a094d0ada89f52acab3b690e9a879d44fa97a5585b396956cd326e58b52ac230c15ce3a0d0e8b8573429a21fb104ad82d6c2a360c9b0f538731c440229950fae561562b9a3fe90e8b912542a4550558f8d85c6cdf29405585a887502ff2b1f5d2fcad81942eb96f9585f0858443a8177958afa877d42a92094904e0832842d016b958f898224c29ba0c93043187e8c177a17630fa95b6565ad62b20a6cac2dac3ed609b30bd9826ac13167498accac5324744215230be482dac10623260a0cad4f245d017e958ee6873babd2b1679041887fe29d2b14c90bf98242c2f920bf10a745ea56a52a1cd5064985b9418d22b14a94ac324c2bf61ffb0a8d85a6c3d4e0ac70fa982c743eb96495b252831e2892b08dd05b585dac13661db30495826ac3c56) (ReplayFast.packedGroup 6 0x558385839960eb3aa2c82a2c1c207413a579838e76821dab3071775178f5a60e14220b110ea05c60e39ca1728a8c1df4546dc16183840085324116214b1052885944501976838400823742d323c0aa341c200411ba40830b6a82754155e1df505e585f2c105609b30ed987ecc17d61e2b0af58db04b042169505898264c29861cd304465820e2e2268fca041c200411ba1fff2ffe82a642d321e9904cc8566429ce165704ab827dc2bee17f70a8782c3c111e1e8f11da83264b2061f250baa852cc2f4a5602ac81c52cc9c062b210b8885c6c3d6e1f1b0ad28569c44023c0aa701d180c6d5a31d0ab01cf02c3d6d6603a001853728c0714dd054285a5439ee08f71e8187adc781616550aaa82acc44021ea704d38569c2a360b1b0f8d85aec10f6082704bd85c6cc79a4003bb5697a743a815ffd8fff98ff42a6e0a6f2f6655ff63f861ea71e0f8546c130e0bccb5fec2b6c107666ccb9fec2374176a7d40b1fec53242e725c7d043287f9c39ae16d70efb85abc18de096f0bb7857243a6251fcb8fece3f4cd9951fd864c85e14b9fa4efd0a598fa74a6194efd8a599b5043d4a46fcb37ecccd4440146fda17e826cc125609ab3fbc87ecc105608eb2d9e50bf616161ccb1a3b573f6150a15950eca85a54a1fa17b7227ec5e942e224b2d347ec73b4806a0ab32366543f6c6fa2b510eb087acc2b66087304d9876cc18e60bcb05b585dcc2a5617ab06189f4b411ea646cb1bed65f43bea082b0fd9877cc2bd61549058982e8c11e2497cbcbec7ffc1439597d861a828d492fb0801046e87ffca61a0bcb0415826cc3f661eb3049585aac13561df30b40878f412920809059087a74dd09627d8b59909f6821a7c7daa268ac82b8fb08010a6496ef410e20c710b388759c3cae0ad70aeb878dc2e6e1cb7050099ef42b126a65240885654112a16952fb259ef618ae08990bd295a32b77b484d2f6682984ca5a1785064c9a2f43c8209410f38825c43ae20929045b85adce37a2b51136087654c85971bd852b85e943a920adb0b6d8276c2a360b1b064d87a9c188e1d270add88804e61a14b32286873b4804214dd0b4a82d5cf6ba16f5041a874b4125a1e1d053187564cb3168bdba9e876546d8226c105f585fac3fd62b5104d9876cc2f660bcb05b5854ac3b565b3d8400823746b021e3d05da85bd43c460a350586928b43c425954ba9ed84f43e4a17a50ed2990b4176e233b04c98530c3b467588b09ec537419265add04de856f419460aa30b518254c10ae1d3d045e8778c8a1a642d0fbb873b43d4a63c10542830bcc87a1f4eba1ec256cd0121d5ab21eddf74ffba41dd04238311c2a360b1b048d85b6c64824ddcbfeec7f0c123a165d38ee8d972efbb6edd20ee82474d3ba085d3aee85bd4106a0a350e96928b42de216210ea09bc449bbb62d904af5d7762b6a1db504af9bc442b5a461119205a7763f86388138eedb4043e3617c70421507763c5a08353dae85bd2ddbb084706238546c1636091b0eed85b6c80115add8a6e98d74148216410ec882e442f221d9704d88256c2ab61d5b0a8d82c6c3e361e7b0b63831ec13761ea531e082a1481bb09e70b7397d76ceba0bbd0b1c82c14aebb1ffd063c59d763ab27a990b7c5ed76100208dd047a87484176a765d251658d7619267f9d0ef682fb48a1a615ca6aec73b42aba555d8fa38531c398e795d8a8d87c6c1936091b0f6d82d6c6a39615db216825dc39da1ea5046e9f9b494b9765d8460969743c7a08c305d18e062b4bb09ab2f46876aa94bb0801046e85bd4186a0a352516878842a42685d0f1e826ac2b5609b30ed982daca8d9685d9fb48598c3cc60963042f9dbc42e5d7f9db28e9be72bf3b14ed20ca5be7629ba642d063b826dc16ee5a9d0b2a85554156622010f538269c2b4e151b058d87c6c2d76087b0413825ec2e3663cd334e928b416821d410f5298f04150a1db70adb97a76147216313a0a831e43ffa1f04b34ec58843a8276ad0adb56a761002731d05b585dac3ed609b30ed985ecc125609ab0f15821ac3f96409d0b7a828d4945a1e2104a6874349d420895314250276100208dd047a87484176a4a2d0f1e85d04118208c30f3e87a3439a637b0b98ec23748a1a7d1d05da9b9b2fa3b08010b7a830d4146a4a2d0f109d1b2ca3b14dd06498562439da60ed0b5e87af41286154305a1854f43e7a0c53327685acce03a1523054287f3c169e654d0f8d85c6c39b61edb2740823243e92324125f285bc417b63c810ea082c6cd412163104bd90102e03b0801046e87ffc16d6176b0fb5826cc3b6617b3049582cac2e5609ab0535878ac1556086b0fe585f34b29a1f1b0bed8531cadda08f50e90876d4176a4a2d0b2f878f42e8208c10461879f43d1a1fed0e69828743aba1f29150a55bb6100208dd0b7a830d4146a1e3d2516878842a421d4d0bfe82a7494121d5d054282474c42a1fceb276d008489db0a85335687f3c169e16f132a68d844119160ed8a6e925b42d660ab31100932b48d9a1ea704d38569c174e15f90a8d82c6c3e36169b056d872ec107608c90fa482bc497ca1729062082cf4297a0909059c9285292db08dd27f085a548a1a526d3f36c2ed4acda6e6d85118230c29862aa6ab36c237416d61f6b04d985ecc135609eb16f4878f2a4db08010b7a830d4146a4a2d0f108b314e8db786d1f9e551b62a56646d851182c341299786d846e85fac3fd61db30bd9854ac3b561e3d2caa82c3414456fad8ff585ecc3b564d2cabd6c56b413dd67ad8a648288c16d609b30bf98242ce28173ad8e59888043d4e09a70ad382e9c2a360b1b0f8d85a6c12b60adb0f2385c9c942a083b0fa4830e42a1209e30b94856b43ea20c5d0fd85dab62ab20b5104fc59ab6150a1fcf05a7995343e36171b311692852a55b1fb10bd8828c42b4217290ed487522995b14dd0ecc82e642f321d0f05478563c2e7a1cbd250a87c6c2fb6157b0ad3888049fc20a85348a82bdc2e520a150f1885412b65b1f413596c230429894b2d8b59827b4efca4fc92ba69d632fa5b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f04a999c55b45ad62b212dd15f4ce399a4682ae99c53442b856d33aca18ac84ea671f5d19b487d1c398e151b064d8776c16b671338bd887ec414622630a099c7e94c4657e338ad387c6cd0996e33848d85c6c2a361f1b054385f6c190e17290e8e824346fa972338ea08ac0412b56233ae1a8763c489e1f1b0b8d826ec138e568110a0954b418f178338f7982f2c891968338f538f07c2a362e4ea819c23342f6a15f4a019d650c56417fd384668288abfa71fa52e1a5bf4e3c627182a7e9d1c4c8fa577d38ab68797aafa7444d04a459f4e119a4354a3e9c7a94fd266dd3366992f4e1532150f044787a3c3d6e768336498ac82dba708010a64823742daa1ed5060b8275c3fee15ef040f8787c10ee09f5159082f2c1056171b04d987ecc3e3617f30ef98569c79a209490aa4888043ee26ba50be4855b42fe21eeeb669c2374b2a60c43052187a5c166e0c8f0eaf85b7c2bba1d7726898ac843a26091b0b8d8546c3e36095b061d82a1c3e8e17db06438569c440255530ecf873341446771505b587dac136617b337895554e8d260a850be799dd43a9d5953a8c991a4c150a15952ec99514cdca677932f29c2334cbe96e5385bb87ddc12ee09b70adb876dc5642091b0b8d8546c3e36095b061d82a1c3e8e17db06438569c44026774aa29c795c3c6e17370e5b8887c56421ef305f99650c13660c730ab6826ac3bd6371f051b5de4e9a260b130ed18264c6f621feb060d826cc2f660c730f7982ecc1816724caec9c59dc106e160f0fcf8745c133e0b9f26898ac84f9b21e9f0ab68b5aaa327150d0e66997d4c7f97e93846e828f42c7a0b970a5b954a49a261776a349c200411ba4c93054c85a642a1e088f0f4787adc56423c0b3649d9bf42e354c93846e95c4c107a1e97059b8577458aa1d77355282dac3ed64d1304d985ecc3a266f138f59873ac2be62f94ab89c2334a0216713a54482c4a8e27086d0f369240416ee1f7704bb826dcdb2963138bc29744ce2257d138448876baba271f4d04489118a9a2716eb0ef58b10c13660c730bf487acc17e62f4ea489c2244181d71138fff9f84c19326212a089c79e42a097e138fff882e4e4261e1705eb826bc3bde17ef050f8547c465e1ccd0b775c84e3ffe6fe33109c7d342b3d4213919d88de42dd61eeb04f5826cc3b6617b30bf98586c15963cd12409c264ce02714c90ed182394298609d3040e98cc2dfc777e30fa682e7aefc779e32cf19af8cbdc67de2bdf1c7c1c2d361dbab5f1c324c2bda1ded049b8743c2f4a4d5cbef1c233439da1f4d061b8583c3f3e7ba30e8f5178ef0c614dcbcf1da78cb3c71f4d058b5a78ee3c61f4d061b5c78ec3c651e38fa68745ac3c75ee3377187d34133d5ee38fa685ebaddc776e30fa687e7aedc73def0baa94b8c95c608cd053b9738c576d4ae3841b873342fad52e38bba9918c576e2d672e71c2004dac640e305898dec43a8a09b30b3987bcc45d224d104608578479a23cf6a071c200411ba16eb0f75827ac3bd609b30ed985ecc18e61eb30bf98222c3ed60bf31e688588c5e9e0c7d188f5b58e10021da3058985bac2bd61deb04d987ecc18e61eb30bf9825cc17e63cd117a7823042bc209210a90859243ee216451b9987d343b4a1d2ea531cbbdc3b4608e5058985bac3dd609eb04d9876cc2f6617f314c75918e3e9a1676a231c23343a3d786385cc89952b0c717853dd15a18ea0c67042a431c32442ecd70638bd294562a0c717551100883543e9244810f535be8e192617db0a638ed042bda1ded04ae5ee8e2f4a7122add1dc68c669e27432a9194202a74714dd0b069b69414197da38649857b42fda1f5d0e9a87d1c118e151b058d85b1c2d0e384d18a75c68e4e863b3726408b4428347158532005fa8e3fca3accaf51ced04a9461ddaa751dd0f4723976a3856d87b6c2a361f1b0eed8756c3f6217b13951c23442ea22a00b151c5c6c13760b07063c828342c1a08612e445528e2a360a8718a75128e101a234d0bd89a28e17421d40a451c26cc3d662450a851c324cf64615ed0ef695c8cb786155d0baa9448aae4714d505aa9448c12b97b23a59182d54ff863b40a591c5374df867c230baa8560c2f0671a4ae91c22642f4a1f48a691c2c6c188e6542aa91c74743eb96523848d8546c108e6542ac91c5d742dd22b8ca491c58743eb97123bba196952a24775830a635848e160e56c2a091c569c80457e238a6e8541c2e0e1f070a8d8326c2d36091b0b638276c3b761d410fa485e8481120c78a111cbd5415357c23bea19650c44021ea70ad38546c3e36150704e39590ab047080d0a8382c1c2a361f1b0f539008e44024242bfe1c776cf68617dab7e1d650cb3854fc384059870c744157c3864982fdc3a1e158f229856f0e192615ed0ef68743c16be1f5f04cf875743d9a1f470a638546c3e36091b0b639470af3870b7504065670eee86424328d287c6ca3870b0737215870e44a2231ea0e1ce8847ca97ec3840085a0451ea1de0a761c2c1418aa0884ab61c271cdc8566c38ec287e3a8d871e7b04bd8546c16361f4705ed8269cff2962c38400853243b5617ab0bd9831cc101608730be48cd042d0178c384d5876ac2f5609b30bd9831cc3de6080b04399c932be871fff37a1c76142a9d4f438ec2853daee8708d5110087a9c2b4e7b438a8d87c6c2a0e6582a5a1c58743a6a1f5d0b068af54298d7d438f6694694848659430f8d82c1cac8565438b0e874d43c597943b4c19650e2e362f190f8d85f6c2b4e606510d05050e3a6a384d28885790e174a79f0b721c5374d30640892b21c53742c1a0a0d059a85cd4d48747a505de5290e2c1a0a0d0f9a9d4a2c48717db2afa5090e2fb614c70ad397e5443414c43aa2187614109d5443a021821dc2e221ced2c21dc10c29de0a8330215c10e3b9a59153eac5810eb4aa4034a021d2e0ccf0614eeafc1c7ffc153a1e9d0eae859a4572967838f3691e0e15066604bdc1c324c298e15a7191652e0e2eea1dcd178f9ae943e36171b058390a94cb054d8397409d60e3e36) (ReplayFast.packedGroup 6 0x1d930429830bc3e9e683304668913c29a21f1b0fd885c6c137617c704ad8556c1086151b058d879ec2c4e0c7b05e19546c3a821631051c9285410aa1f04aa8dc556414f21e550bd29dab49156174315a887accc23709b305b58288afc3750eb360d8763c399e14d1341993b2c8c3763cb0fd88256c2ab6151b058d8776c110e0a3b0b4382434d9d56c1b864993fac12ca156505b28594cf0371f8f0a6887ec412b6155b0a8d82c6c12361e7b0b13831ec9ad54feba5008f07ca402244f0f8d85c6c138e27432dd18256c2ab6151b058d8776c110e0a3b0b438309c121a5ceb0b0e82d74bdd617510468875042e526f01051c82854e4e55eeb8a6e8324c3f861f8d062687df4177a15c30b1c8564c156a1d410b18855b4e4e60a150fce573ae29a26ceb8b0e8324c3f1a0b5d062687b0c3ea61d9d0b9487394105a0a68a875c59542aaa1cb327b585344aed61fb0a7b5c763c3f1e257eabb5c324c12b6155b0a8d82c6c12361e7b0b1387a9c18f6220105b28733c3f1e4d6bbee6947346e05556b8a6e8324c2bda1ded0bf685d4c18de0b5f0faf8773c129e14d104669beac14c21fb104ad8556c3ab60b5b0a8d82c6c3e360c9b048d82eec3cf616c70b43826ec398e0c4d05ae85b0c2caa175505de8b644ee022b910b1c875043ffa0b790b1882c12df57492b0fd8880d42ab60835058d877d42d0e1fcb062685ecc2e864588b1d5d36ac3c6e0c6f0a599b6aedf16684aa6d5ddaac10ca1cd70efb85abc12de176f28d598e2c2e2217b6a8d5dfaac11aa41abb65588802fd57638b0bdb9de2c2f4a4064bb55d44ac3e661755046a872cc15667f2b053098aac15ae6f8ab155da2acb1566cab0aeb9a4aad9571ea705d38fa542a36169b04ad820ece26558abb0559be2ad1570a8f2be1522ae19261f7705bb87d4ac15717370e5b88802fe570c9334258795c15ae15d70b9b872dc3ea61ea70ad382e9c2a361f1b0b4d8256c15b6171b041d9d4acdf2a652aba95cfa54a55a652bb3e98315a8a571fc30fc6974cc2f19692b84669e1829257171127e95c4ae2f420b38a895d172c14c257cb351582b5c17ee09af0bc2852cc53122b510fdb85e9499956a2bae158287c2a3e6073168885e147dc21fb0ae15c5374e8561ebd3be55d0ae29ba77cb0ecc82e642b1e173d0e5e9048ce0571f1b04dd85f1c3f861785155a87ee43f4a0842bbe5c5e14dd9557cbabc59812acf9708dd171099684b61a29cd1b6052f2e16421624b9e5dbe54a32153cb8e72873e2c7971fb114ca9d4cafb970801046e82334b04262732346984342be945cb8a5996b2cf59651cb30e599f4c18ed51cbabc59112ac3977ecb33e9826dafd97178527e99bb2e92464ecb8fa38731c2a360c9b05ad96dcaf59767d30fdb56b2e2b1244cb0e76858743eba0ac70b4d87fec2f0a17a537a65332ede9a15fb05fd9e5742ff544cb8a6e8324cca9616bd0f5e8250c3a861ced2065c58743eba1f4704638531c398e151b058d87c6c1936091b0eed85a1c3db60b5b37ca85e34189a66cd055a823443aaa6f010bd85952e39da161d0fae87d1c118e14c70a8d82c6c3e36091b0eed85a1c188e0c270f6d9592ed496464ab325c234414d1464ba6259be542f4a66ccb525c53743baa17d50fea82cf42f1a1f8d0f168534466214c4b8ac79178ae8972677053c5512ecbea1ccd0e8b5112e39da0b67062b9a12e119a58210afa82ed4cb41604baf299de2cdf161ced062b5be2e119a63c0a7c5de9cc2ced778b8e7685edaaf171589274582f9c39ae09f70557879bc16de15af31c5c52cc11ba08cd30c58beb413661eb304d59c62c3c7a5b0d1a74820acfae627e8b8c5c2ed47d3a15f4b0c5c7b843ac21ce115a88f23c3d654e8b8400823748516169904ab857dc2a1e088f0b4787a3c296617851e0550a2e11ba770b0fee820f43d2e0b370aee8227c891714b335528b15416d61f6b04d985ecc3d661ceb0af9827ac56a22f950e895dc2ef6160b9732fa82334122d7b0b846e9242c147a14b7054f94c2e296655291d4485bac3bd62ee904d9831cc3d6617f305f98f3441292444d3be95242edae614ef0beb876bc2e3e0c9f0b4f8303c3fae1cef0a5985e1494161d1f0ab69b1cc163d4a0b8ab685874163e44f339f994dcc94023c1f122782d743e360a9d0b8d8271c3a8227430b188256c2a361e7b2df9854bc1812274d0ab185bac13660b2b0b9585f3411595bf38ff2874e49e667272b9f9c2984a16617e10ea08246c3a36171b0a8d82c6c3e36095b061d82a1c3e8e082704bd8789c2fb617bb064382d74cde667750b94879e413d260b2b379c7f0c3f9208d105d887a843a821d1b0b8d9b8cc16361f1b0e5a82d1c190e7a81048699dd44f5d44f38ba882ad43c2220350fd88256c2a3608870486503ce1926091b0eed824ec3d4e6f010ea085ca43ea6088913e056dce2f621fb125b9c5d4411a26f00a9b9d298c3d9d637385348326c3c757d738fd987ef477196d73bf398758439c25973273982004d4e61680acb9c200419026a6530b9855b4146d617384668ff4492b17e73a739852cccfa56e738a869f4ca9ce708cd23c15d9ce3bfa1fd8ab39c2e5479a234b52e395e9ce399a63fcad39c30e494e56a73846689b0294e71fe50a925c9ce17761e7b2089589ce119a582128195f1ce10c20a0cae39c7d342a456c738fa699d6298e742b318a75d1ce2c3a1f5d0fa38531c2a361f1b048d85b1c160e42a520a1581ce11a22460a039dcecc1236171b054d8546c3e36169b0a8382a1c190e15c71c2682434629d73b38fe1875044e86163104ad8756c2a361f1b0f3d8589c160e170517c682f0ab36714dd064987af412861d43045b8327c629e08ed0e9a85874150e16870a8d82c6c1236155b0e8390a94894572b38f38875c42d6e5cb2a159c5a1cf96729c10fae572ce2c3a08ed0e9a824b454d221a0b259c78f4896709ab0ed5826cc2f661ef304058b3a2a1673c950f67582ce176208d10b9487674142a7dcca799c5374192614d13fe085b0c3d860bbd0fa982ccc3b86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52678a84877a2c4cf1fff064282a142b2a1d950b4a82f3c2a9e7b473033829842e226e7330ed855dae0cf0b19048c85ca2c0cf14dd2cd38295412aa0b19048c85ca43bb60bdb0bed96fd42a360b1b0f8d85aec10f6097b0b8d8271ccc066c4704be899dc14061ffd15c882de43a0959a78fff94d1c2a1a14d13a93859542aaa62a7048d85c6c2a361f1b04ad830ec2fb609b10f1885ca493f615770b8e9cca2c54f1fc32793826c4e02a095b0aad8756cee02151b058d87c6c3cf616c7063d826ec2f8e57db33019ea6410860b7915c853c9e3ffe1e310b18875042ab241270f8d85f6c2c760a7b3cbd85ca413f2158d0534927ec39e21576ba93d531c9b8e7c270f18858c43a821559209387c6c2fb671832c445049e29ba1fff0acd826ec138e0a7905dc8ae44180a0bbd24fd89e443afa1577043d8288439e221e0be13c53743ffe09b104ad8556c3ab60b5b3b808546c16361f1b064d82eec3cf616c704cd831ec137617fb2bed873542af2205115c8830e414720bbd0f97875043afa233b051098a6cdcf616f10abb5371e19261fff0fca828543fca16150f979d51c3e3609bb119d98a6cdcf615773663826c412b6155b0a8d82c6c3bb61ea7051d87e9c2e521f53336487b0c113a0c330616829a2d98f163104828b9743a8154c786498246c2e36151b0f8d8256c10f615fb0bed8569c13621e310b948739439aa16150b0287d4c3d861ef8bda3c7ffc2f4a1da50abb9b3ec3e5d53478fff8567cfa661ccd05309151ada8f15050ebc82ee2ea8f1d5b0bed8569c966945478fff87f0cc85a57fd0abb85e94bd0e684705e68261c2b0e1d8705c38546c16361f1b064d8246c3bb60bbb0f3d85b1c133609bb0bfd9b11ce88e4d86b623c31e4aa5a0a78ba23c324c3ffe1fe50b0a87cbcdb0e1f52b423c7ffc8d0e3f0304ad8556c3ab60b5b3b808546c16361f1b064d8776c17761e7b0b638266c137617fb26c387e543fca74810f979b61e11a63ac6a6c3c537439aa1ce50b94878c440a2552d051c858e43a820bbd05a8875f42de20a20af43c7f0c2caa1555264382f34950e46878b8d8fc343e361fc91b2e52a1e19263f0304ad8556c3ab6151b058d87c6c910d4c8786498261c2b0e1d870a8d82c6c3e36091b2443c79ec18f60c2704dd9980c2ba663ccaf83c3264e3f6174d0ae6997d4c7fa447b0b7787e7c106e160f0bd782e7c133e0baf058b9501c3e6616550aaa85d5411aa0ab31100879743d4e09a70ad382e9c2a360b1b0f8d85a6c15b616bb043d8209c12f6171b041d9081c150a09cf0b278ac84c40f63cd33015081edb5615a50552859dc3a5e2b212f215501ea7f61fa52dfd9401c190a0a8504e7989f42c9d5007ac109b7ec8d1a7bfb0400823742bea1df53ee582ed4138264b2bdfdc9b0456a15bfb8b4a85e149a1a16a527c554fee296675fb36d587c942b4a6dfb8b3b85e149a1975fb864282a142b2a1695317d927ecc1061676a4fdd82ecc3b571fbac3d911eca8967a730b7787e7c106e160f0bd782e7c133e0baf058b9d3ec3e4a14b336d585654c5f717a50ed293e2c3a5e6cfbb73d88cecc53574fb8b9c85e14d1f616b33e3e97e72b1f71fe51e1a5a3ee296660db37bd874bc3d4a747b11009d9ec9cf56f7b85529d1ec4402233b273d82a142b2a09cf0b2798a6cdcf616773cbd87c6c2e361edb1f818256c2a361ddb3366595ee2c421680a2bdc236492f5797b8ead8d9747ec21fb0a4bdc5c6c1376741505dc87bf42ab23ecd0bec5b9ee56a27792a73dd8c4c9fc1767b864982a14139e164f0ff2830e4ac020ae50e728ce0c3ea6365d0b9487c6c3b3a09bb1abb5d1ee783e09cf05429b6aa88f715673d39830dab0f7150d0f52941ea90f715a504db5c1ee2b423210a83dd794ce27663db0438879c412e21e29049485b5c116e16b73cdd87ccc11aa22010f538546c12b60adb36d58565416ae14d12c9d87ec414ae45bb85309de4af37714b33e5d97aecfd760a5736d582a142b2a61dabf5dc5c44ed755ebb853095aec14ae76bba49d8b552ad771d6115a8856cc1766087314c4876cc2f660c73054285654ce757cbba19d829842f0a57cb05428565416ae14d10fd88756c3e361edb2c9d8295cc1771d6115a8856cc176608730ed985ecc18e6673b8bb9854ac145617ab0f068532411ba08cd24469256a86771785342582a142b2a61db05ab8295c29a2171114aa964ee2f4a17110ea4524ee29a20b56b89dc29042c821d9105c885e443f2215290e948759c3fce1d97042b85e141762095b0aad8546c16361e7b0b6387a9c18f616870b738537419264fdb0fa99cf6c177a1efd04669ff6c13ce16150b1c85412ffb70a852c109be2ccf954fdb8a8e87b0c189957db8a6e9cf6c177a16390a8293b0c10aa575cb9edc5b0c3ab216f8b1edc5374c7560c850542856543b2a4cdb0eea85f542bae3ee124ed85874406949db853085c4418ee61db84008532411ba08cd24469e0cc13660b730615824ac13561e0d0f1e96a34da520bb50fb4857d41862082b05908b6d299b714dd3fad8766417321df705fb8743c2e7a1cbd057b9036cc1b70a6124955036ee056244ebfadc53741926556b3aad8250c2a861d4305a182d4c3f9e30e105a7995343e36171b159087ec42ab60b1b0b438973aeab7519b262d9056c10ca0ad70b889de4c3f6d495b8f1e96a34da521f6906185056e56421711048d85c6c2a361f1b04ad830ec150e1f470bed8321c2b4e6c5b11009716cceea14cf27e95716e2f1e4fd2b62dc5dbc9fa54c5b8a6e8324cbb36683322cd8328c15461cb70bb7874f4117a1d930429830bc3e9e244f0f8d85c6c137617c7065392e6c2d661fa5254d52e6e3f8677930421922ac2f4a4501250a5766e192609650ab282d942ca6781b0e675166ed0664ecb11009c66c9fd61d8eb8cdc53448c35519b85309726c29ba0c930b599ca6c19460aa30aa9830bc489e1fa50f8d8329c953714ed0b895ca6e82665fd30fc758a6e3d6609b30b7588de2b93714dd064987f0cfc3615530e5b874f4117a) (ReplayFast.packedGroup 6 0x15d10ee88feb410021eb30bf99813ab89f080105ca8db044d820beb060d826cc18e61f7306059213e116215d10ee89813ed01e1680a027c7c2c3c9631ccafc7c587497ca2e3b0fae5de3e12362b8d178c8546c2dd25aa8adc7c52ccc4816b8f85f287fe2971f080104798202c116215d10b4093264d01d6d8f8e659228cda1d758f8400853247442229105e887cc42ca20a510be49fb0c17ca152125405fa3e299217950ef293a3e2f920993040e9a162cd1f26c1122851a3eeeb20800bd47c20042992788f0aa4825243fe20bf10b4085dc42f9217f304d985bac3a260b1304b18c32af11f0bf30639877ac3a26580f05895423e100208d90f1c820143a821fd1240a53c3e181e1ecd0b0755c3e4d826b0f04d987dcc50c66182b587c5fccdfed4b0f8ef485ca2e61f1f6b0a7585ecc18e615f30e799243ada1f1ccb056585b2c136617b30fd987acc2be614f32487c2524821e1548a887c532414ca220ca087c2004296208b10e608ba929c1f15a510e885922ac1f1f1b0b8d9083a8c1f0bfb0a63886842eba0c9328c18db84166633bca107da60cab057c0fb59b94e8ab81f171b04dd82c1c138e59d50ea09acdcf8e60878ac07c258c6acd680f8a6485f24299a3340a807c200429920ca90bb88ba942e616ff7ac209860a9fef08010a6487dcc3de614b104588552412920ca90e6082c843ad23bc0a1fbc53743baa0bd50406873ba9bef09850b675d7de7fea17b8aafbc2614b1f565f78a6e874c4b22e4e7705cc85e643cae1df706478263c181e1dcd2b7b921ec2b1245e2ab7bc5ce4f5ed66f78fa48e95412497af784009244c2f0a14b32e488d2fc3e3609bb155a821542f4a1da504db87bdc576e6837119d82bdcfaee15950e8a9de4cbe6e152104909c8dcaeee0b131f058744aaeef16eb0ef5826cc18e61d4b05f9928dcb0217377b648853442ab635c10e7c5f5de192642130b0791b0c7efe15050e8287d4c3c621d3304c985d743b461f4705898546c67c61ddb2e8a85ca29cef14c9203b877242bae0b370a5b85f5c3b9a6277062b87c44b0c562778ac49a994d8ee1f25228b5b1de2f0a0891228b972443e36171b04dd82c1c138e2bb7359b82164896e0a0ca03bc5374d12e41b70eea82f54ef6f7e950e7785e14112227d4bddbc7c44101a27d50a838741c160e17070eaa82e142a360b1b0f8d8326c3bb61ea7042d8756c298e21a104ed85d74119217a91c9a506de87ae1f250eaa98cdc3b9a5ab6bb5bc7694176d56b7a35b87d34a02146b78e9782e942ced5ab784489aade29ba5c910f8d85c6c13760b0704e39acdcd96f160d0506912dc18420afd3521512de9e6e1fb9043087502d16f5c730fa68cf8c16d653810589826ccaccd5f3784008230469e94f378a6e9acdc2c1a0a0d0fdc852d4b66f1d0305de5acde811214dca59bc7d74e66f175d299bc787465a963378ad78227c29664837040085e943b4a0a770a9796d5c576e233b341b87b3c8cae5fd72109823043a2a08950b4087fc42a426c37351b928043eba1fed37ec5a8de2e9a3f3ca51bc59142c91723784d5856ac13661db312cd82d2cb0216c3785b587dac136617b30ea5827ac3f8a1e4505895a0de150a4a62a41bc2984bfae1ecf054285c44792a0a76afebc5e943b4a0a770a979de4c9a2615951e689f36484262863058f8747c2e9a5332a1ebd525cf0ae0c850542856543b2a0895324b856bc113e1ecf0527909f4b12e0c9322dd990048cae174d3bc996d5ceeae1f1b0ead85f6c14f6157b05fd8569cc9ae1f5317198234c15ca0a150b949ac542e8654d79fd88288ac9af0c930ac98585439aa1ce50b949890c3c621fed04d89bf642ef2233b2c7d854baeeaf171b04dd85f1cf4ce2f7925ab56d5e17663921314d52d5e11ba69570f1e820043dfa7415046c828e418721d410a9782d0412c61681063a8fda2d2af08010fe185ef411860ba304218ae4410b215591c0c875042982657ab32bd925c2b5d46578f678747c2b0a7616b52bd925c113d4a57b7888c90415b6151b0eed824ec2e520a150f1885674a4cd54578400878843a421d4cbc2bd925c2b5e089f0a5985ce42f0a45972c4b9d65cc8021ecf26cb8747cb8e66c730fa682dac2ed6735919f19266413661db3058987e2c2d561e2b3ccb5365e2c3a6d32bacbc298456427a9728595165e2e9a5010bccbc20043ffe3c95234b9da5c69ea1e210a9087484100a1d4d05f287a72ed2f08010a6085d043d1946978e698b4f2f52f171b0f8d9460c6dc216151fde54a5e16d61f6b04d985ecc3d6609ab04c59729442e95497a24b9925e3b9a4516a24bc56942f0a5897a526829dad12f08dd0b9187c8c11461693048f85b74153e1dcd228b87c943aaa4b170b4287654112a72170b0952c5eea2e0a610a598584c13d617b30fb59ec8cb8e6179eba8bc52cc2c264d13270b5145e2f0a089126c15645e11ba17753e0b85c8c114616dd3f0b5045e2b9a4122bf0bc7a94f42e14b31e185385e2f4a1776bb0bc5734b2865ba2b30bc573429a263cabd0bc5a143b2a08952a949c85e3dd61db304458252c95b17c17846e87ffccace0c43052187a4c3d2e1597059b87cdc191e156f060f8757c2dbe15dd046f83264b3ce0c850542856543b2a1695046692f9cabce73e6a5f3d13f43aed73e784008288c16d61f6b04d985ecc3d6615f30fe59de52abcf2b510f59826cc16d67fd2acf3dcb9c62ea1ea52245875dc2f4a4ae7110087a9c2b4e0ba70a8d87c6c2d360adb0b8d820ecdf2a66cca573c5c44aacd72e78a598b15416d609b30f599039c14c22b510ebb85e142f4a55673c73c88043d4e15a705d38546c3e36169b35fe5039e3a9e0b8533b385c442f4a55673db388802cecf1d770ad28eddaf6cf1ea70ad382e9c2a361f1b0b4d82b6c2e36083b159087a94cd9a3c950ebb5559e119a4ea0b2b3c7ffcbe0e14df056f82a5c2d2e15370e9b85c3c14de166f0bf78557cc4ce14b334955599e12c622a6b333c54e4177946678b8d9e99e137609c736235a99e2ffa4a678bf5876cc2cd5))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bb04a38271c3c7a16690bde830d4177a1e7d0b1c821643cb21fb90b408300c2c4217b5054487bd4f55e1facac3fc569cf1dd687fb45b95ada90ff09850ee75c1fea77e507fa03f85e52c0ff08e5169e501fe11ca37b0bfdfc5374176e1fe5061c9d6bc3e36171b04dd9e99c17720b7d133b87b8c546553bf85f483254e67e7ebf36d5831b4b83e6a3f169e996fe29861da30a648784c13a60b63040e85f242ad2096937425fafe3ffe573f235f8557c2e3e4bdf0ee6955728d7f1fff3b9f87c7c179e42bf36398317c885258bea15fc2004835e3fb704c998a143b462fed040e87d143d8214f0ac5fc7ffc2e726b37351f87cbc18721709063c87d242b760c9b04ed5dcfeb55e6042ab9fc7ffc2aee1db704bb829dc3b9a257f20d15ccfe10da6c7336d5974fcfa7f1ced19ef574fe3ffe1f1f0eb68317aea7f1fff0aaf8773c12ee172f061c87f94827e086d0fb69b1cc10bd413fae1f85dd4f4e60c6d042f85c24ba4666f7056d8546c3af60844b51fc7ffcd16e086d36ef9e0fc2abe743f2e1fc5c7c97be1dcd28915d0fe299251df0be4822a4c509783fa0d785dd418da503f256f9810aa07f1fff0fe18317c179e743d37888c90415b61edb0a8d87c6c3bb61d8705e68b27297bf0c930fff857b43bda155f0b8f877342ab96ddf8fff855dc12ee516f3cef829da8bbf2b913a255e77e299251df0be4822a4a90a37b0a8efc20042992156904b4879a43a9a6e850fba9cff42f6a4dc9046185a042fc651eea56fc59542aaa1755046a8880439660ab32d579487c3d4e09a70ad38769c174e151b058d87c6c1936169b04ad82b6c187616bb043d8209c2a76097b0f1385c6c138e1fbb041d9fc7c2cba0c5d0f3685edc2eee1d7713609627c18da49010ae698f342cee48351431971cc93320b6b0bb5823ac13661db30fd982dcc2de61d8b0fc585aac14d60beb0b0d85b2cd73e0b15064a9c17c3b6e6c4733019127c3cf21705322fc2ac43c6216310b94875043de20a68b82fc5324b73e0bb7202fd7e7c12d225c0afcfc53242f9208a91fd88530c13a617e3300a88a9ab73f539f0a6e5ae7e8b3e179526cf9567aa73f43af284782ee416fa0bbd36cfc200c54654d9f8a6497a545c25559f8edb9980c2b6d459f8fff854549d3e0bb70af29fa3c3bca22a70f4e82ed4dd0a6a59061853a7e29921fff21d79127ca93e1db705f285f2413261e9d0f9482074298609d30b9488a9c19127e7137425527ecc060c3917485127e29ba1fc320e75627e3cda1d7714318f954b08226c119e09a93afe3f6cab0bd887ec43da208510f3685edc2cee4c1f0bbb875dc63a2286324cc831b416d6176b04d9876cc3b161f8b0b5582fac3c56791f92e0853243ffe0be50be48264c3d3a081d0a61875343eea1e8ca70fc5d34f43e08d5110082334fa5d7a1f846685e143e9a4d970e8f5c87e5fda0992a90fd6abc3cda0c56a10fc202c7caa4b8eae0fd3654b8e56c1f85b195b92983f3c1f2831876daa83f0c931a5f93b2cea66581f8bae8547465a9481f8f36859b4163d501f8ae6895fac03f15e50b125007e2eaa2201199a94562dfdf08010a648237416d6176b0fb598a1413661db30bd9820743d6617f3048585aac10d609eb0be497e0c3c260bf10a748258c2fa21e3d0b40878d4a3df1e590f3e587be13265f830bf5876cc3d556eef84d5876ac136617b3050d87facf1dd7aef846e8784c7f62096337d68264aa5df08dd0a6e8288c2e8608c30f1e87bf4177a1f350eac8318c2df978ef86498531ca1de48ef8fa98234c132550ef84ce8264c3aba14c30ed18f3b2dedf08010a648237419260a230ba18230c3c7a09630f098268cb26a1f5304ce875743fda091d0b94859a42f921f710ad4879442e1a16810aa687c842c99516f8ee69f9bac2df1679254491ebafcdf766f0f8d8569c44026ba4bb37c53742e360b0704e39acdc141a160d0f9a822d4d485526fac2089b0448a26a4ebe37c2004299208dd0af285e542cf222550ffc82fe42d02083104ec85f243c7a09a90f548230c3c6a1e8cb7d7c53242a2a0be50be49160c132547af8a648784ce75e151505f293a3ae75f08dd112a9d9cc17f143afb24a829e2fb5f09bb04e38b20cd66e6494bad7c5f6c17f614c70ad3873546c7a17650b9485e542cd217e4b0d7dcd643a4541af8fff9b864b8e6096d05b58558c13661e1305f58dea2f55f0a9d2a2b56abe2eaa78e6b557c5c6ccdfa778eb957d97dc3e6616550aaa85d5411aa22010e5982acc3d4e09a70ad382e9c2a360b1b0f8d85a6c15b616bb043d8541c104e097b0f2385c6c138e083b369785d34299a6bcf26e794cbae65f1da9364054cbe564277432197d645cfa5f6cab2e97c7d343a3d6d2f846e904bc2e461f2304c78247c2c2609eb0bd987dacf5b25917324b82a7a825f08010a649d0bc18e20a710b38877243cae15d7059b8280495ca7c2f0f42908bc71fa0c56a117c28649c1d7c2fac8b90a942fad6c2f8aac875648331742fac178323c183e1d312c8b9a95ab05f4bcf054287a14d79e67cf3e0b900be3d9e0c0f05278ac84783e66030ae698f32cf9f17752de79244c55695bcfb4c19fb3ad79f43cf0a6e52f3e29ba76cf2f679b73c879f1dd505ea9645cef6d6dcfaae79373eb22e75cfa48995f0aab9f2b2124e785624b22e7f4f0ee69a18a939f61cf2c8b9fb3c14ed61cf8ad294042839f1ffd05e15fb3e3b9a7742af67c77dc2d5e5917332b5db3ee59e1df70b579c7f42f6e0a190ad29b63ca21d72cfbe679193aa59f15a514c49cc3c2a457ccf85309ed3cde9e668f30a79fd3c556a68cf0b3b87b34dc8568cfab549e7c4f7461ecd0e9795a643d3d7f4f860799b3414ed6f4f8a6e8775417aa16ef2f279e18439dd7b4fa42689b0467c624511a0695f0ccc9e754f250c856dc14ee51590edb5d53e29ba0bd50fea90fdc18ba1ea50e899b1cc2cc657aca8a7ce6fc8c1d614f93608cf02829f16ef06489793e3d9a5822b727c57c42cc60c390b12824bacc9f41c33ac75193eb89e584128c69a93e1162) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcda18baa82354150659170f36831b43eee095f0fa495bc4e87a0adb0ace85ec43f62151b0b238dd54174217acd8d0c5e1568020a832c8b879b418da1f7704afbba842eaa9ea1b7888c903dd4338810f8d85c6c2f4a3240fb50c5dd594021f776760857c54042cca10a8382c1c2a361f1b052d8776c3ab614c74950b79042e5208d51fc664a863f92dca10ad09c1ec2b6208d5043487d73b94337550ad887ec42b0a1530e650f1c85494217851c40932043e360a4759806928751421ce90b7485d74398e0c9b05ad85e142f61a8a18b948776c17b617db0a8d82c6c3e361f9b04ad87d1c29b6171b0bae87d752e421e810fd085684e0f6080d0ad882e151d8197218b4487504135a3594e390c7ccc2caa15550baa823542b4acd210a8d8256c108e17b10fd89c1ec39d2ad210b9482f6c1636165b0a6d87dec15125a730a986b4863b52b300e690c246c11b61ddb0a5d82eec3cf6177b0b238589dac4217290f94ac4843a8237550fd88556c16360c476ec06c4863f8615a10bd09c1ec2a4a155b0e5782c6c188e0bc3688088a74185e15e55b109950c3f3db6218fa696653ac4308010a64859a439d216e90bd88556c3ab60b1b0f8d831ec188e0c2704ddad0842c4208890f848257c395e166d13a69e23c2dd609b30f5985fcc2d023cd10be485dc42c91b4218ea0bf6057042095f0f44859b4b4e6683706176e0862b5a0c8905fa9950c3f8609c30e969dab43f821e7905dc9f7341671a0218581b8f042eaa08d57be087f2439d2de410bd8a9e0592827232fbe0e6f042a0e0b070a8d87c6c12360a5b0eed8756c593a201cede0dc1ec2a619bc1d3c0b25043a82091b1f868546c2e7616bb0fac829e3c783b9c10fe4be704141a1fa146e08546c12b61f470fae821a50b818dc1846d8dd542d1209ad0bae8731c19360b5b42e0c5e143f61f9c1a0ff82c1b738399c10bc2b79033383160d050687e850382151b0fa385d742dd209ad0b9485a246cd20bdac0e0c246c3bb616070ea085ca5a30217c11f0873b062f0ab6c0c760c2e342da1f6c1be598311b6d83d8c1048d8746c2e36151b058d87c6c12b615070fa387dec3c0e1e470bed8e2042f621fb10f99859542eaa1d250e5794105b9821f510fa7773066cba17290617828c413d20a8505d68557412be0b750b3682034141a0b8d05819a2dc3f3dd8c18fe1b56043e6616550aaa85d542b4ac6416f20ad5043a82a78141a087e7db682095b0a8d8776c12761e7b0bbd8589cde0217290e9282f0c3bd2d1010ace872bc12be166d345b76d062f620a3105d0858c42e520c2f05ed82a1416361e470bd69298c2cda095ec1a0fd5042f626c913780876842a36173b0b5d87d641771f541a6918556b6a831e8168a085cd42ea2080d0fd88256c2a361ddb0b038591c2e52780905ba725061606160d0be083084b201d1418fe1a7a042ab60b1b063d8309c138676ad0fa7779062a0e1d0705838546c16361f1b06238756c2f621fb1378085f05b601c6418fe487ca5b882150705838546c3e360a5b0eed8591c3a8e1d5b0a638b2742f621fb10a9882e8410d217ad7e007710629929b810ea0a9e05b08217b10fd8858c411a20c2f0fcf87d34150a28630be482f94b329d84184ad8556c16b6151b058d8326c2ef616470ea38311c398e1d250e579950d6602091d0fcf82dc42abab1810bd68257c2cda0c093c479084c2b2a1648d3c0c2c0c141a0ba1043085ec468d20c78cdc0c7f0c3aa21fb104ad8556c2a360b1b0443831ec188e0c2756c08270ddb01fd818b068308414f1dd81845a824743c59ed81fac0acc035b031d1d0b9a824344069f5818fe0827e43e9dd5819c4087c6c3eb609bb047d8241c160e0a4704a3a4204296615a57440ad2054102ee80d8c0c79d43f39d18184ad82d6c2a360c9b0eed8731c2e52175d0acea84033d03218d0fa77ba06ca861f9f454085ec43f629681045ab6c032d031d41378087684146216310a8d82c94177217291b4687e6c11f216d0c540c7f0c12b60b5b0a8d8326c3bb61e7b0b138731c2e520bc30bae8567413d215e904afa840581026c72da40c59b412be0bad0bd6879d42b3a1d41045a874b499021dc11c207a2061606a8818b068283418f20a790430830843a8190818f92821550101a081a640acc038103d1010ea06020736021ddb0a8d8256c2f621fb125ff82c0c2966e701341b830bc4ad61f4ef380c59b412be17ad0f3a82fd43a82db018ee0874b33603f6010a8d879ec2c4ece016980acc06123a6380e980c7f0c2e520bc3408082d6c19361cc70bae82a742b3a09e904afa84043a82d10132a187e7de2020b030506856d43b4a166d118f872bc2b560c090ab1876cc3e560aacf880c52cd6203166d363974406150a0c2f7080c28e43e09a1018f4082dd46b2981018bd887ec4de0209e9051885f04175a79c2e700d3205ac021728fb00c256c3e8e2080eb00ee804398e0c9b05ad85ec43f621dc137806e8062eba159d04f887a04104279c2e500c56242f4a7dff0f998595411aad8015a008232578024ea2fe00c7e742ab9bc01848d85c6c2a361f1b04ad85f6c2f62732f0fd86d00615b61edb0a8d87c6c3ab617b10fd89c1ec39d23754ec00c7d2415b61edb04ed8546c3e360c9b048d8776c2ef61d5b0b839da8c3a4a2c9d0bd887ec43f3e1caf061787d34154a0a8525ff82c0cc7fd4bff8b06828342f8268a2b1ffccf8c835e68b6beffdb7fc2f0a5340b6ffd5bfcc3fe08c92f7f823242f0a391d264082d6c2e520c9b0b748eadac3ff1edb20ffc7c6c2f0a3880af7fc776c2a36095b0bc28e472adff091b18909648a8dff091b0eed97e92b5ff5c730fa68cf8c9a820b6b0bb587dac11d6582114319266413661db30bd987ecc189609ab0e7582fac15e6094b04358586c2d961785383f82d542eaa687f04369adfce6fe17a504bb5adfe3ffe17a50abb5cdfea2de17a50edb829dced6e49010ed2955fc7f61757f85e187c12aaff08010a648237429ba14c304728768c13a6587f0f09820743e36166304b185f2439b6) (ReplayFast.packedGroup 6 0x14dccbe8c324c3ca609535de8a4b457da21f9edde8c7d3c1002bed10fcf876153ba21715054a826546d8239f50ff58306c2f660c7305d98302c48a2484ecee8e174410da15a552e888c7c135617ab04d9831ccd14a4ff6d2e8ca62448a252cec2e8f8b45f3a3526f058188c7c135617ab3151826cc18e61f1b0fb9821cc190e1e871228852c410a21d351f886fb470da2ded1e76888c7ddda326c1122895c3b9da309ab0ed585eac136617b3063987dcc10160873696861b462e2a0a9504ca8db0473ea1feb060d85ecc18e60bb30605b4b4648a26182c968c7b35c5a3169f7e3085b85992225b4fe68c7d3d79a3f4d10ba6ab34519a21f9ed668c73359402169ec668c5335c8c1f4d1eba8854343a621fc37bd0877342d3e1de3054198ff418da095f4f509bc4415b616db04ed8546c16360c9b0b238301c188e15bb0fe38210c18f20a790aacbc0443a821e2d0bd0821741759d7518fcf874c5c8c1e751856d8276c2a360c9b048d856ec2e0e0c797ec0988b356a314dd0eea82f543bde0a1f0b779793c39dde3518a8d8326c2d8e15bb52a87f54612360a9b0a8d85a6c2d7615c752a873546299217f30ec587e2d132217c8caa8c78643a321728d2a8c53749a523ef7053c7e5462c1a0a0d04109984332a31f073f1185a6c3f821dbb053c7c5467702712ad8a8c75d43b59d1518fff8737c5c41e151e0a8a85461506bc60e0a8c324db922086504b28559416ca0ad70afb855bc3ade1f6f0614858a43f2616530a5982a0c2e2217a55d28f8945452217af31fe831b410de35357928c2fecd2521f1b0b789b9a3c4a308d57e3097c1c18da086f47488543450c6483524cc971cc16d6176b0475826cc3b661fb30b798762c3f1616ab053582fac3c56161b0b6587a952722151b048d8766c2d8e32410b6d87b6c13b60b1b0f8d8326c18f60c270ead856ecc79afb910fd885ec410a21ed13c8f8733c7e061f8efdc8c7e3d772314dd28e682be43df21d410eac82ac416120bbd0a9c96323272314c90fcd8256c15b616bb043d8209c64821f49046498f343a360a9b058485c242de20b1b0b4d858bc2cb6097b0f138571d60c2e19178c8aa64790c24d9f202f626462cf26b8ef8c8c733cfb9a0ab10f7c87e3bc32314dd0fd885ec42da21531057c87564177a1639063c9127c3a098e918bd7858742b9a4d5d054eb6a441236151b04ad87ec429a21f8eed48cc9043db61f1b18e88756c16d617b104d987b441856092b330c68a462c3a8b112c04bf2463e8e4ecd0a63772476e2217112d57ad24359231eb3210f7324613561dab618885eab69230a836a48c5e942f0a78e4f248dbe55b1221d1b0b8d8b5ac133ac090ec48c324cdf2a091b0b8d8b5ac2a361f1b0f58830ec2fb615a7423087d4b81230b1b0f8d85ac42a7637c14f88c5f6c298ec460d788c787410ba46090fca877a36e2314dd06498310c12861d430b9b8223c12de1edf0a9e87cf417260c530ef1bb4431623150d0b0ea978366231d5d0ace85ab42e520af1049670c46136617b3063987dcc101608734f707b4461506d7e105cf98ff418da165f0b8887f0c2f4a743d3788a7a8415b616db0f6d8276c2a360b1b0f8d8326c3bb6093b0a5d87bec2c8e0b27051d87cec15f60c0706238749c17f614c70add87f1c1086dc11048e9295c2e5215090acea48442f0a0a79063cbc8443dd2081531aca20441671f2118ef48735478a26f00c908c595411aa165d0ef487ec4de020bc1053c77047602216550aaa82355c82217b10aae827a42e52668105a77904618bad811420871046134a5c1ec208c29e5e0220a6305967604615e216f13f4885ca4de021de8c408c21843f59f0118610826d360231d5d0bc28567414f20c790b9482bc59fc21cd505348dd5446ee0a39048a73f8639ca51810fac830841659d7e18b0ea0f8537c2cc610baa823542b9a6f113b51a7a8337c315cd37ca8246c2e36151b0f8d82a1c3e8e17db06268557411a22a14c1f0f09842cbdfde1856a8285c2fee09af0ef78287c13de0a8306369cabb6bc30c932d5787d4ce3ca15a6d2f0f6b841606b9e10541a8d8373c3a9e10ec887e441506f0e0d4f0c5374192691e10f5e8754c16a6cc60c8f0c53759dc21dd505ea826bc3bdeeee10541873bb3dc33e5543707bb863d9a3b350ffa73b861506e6e16b7096f0c2e3dd6e1cbb0876bdbcc1e6e1860793c3c19224b42c370c22c4993215d1316176b861926bc615270877b4192e1e370a878743c18de15ef0ef78757c16be175f0faf8217c3aba1f470a638546c3e36091b0583a53856ec2171eca70c7b34d34a7da2d270e43843b221f910eb38539c3fce16170acb87e5c3e2eb7617870c545c3a6a1ecd1fd06438756c20865056b857dc17ee1eaf04d7855bc3ade1f6f0477821bd2ec21daf5bb0ff18418da5916cbb0c7b343eba1f470a638546c3e36091b0b6382c1cd34a4142d5b0c537592c2f96151b0bb5843baa0bd520a7873bb46c314dd06498328c2d46169f32a187b35ed81ed618a6eb79843b0208410e5e8303c9e1e1d3510d087c6c120e0b753ddb7e58629ba0c9304a18750c193e1ecd26397258629ba177568b087af598c1d161e0b082a642fee1e8f6f3070587acc20ad50ffb8787dbcc315cd208ba71843e3675330f6d87554bf1e08c8eb30ec9842b9a41170fae9650c3e361f47046387b6c148e151b058d8776c2d0e0c272b256c98616461cb70bb785b7c12bec261863696e3cbe0dfc61b0a79193b78c31e9705cb997d338c315cd37ca9bf243eb9cc618a6e8324c2d7a09430ea1857348195e4618ae6bde8348c30c9b0b3d71186572a1d5cc230c324c2b261e1d3dc1856742e5216e53994721862bca4d9f0bca7c1862b9a541ed830c2c549025d0618f369f05b20c380610b898567492220ca6c030c5c4c114e0ca70a8d87c6c3bb614c70b94824743eb9f7a18a6e8324c16460ca3055185a8c3d461e530bcb872dc3d1e176f0f0f85b7c3a7a08bd0ec98214ded42169f58d0b36842f0a38810f8d82a0c3db659170f369748c3eed))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x156505b287b5c17ee16290b2983264fa2617853a3985d54ab061f1b0f2d8756c2e8e14c72f0c85ec42ea2cf890a8d8541c2c3a1d350aae8203480e6b1810a9873e26123616c743c487504d66e1f070ed085a6c3b760c78c3c4c246c2d8e6e42ddc4c5375e3121d9905cc8555c3b02173d0b0e874d41122fd890a6a82d543eaa39bf37d17f62682461f1b0fad826ec1926178505dc85d542f4a1f5d0fa38231c2a360b1b044385a1c184e090d2295944446faa1dd344c4726263d5a1de8c4c4c27c450b1f189c8c4b862419324b22c8c4e8625c3130c99395968626f28614d537d187c6c2e366982ef44c324c298e15a72c0f886839d1308c90b6d82c6c188e1d270496874b43c3a0a62e344c2acc4402165d0f538546c108e15275544c298c3c59ca898e5982accaf85f2898eae87d1c2a361ddb049d92c3b4513175515db70a2619267ad155847f2275912b7097644a7226fa7e72aef644c5e9414adac898a6ea7c2412821e7104b8875c412ae0a575b8487f5c3dda1749056d85b6c2a360b1b0b2385b1c188e14cd7b848744c1626166339888268c3a5a1f350b1b9a32417799f09cb849cabdae12b7090e76829dbee1314cd19f16dc262d9a5b8eeb84c5dd5361197098400823742d321e9904cc856642fee8b090f5b66c26e55e1eed19ef6ac262e3669833ed762c262f4a3d02f984c2004a20208dce984c32443dda78e4f184c2a0d2a121eed052760c268c1e6aaf0f8d87b6c157609bb04e39199cba4608c9063c90ebde2a19509efe88293bca13a1516bd883214150a16850eca82254150672af0f36ac4252212d1090bbb6c4262b6ed109f2489e3932213fe097084e04257c1260830ebb60426c1060c56ff04d820c3b6dbe09cef8829853c1314dd0ae68ac842e221eb10b58859dc12361d1b0b8d82a6c2f6e151b058d87c6c2d3616bb043d857ec3e8e17a70a9d825ec2fb615a777d88571c176ef0095a0485ef411860c3505de858e42f72085905d1a7bc3681314dd65f882ef5d01208dd0eac85ee411b2f3f105da8258c2ff9e8098535859ac13661db3185e7c02611ba14dd0edc87ae567e2cbf105de825f42afaac312c9a8d8f4c4866eef0ff6878f4c50a0bb505118530cc3de37b104c9826cc2fd60bcb0ed987bd42a560b0d369472fc611ba1efd79f8dbbbc3c79b3f18a6e8324c2f7a08c305de87ff43e0a16150fa98234ca9ad9df1bc7285edc2b9a16776b7885ef411860c3505d1a47c5f1e2267778f887c6c137645df042c879f410d61db30bb58288be3e31e673aa382674d96991f1848d85c6c2a361f1b0b5d8569c8bbe08594f78c79f43f560c6b04d985ecc17d61e1b3c7775bc611ba14dd62788246c3a36171b054d8546c16361f1b0b4d85aec2bf61f470a9d85f6c2b4eefb10ae382edcddde1e3d0f7e82ed412c60bbd0eac82ee411b217fd0535859ac13661db3050d85facb0fdc4f1fc78906353ee1f8f1efd89dc043e361d3b0a639d51c133a9f110eae878c41362af117078c2d4542e1a0f1864987d4da362099d0b0a951643e8d9f71e1b8826cc16d6c1710511873d42e8614c375b887c6c3cce75477cb8826742c2a1d591308899dbd6e308dd18f4878f43dfa7415046c830e4176e096335338264b86e308dd0a6e8322c13560a6b0f1e87bf4176a267705be825f5f2e21f1b3a0a915ec187217fd04b182edbf2e31d5b0bed874ec14f614c73aa3a70c4133a0ab105a8a7c443abaaf1150b8c22243a81c171846e82f2c16d60a1b05118530dd4e21f1b0bed8531c2b4e7547287785facddde61ef0ed9878f42a560bb5369482c343de9ea7184008237463d21e3d0f7e82ed4e82a1ef5061c828d4176e168104c99299cd4b1dc718f538269c174e151b058d85a6c12b6087b04bd820ed90e2a4718a6e8ae442c721ffd0aac875042c624ec30ebc826c390e314dd133b9d05416fa0a39202aa70c3c0e30ae52c9a9dab548c20c66ffd8c5a043fe21624efd8c5c6c56427500f7d8c7f9439aa363d0b94878c5b461b7b18b88b80c3af63ba3170a8a28c416ce17b70ebb85ddc29660a8313609cabc2b9a16770bc28cf8c50c64999241a971cc16d6176b0475826cc3b661fb30b798762c3f1608cb0b55826ac14d61ceb05f5821ac2c3616cb465887c6c2fb61d3b05fd8531c2b4e81b10f8a8284c5a7ad1b186498234c29861f5366588274b036392b105dbbbac4192a65bf04c97bac6299286b10bca85d9439aa08150ff285ca43b6e1f29649885f230d6309e50e6a9d6bc6c7a172904c997e0db46214c30f689bebcdd0a22a6c958eb2c590c21db75830a0ac6192617950bb2873542c2a70e8f658c5d9476b9acb1864a9e3bb99631fed2a84632c62992171b04dd823ec120e094704e38ac843d4ab0b105dba98c4162a0c952d7f97e7c3992096966a86c2c611ba14dd0e6290ebdb6620b152d7f9423c1772085905be82ef43dfa1e3d0461830d43cfa15a3169e65cc611ba45df05dc85ef411b21e3d39fe85ff3b66314c94498ae4c42e520bdb041d82c6c2d361e270b3382e9d2a6217c95498857e459720c930fe182794132608d30fa9826742dc6bc313c84654c62992c9312d7f823a42ed26e85360f6e4c629921f290be4b24c552637fbf0edb724c617ca5e94c498c20043ffe16690ace83224102aae310ef487b4414621d4105a087a74f42a1680d718c2cecdbca169b0b718259c3f5a1725130899e434c63504105dbb2185f463b0612d7f6e8c61506aa30ed18c56741912af110eae6a8c778c21e6d3957628c7c2a20c56f918c532416d61f6b04d985ecc2fe615f30be487dc41891bc3184ce830544c219c3184fc9bf4c1361ac3185c2827e3986317d70ad79193be8631ea705d38546c2d361f47041d8e853886316cd7e30610c619261e7104b887f5c11923e8d192a9c7ec15b60c6d0a8d858dc3d4e5336f018d6abda921a031864c8b5ac85498031a004bff4615b6e35104ed77f4619326496cfe8c30244899efd18b8d9f6bb5fa30a83683073f4610020ac104ac7df46193e1ecd05cf75f46d85e) (ReplayFast.packedGroup 6 0xab3110087a9c134e15a7280f8546c16361f1b0b5d821ec104e097b0b8d9881b3c330801234796cb42d01ce19c00c82d9c18ae1f770bb385edc16ee09b7052b831dd8e5272af063692404119afc61680c859dc50c61785740cbf0a43e4a76b7241a971cc16d6176b0475826cc3b661fb30b798762c3f160a6b05f58586c2d96b06169b496bfc5642171b0f8d981fcb0fde81991008569c3e36171b159087a9495bdd0198ae69650dc03317851590906aca83d8019c974a75a43c8209410438879c412e215710eb88559c2dae08b70b5b85604119a14dd0e76a1ca418da16377e30acba42b9a0c3713608a18c67c65c73241ab104416d6176b0475826cc3b661fb30bd2964ec2e2217850b798322c3b161f8b04d5829ac17d6161b0b6582b6c2db61edb04ed8546c16361f1b064d85dec3d4e0c07062382fec2b7622010f52a5ba429ae6a4d0fab859e48f5e09a30bf1874b52e620afd04da65ba78dd2b06169b487d5b8dd3b0612c3f832550561bae9864982b6c3db63d410a8d87c6c133a1ea72f406cba62f4a1711421864ba614821641054887644172217910eb387f9c3b2e08570466873b50e520c6d0f8bae3a411aa22010f538546c12b6171104d86e3a629ba178549b485734162e28632e39920d416d6176b0475826cc3b661fb30b798762c3f160a6b05f58586c2d9617a50b88826c412b6155b0ead8546c16361f1b0f3d85b1c18f61edb04dd9748c2e121de70552ac18481bad369d4c88532326d30bb171b4c324c12b60b5b0a8d8326c3d4e1cc7259b675a7f8d2d2695ab4b69a42bae16af6ab46d5a6119abc60eab4c5375b4d20bd50fea876f4143e0b81062082cf4297ac4312c8b821b5fbc217a50fe185e142e22cf2977948ba043e361edb045d82aec137617c7250a9ec443e920843041d85c2414f2169b059c87d64174e73ad1dd18c6fbb4d308cd4394821b429ba17a570a882e64151e26a0e934c5374137a15bd0e7685c443a62f7a0fe34c53741926174d4114a21a4137a15bd065182a8c2d461ea30e5b85dbc3a7a08bd7e3097c1c10da17114c34c5e942f0afcd0d434c5d5411aafcd0c434f9ea5d75217551100879743d4e0ba739578546c2d360c6d056d820ed6f5214dd0eea87f54167ac688dbd4f7244121e17113d8879ea629ba16bd0f5e85cdc12defc612f83821b5c2a1eba9f9d4877dc2d5e1ced70a87cea629bac5a90ecc82e643cae173d0e5ebf184be0e086d06368243c2f4a17850b8882ee4942ab5a98add87c6c193617db04ed9ec438b5314dd53948775417aa1fd5062082cf4297ae7290436bf7842b9a16ef2e3982dac2ed609b30ed982fac2c3617a50bc285c459e52ef295a54857e555521ddb05ed85f6c2a360b1b0f8d82b6c39764a150fa485c241671aaa98fe19ec4415b616db04ed8546c16360c9b0a5d8591c188e15bb0fe38210c18f20b390b8485eb43b5a085d59886d2a62d9e0c4f7854828542c2a98a9056d8546c3bb677f16744662a619267b11041d85a6c174e48eef854c324c39aa17650572943bc5c661f530f8d82e9c3db6169b4f94c20ecf621ef298afdbdca417f5cf298fa38531dee53151b0f8d8776c3db67b10f394c73b4e55da729f0a8b1ca610da87298e9897c1bf65317d7048b829dc193e1fd70607873bc2d3e1daf0a8b856bc1132f9290f42a54a46b6aed290f52bf22410da8e28f694c5d3598620a610bd29e3943d4a086d7e44654a6440215a70f8d85c6c71fa5aaefc94c5e153c5281290baa888043d4e15a705d38546c3e36169b056d85c6c10766f953fa7604a62f4a9c89043685c44c0859e298ba6a98a410dad6294714c5e94f1ca50552307758a644025aaf282a8569b4c531711219788804149e5d2f27659c66b3453086d60a87a8a7c45216130b75827ac485a09b30bd9823855921e2298436879b5c2a21776c114e8544122dfc298541abf44be0e086d0636a28c5c2a2490172849183c8e261f1b2a0f89b04906a16772e398a18c93320b6b0bb5823ac13661db30fd985bcc3b161f8b046585aac13560a6b0e7582fac10d6161b0b65a32c35f9315fb05fd8546c3e36091b0b63826edcf932b2121d769f2611dadfd0e3e4f8c25a61187c9cf2482e7bf79309cd12276ef262cc632cd0ef466f26c45a1504f5e4c58c43c621d417fa485ca3e79308510f689e47ba793f2310af8877a3c7931fff60648567b87930acd050cbbb43fb931fff0bd2876942aee1f2f0b369084b9b931fff70e4855dc2f0ae9c935bf910a4f81e15070b838546c19361ddb04ed9cf2bd393091b0a8d82b6cd6fe1f495e0082323a393169b0ae39acdbc3931fff0fa6971cc4d825673143182dac2ed608eb04d9876cc3f661d8b0fc5826ac17d61e2b0b0d85b2c2f0a9ac90ed29204c3e5d9ac98a6e9560c3e361d5b0bed85ec43da28cc9048d82a6c2a36169b0b5d8541c2b8e6b37053c828342c1a0afd3a94633263ffe2c9d05e79f1bc3e5ed0c90b638546c2a0ea8c90406879d43a82218d0aa76a326116a1d41051885ca43e52cd50e864dacdc875e7be329d16832616aadf48e064f35253e9180c984c29b11bfe93171d0f78939a3be931f5557a467d26be86f74957a4d560d9e931f1b0bed9c19bee9355830f8d8756d32928949054d8546c2d3616bb0a838571c29ba6b370b068283418f20b352d9b6cd2679a2166d0bf9826cc2dd60b130e898798c6195bd498b3689144e94a44b328078c9d39a931d5505aaae52412360a9b0a8d85a6c2a0e15c7359b874d42c19b949b09187c6d32931d5b0bed85ec4e5465e18c4a4c5ec496e65e18d8a4f05241652a248c8a4c5834141a0b353a9470527fc921f5528517f927bc925bc325917792611aa50a2cf24c537419261fff04a18750c3aa60b530a6f97a8db492ea48d324c79ec12f6151b058d82f6dec01da49846a966cb34931f590fdc7a9262c3af960d524c246cf4221f49046495bfc11aabc00c924c557429aa095cd124e312417ae09af0448aad4487ee14d515ea9be8b58930c91062b7312619221fb6c624c324d7712)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d5d0aaa87a95d5f20adb0b6d8276c2a360b1b064d8246c3b360bbb0b63831ec184e15bb31e6aebe5f462753edd7cc57e412f2bb9104a77abe63e9217090b97ac185a6d25afed97cc57342aba1f470a638546c3e36091b0f6d9be5464821d5535f17b3e63ffeb4790a6f82b7c152e16970b87859bc2fde94792c8b87c6410da0c6d062f87ffc3f8617850b8885e94de22743d4f50910a415b616db0f6d8546c16361f1b0ecd8776c12760bbb051d8761c119aa77905429b22574f20bced3bcc20043ffe867905e7b45449f86c1790a868c74416d609b30615824ac13561e0d6ebc855543f2a66990b9485425aaf1dd79e6bc85ca415e2171d3325735e610021fc90a84a45e5aaf3c5790f689bc04d02a094ce2bcc237429ba09b10ef485d44153a1d410b269b4a42b6a1e3d063085ef4cccd91798b2a9182411a63fb0e0bcc7ffc3f86159f30d782dac2ed609b30ed98762c3f16092b0b5582fac3c560bcd0bd8bcf243f6186798fe18b27574f30bcd793c826c43c62ebc90b9485554cd31f2798ba88534411a21d410f3c85ca4142a562cc13cc7ffc2aee09775a3c771e63ffe0c6f5a3c829bb58f31fff0f1bad1e42a6df4798e98abf4368f3fb29064cb91e328f31e856218791e619268db90432825942aca0b650bf38205c15ae1ed705fb826bc3ade08ef0614858a43f2616530fdb873b4cd861d312f83831b410de17110a6eab6e42eaa08cd5d2882a14399e1f8f2b16a8ee412361d1b054d8546c1636169b0b5d821ec12f615c735e687564f5320af8d1dccc9043a8216db1ae0947337b7316bb043d8209cc79a0af8d6dcc5e95e4a26f4cc6dcc53741926ce19064282a142d0a1e850aca87454112a1695675cb2ae4137a15bd065182a8c2d461ea30bcb8215c2d6e176f0e9e822f43eee5f070fa785c4410da17a55e6873ae629ba0c930b5e87af41286154305a18765c116e153d0f9e82ddcbe0e1711043685e9489d9cab98a6e8324dea721dd505ea87f543c2e0bd70b5782cf4297a0c772c8b85b3c189e086d0bd285c45fbc273ad6794a74e5ce72161d0f0e824742dde1f530b0a826759e72d0b93d8885ca43c6215091101742e63bb60bdb0bed8546c16361f1b056d8791c942a5d230ad682364dc9dcf398ea582d2c13661db3050d85faca1dde7398fe187574133a159d2d0a85ca43bb6151b056d85aec108e0bc70464878b410860b7104d1829e410b214c50f25826cc17d698a8ce9cc7a9c174e151b0b4d82b6d3e51f539e394a64e5727285395bd882d9c18aea238c29cc2a443acea238dc9cc239c3caea238cc9cc79c412e21d710ac087e0414ae1f5705ab964ecbe0eb2e90bd282b6c2db61edb0636857342a360b1b0f8d858dc2c0e16470f538299c180e0c470fd382fec4402ca390fca8b8cc133a498558a8728e619261cd50b0a87d4c3c3a7d2904da824b3447314dd4a1c82e6439ce173d0e5e826dce55e17a50b88831b4556a4a155ad48243b287314dd7fec87644172217910bb38279c2dce17a50b88826c412b6155b0ead8546c16361f1b0f3d85b1c18f609bb2fae7ff66e55e0c6d76ec829842e222b210bdb876dc2b6e490123898246c2e360a9b0ba6857343d62151b0f8d85a6c2cee087b0ad38571c44029e090f2a9dadc1372ac31377785d0c14460b6b04d987acd7131edd9f01885edc3b6e15b72480a94642eaa08550f2a9dadcec2e08cd0b3bb94650b32dd995f6c87acc1766087304d985ecc18e616eb050d87fac2f5678ef125ab06637db396990e7a82bd4b4ba08dd0a6ebfe6413461da30bf182e8c3c7a1efd57acb8b64177a16c704e38571c2a361f1b0b4d8256c18761f470bed82a6dc931e2d98eacab3641236151b0fa387574133a48ab05618a2d359b31fc34c6c8267491560ac33808b81c42f4e1d410a8d828e42c621e7b0b139d5fb31b31d5d0fa38231c398e151b058d8326c3bb6093b063d82d6d693217290fa894f2c13623c010f02b4e635eb308010a648537419261fed0f0e8247410ba48ab04c982fac2fd60c1b04d9876cc18e60a0b05a5859ac1816468f0bfe85a0411b20b410fa085d04118240f30ad482d142a3617c904e285d6c2d76166904f885ca53e2215df05ed87c6c2c7e0b1b0b8d8271c127e097b0ea082ef42c621d590f8282f7c3f721e330b9f875f4187e14bf0bef85ffc2d7e0bff0adf877fc2f7e15ff04ff87bfc15fe14ff632cc7dfc16fe157f0f3f821fc177e09bf055f822fd48b21ddf0fd087f7c18fe167f04bf87efc3afe1dbf0bbf87afc11fe1cbf0e7f87cfc2dfe1d3f041f878fc3ed20a3f04ef691662992153f059f87cfc3c7e1cbf051f87afc13be1dbf0fb487efc107e0a7f0b7f825fc39fe1d7f047f85dfbff3308dd45cc8258c3c7a08c37bcc87fb4c50a0a22fbcce9e641536169b0ae3a4c641445a799e5cc85b1c138e151b0f8d8256c18761f470bedb92639733931979cc62e66c8b29e18f9ccc237412c64d2ce9ccc7d1c118e151b058d8776c3cf60a3b322f87c13bb331ea704d38569c174e151b058d87c6c2d36095b061d87d1c2a76171b764c616663c96094b0aa5826cc3b6617b304d582fac3dd61e1b2c3f87c6c2e3609c7694cb066611ba14dd1bd48784c2cc609630f1e8264c2f7a08d305de922ac3b86a0f0cb4ce2a643e361d5b0bed858ec3a7614c70ad3be2642b8e169b054dab2631533171b04e3be265a5331ea704d382e9c2a360b1b0b4d8256c18761f470a9dbb2661076ac99f24c8247410ba17295a4cc78c43bd2e0f104d8792663aba159d0b94a12663ea23fb2fc4cd6975713308dd6b8c8768c2fc60ba30f1e82ed521321ef517d882f2b21330801051a85a04d4b215d90535879ac12d609b30bd987ecc16d61d2b0fa592f2cc8d9d71984008237526320a230461878f412c60bb50f0985bac2bd609b30fd9829ac10566a59131a87bd3263308dd0a6e85dac3ed63fb10ed985ecc11a6161b04f5922ac3c26166304b1a83c43c7a1dc329ac79467c6d2256ad28ce6464119ae1091a5f8e7546a3e31becc8cc59542aaa) (ReplayFast.packedGroup 6 0x460f0fa687ac5bb4a72af0b369207d2f4a0a850aca822543d9e0a4f77d8854bcdddebfa505f585fac3fd60c1b04d9876cc2f660c73050582dac2dd6152b0f5582ecc18165f8337b76fe96b0fe0a1b0b0d826cc3b6617f304f9b5d14133a16157b4265e964d8233e31431971cd270a567305b585dac11d609b30ed987ecc19161d8b0fc582fac3c56161b0b65af695df62dd850a976f697f24a1eceeed2c220c463e09ab0ed582eac2f5609b30bd987ecc18e61ef30f858792c39960b6b050d8202c3fd6164b04398f345bd4a0b1f5f52b189412f20923052785d0d744a364f0f7c6fa96112a587eef52c59b4afa61548f752c7734854a2ca9230763a963feeb04524896da978d4a1ff758228303c3b9a514ee352c2005d54a0a810bfbac115bfa2080ef552c200411ba874553a2be2942daa1ed5055787fbc2c3e14ef0a5982a0d094a15a50f36a5294150a0acf0427b8a1415de1ccd320265296cf06084f0e669985c15dd84a5ea48821dbf14b14b358228227c122e17d7054f856bd084ab9250f6787a942e72e725053bb5245c6120b03118f9985d061209ab0ed58747c2e9a09b30bd982dac3fd6cb44f392fcc94463e09ab0ed5826cc2f660b6b0ff5a2c943a3ecb258fa6b2d13164b15cd26cb7cc96e55e4e1f13608cf8c7442481f0a919dc5416d6176b0475826cc3b661fb306458762c3f1609ab05f5878ac2c3616cb7c92bc1843a3df925be37985bb724b15f9232bb9d142b4a17390fa68293d544a0b03044188c7c8cce09ab0ed582eac3e3609b30bd987ecc17f615a70f858792c39960a1b040587fac2c963cd16312ee8942f2aecb16ba26e8962a2ab0611fdb8dea495b1aa258a6e9cabcb8e6567316609207c16d6176b0475826cc3b661fb3046582fac2c3616cb62128279560c275af0a9787c6c1872466736cf9d053884b607f0bca6109629ba0a850b42856543a2a08950b4a87b3c8cae0a4f3b0bb9d15318a72af240f859b5ca321f4d2d2ea5f15f1e2091b054d8546c2d3616bb0ae39b7d414f197c5d662a271417d617eb0ff58306c13661db30bd9831cc14160b6b0b7582a2c1696152b0f5582ecc181608dd05118230c3c7a1efd52e287c6c2fb61d3b05fd8531c10ceefb12fc19bdbc2a5da5c5840085c6ce82a457b061c828e42a5e1d4104b182d05ff6189c5cf6287c6c2fb61d3b05fd8531ddf62152f04c98530c3b466fef051167b162e3609bb06498264c11a614c30ed187d4c133a0a230bb587dacc50a1db30bd987fb42c3609eb0eae8784c3e8e08c70e638598c2a360b1b064da83c43bb60c7b061382d6c3b8663cd64386b31629ba1ea704d38569c2a360b1b0f8d8256c2d76097b0b8d8271d48e2204d6e38663161606231f2333826ac3b560bab0f8d826cc2f661fb30a638569c3e161e4b0b758286c3fd6164b6ba2943bc13260b1f240f8c97bae8b48ef064965d1664be31e8f3a2e651414eda745856aac11439dd87458bbabcd13f68b1d8b0bc5826cc3f660b6b040db2d16ab420922c5a2f4d1429b9f3458a6eb7f45a68b1dd505ea9fa544fa9a3458f4282b341432ded0fea2c54356291bd458aac87344a7959d458fb89013bda8b08dd4ca2820f4191e0c1f0b6f9e395608a0b03044fb1f248cce1f1b0bedbf545006199458400a451415020a990bfb87a3ce086b045040764517488aae45056a87fdcec2e70430577853bc399a5842f722ec114122dae458a6eb2914173217990e5e8aad4137615bb0f8d8326c13b608c9057889404bc2a161568226a916a79614f6e522fc915608a9784f922de394e0860b03233387c6c3ab617db0e9d85eec2af60bfb0ba38249d608a0a4f6d4285854142a754720f29bc443f39a4458a6e8324c137a15bd065182a8c2d461ea30bcb8787c3a7a08bd7e686c1162eeabc84e822c53741732179904208aad42d7615bb0a8d8326c11b61ddb0f3d8276c2a0a5d233d88878c413119785bf4a88cbbcf0b5889561887c6c18f609bb058d82ee42ab61dfb04d88241439a98b85864987874123af4310fa964e1613561dab04d985ecc16d61feb1b60971cbbb0b5c7305b585dac11d609b30ed987ecc2c16088b04a58586c2d96407f0a6485e54fd1e1de50be4bc8c413261f71040e85b142f4615a967e882d13c30b1d790fdc68616192608d30a6187d4c1446099d0eae824742e5216690f18b4f23ed0b14c94f88859a43c6217c90ef487dc42be20c48fd42c8804fc669918ed42c735439ca17290f18bf21413620b51047c91bfc546a0a78f142c5734d0664a0138cd60a162d4a724cfe42dd13467b9bc858400823743ffe1de30a5982a0dfa0a0a990b4c87a64133215990fb38539c2cae095704fb857dc2fee150f058787c3c111e168f0f4785f741932bb050f5b856943cdad705064282a143a2a08953b41873dc11ee21d325e9a6463ae0b1785047b9da0c2eaa4bd34c8c8890c39edbb058ac4b2c14119a9a290f52a2c23960b0c85054285a542e221cf7047b85e947a0699190436b5243fa0b08dd0fffb0414164617230f9185a4c172e1f970a5b82adc131e1f6f048f85d7c3dbe1cdf688285ddc1132f1052c8b821b5740a5d04f882c7a142d9aea28e882c56943cda530b064c9cabb820b1fff4d028310c2b2e1f370647855bc183e1d5f0b6f8237d2c0af4790ebb658162b1208990e989645c10da4d055d02f58a5c922e030cd02c7ffde8f2ac796e3ca09e5240a09295a3c874db240b0c930fffbb3e42bda1ded05f685d4c112e0c970e87877bc2abe0b5f0faf85e4c14a608990e989645c10da0c6d042f8233565f2099f0bc2853756bf20a850ee78253c2e2217a57e48875742caa155565fc8246c3a36151b058d82b6c2d76080704238549c3c0e1e470b9387d242e120b0975fc824f45722f01155447afe613c61d750ad672fe664820adb0b6d8276c2a360b1b064d879ec2d8e1627063d8309c2b7663cd40649dab4893e1d410b18b84036bf328630bd2920d4b8e60b6b0bb5823ac13661db30fd985c442de61d8b0fc5829ac17d6161b0b65bf2449aba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6b0bb5823ac13661db30fd98322c3b161f8b05f5878ac2c3616cb7c92900bbf86b0b0362cab9f242a5d9c35e61a829dc2f4aa7d4e61ae9f543b4a152f62ca857343a3e5c731660959cc16d6176b0475826cc3b661fb305f5b20d62c3616cb5830941fb606b08c9296887d23206bc1d570ea85ce42b4ac7d50e8f832642f0a5943700c8ac84903e6cab3957888058b2ac8150ed2854bb4fab35b56f7271f561932178561ea82c0d8b2a152f0ed2b205444021ea70ad38546c3e3616bb0b8d8271dcf91c3d5b9579207c5ad62b21270f89b0467c62cc11e68ac7544afe1ecf2e39a4e1416d6176b0475826cc3b661fb306458762c3f160beb0f158586c2d96f924d8eaf20543b4ace150a97787576caa15f96d6a70757bdaa0b55044cab95414edded5fb8a829dc2f4ac8150b8885e1554923f55283175b5629ba1fff0eea82f54135e1def0bf7aeb56193277b6ed6ae395542aae2d56a2a9f44c3b9aed950a86a9d542966a2d4f16ac55bda8a9a2d5f1aab7f44192609650ab28759416ca0c290b1487e4cfa260c990ee685e14ab061f1b062d8796c3ab617b10fd887b443e9a4fc3486a6a3562c1a901515808541be1ab0bbd063c8740c141990d58a9887a042b421da10b68bbd54124a162f0af2b5553deab177b0fbd853ec2a360b1b064daf6e43d8e6b376be869d5619261d5505aa85d543b4af7150ab7858a42ca6162f3e8987734296615e561aab8d5679a21f4d27e170d563e9a4fc372aab55543da217b104ad8756c2a361f1b0b639acdd6e29d555e70aaad94463de555848d8746c1536151b058d85a6c12b615070fa38596c168e15c70bd885d74d66e153158c08283342ab0c930af6877b419321dcd56cab09542ab9ee5585aaab9563eaa560f4a2a639563ede175f6a2a6d9570caa09af0ef7937dc11220c9945a261957c8aa0891652a6e9562fb61f1b4d2ac5c6c138e6b373d33729561926bc550af6877b490fefc5525efab65584ab1f47412adc444d66dfc558ee695c8b78abf71505aa87d54768217db0f8d87734ab05f45586098204d3c31d455864cbdc5328ab14d537d17915619260b290b148594c399e09853e89aa15330ab17af0f66bb65350ab0c990ee687e3dff2a6b370b638571c2a36169b04ad82a6c7e05ff95cbca8246c3a36fd510a8d82c6c2eaa1f4705a385d754f2a1f9ccbcacfc0c58c2b714d3cac537412360a9b0a8d85a6c2a0e15c725217ae563f861da55584830e43e361d5b0abd8249c3a0a0bc3224f934a5202a2b010b5d77656d66e4a42cecaec1852129ed95d8a485ebb5b2b08910ee685e1524921f470a638546c3e36091b5b8a716562992e2950b4188c7c2e06088306098204c135615ab0ed5826cc3b6617b30f798792c39960a8b05a58202c79a292954b4a82fc42f1217c90fb285e542d8a1f44cb4ac2005352a1515061285894188a17d90a9083123352b08010a6485e543bca17c90fb883124d65a404ec94ac57952129e295840085324463e09ab0ed585eac136617b3063987bcc141616eb040587fac10e63cd1444a87fc417e216810be4a42542a2a0bc5161d8264c39a60912c44ac53242c9290950ef2882a3212b231f04d5876ac136617b30e6587fac6e6ddf15a96c859233e2b08ed7b8a7bc562ab635c13b5673c568d1e35f51daf7dc561122516edb8ae1c5429b9d7158a6e822445d021f1b0b8da1c5613760b0704e39b2dbb62b1f830ee68224471021f1b0b8d826ec160ea880e98ac53743ffe15410ecc82e642f321f990e738555c17ee1d0f0b8782a3c2b1e1d81042085cf4397af1150581ac114181e08ed0ee6b28543aaa0b5524899724461421fb8f88afa8542966b0450607ae855f42a1dcd650a876943dee1f4d2b398b3051c2a5c72e70ad86bd1c2b0b6b0bb5823ac13661db30fd98586c2d968615b8098dec3f42b4f0f610a6e856136e17a50ee6b2853d42bb04504768303b942b9215046a82acc3966b0453ae764857042a0c9927a1b4d93842ba2490b0760856193217857b726f05629ba0c930fe18774c2efa09c2e60ac2bf417798c158400853242d0208f10624857c417e217c9061887ca43ca215a90ea687fb4153af288e40ac7f5c2f0adee4f80ac7dc42b51b0158648855dba02b0bf13fe4640563f6217b111bb9ef8c97fd80158fff85625dbca174d04e68567c50c61f110f8c971cc16d609b335bf85e1537cabbe577e8b8f94e7c9bbe58fff98ffc3e5d9be58a6487ffc3e5217c949f287cbc3bca8ee52d7f64f96a662e3e5856d8276c2a360c9b048d85b1c2b766b3721d77b79713ca17a506489d0f42f0ab5e58fd885ec50bca08c90fa4af004723985e5856d8276c2a360c9b048d85b1c2e0e6b3725ff627972aa217db0f8d85c6cd34aa0c8f0f2cf345bd49a1e58fffac1143e3d81e5b7d19ae93fdcb08e50ed18903bbdcb1de369b267b9610960b8b12e06bb96136e171176a263b961062cd50fb72d183c3e361f5b0e6d823ec140e090705238251c4d4215896db28303c1926514f3afb82c0ce55e0a6d0487b9d95c1ca8b850fa987d743f461f470463a41842a360b1b0a718776c3cf61efb0b13831ec3f4e449f547287414142a0b050b94872c55489a8e5fdb287f2429ee0ae51e88826d413e26c4cf072c324c2b26099d4db287d8c2eba1f470a8d879ec2c4e1fc30eba87eb415121ce9057499423cecb1ea77a188546c123a3e4efdb2c5ca4122a7a94edb2c7e0cebed9b658471830542a49ab65fda2856ac2cf21db3042587fe3a6cbb6a50530a3a95baca0aaf0b57ac115dd4a15aeeeb2c20042966b565054085fdd608aeea504076d59611ba8565051e8247d608aeea5054f6159611baa965041e8307d608aeea5044f6a5961122a74550b2b4595c2ca0aeee8b2ec115164a1d1ef0b2c57348065a1658a86a799382cb08010440bb913fccb08010640ac1142fad9e658b9ca5994182e14ef0b8882a0c10ee1e6d3e9965997608a09170beb85c4456420a77048d8746c2e3615a50a8d82c6c3e36087b0afd87d1c2f4e153b0bed85eec2b4e) (ReplayFast.packedGroup 6 0x1fb10bd885b44803e1530e466c7a95619a1f4d76a66c336463e09ab0ed582eac136617b30fd987c2c3c961ccb0b758286c10161feb0b25b1d342f4a1da5052b8535d4e9b3cd14eca71d361926c94d0f8d8316c3cb61d5b0a638569c43421fb10bd885d743c3a16d10a9887d4d509a099d052b8264c2c6e166d192f7b53650c6f64d052b8f345a56a15230bb5823ac3b661fb30b0d85b2d329a1da524098535b329bc94d0f8d8569d0299c94d8a6e826ec160e09c7359b828342c1a0c790f9a96cdb029b0c930a63886842eba1e1d0fa9826742c6e166d16627d93616922d55056d85b6c3db6151b058d87c6c14b6085b0ead85b442f62a84d0a9872937f89aee55355b7c9363fa609c2d926c537419261fc30e998780c1785c24d8b8db9133049b32a706497f13615ae15f70f57ab2d3389b1fff0ab385f9c152efd45772a9478d78c20b036b8a79136160e09c7465a711363ffeacb50b37b8f23709b1fff0ba6b21343b9a1d36d426c5e954969c84d8fffaeed4190a0a850f42856543b2a1d15044a85a55796afbb50ee68237c152e16970a9b82c3c2cde0bef05e78553c139a159f533a856243ffee5f505aa85d5410aa1e550ed287cbdc91a091b0e8d85c6c1536151b058d87c6c2d36095b061d85aec10f615070a6d825ec3c8e16670bed8569c2b8e6b374746826c410a21f510b94859a57bea231f7dfab6fd411ba14dd046c858e4177a17bd0f1e8258c132617eb0ed9859ac2ffa1f350ada830331d1b1ed10f18858c415621729054487ca5d01a14dd042c87564177a1efd7946a2a3463d2231ec546e6c3411b9f28d864987ffc11a614c30ed187d4d991a09b30bf993a545e820a9d0b4e9261418bdcc8d8f258286c6f6e09d305b887fb414d1e48df3068256c2ab61d5b0a8d82c6c3e361ddb049d879ec2c0e16c70f538266c18f60c470aa38309c13760b07359badc343c6216310b94875057a8a1559060287ee36e1b08dd0649ad435d61ab3f50f8287bf43b861f530469a6c3707ea2aa6f586c537419261cb90b1c828e4177a1d410a5a82d44ed5a0a210606af05415860b750fa987bc42e520c9d05ceb26243c59b50d840085374463e09ab0ad5876ac2f5609b30ed985ecc18e61ef30f2582d2c3fd608737b06872e42c720a3905de87504296a0b4105a8828842d020b710ff885925e8aa0c48fb06c324d67ea1f050ee1923bbcc1bdc0d54068776c17b617db0a8d82c6c3e3616bb043d825ec138e6b376106826c416a21d41051cbefd3841b16310558875042ab2e80cee06c7d44136216310ea085565a81a08b50f7882883a81b1e9b04cd8566c2a360b1b0f8d85b1c3d760a7b359bba03678021fb8d406c7ffc2e5216690f18826c410a20b510ea0828e5fbeabbf5119d859b418be1e750444831843b360b9b0bcd8546c16361f1b0b5d87b1c2af66b377dfaf86142a09bbf584c9b6fd629860a230a6482dacc50a09b3040e883d367eb14dd04dd8271cd66e0bbd0eac87ee307eb08c32a6b7f7d6463ebdf584d5876ac136617b305058202c3fd62f410fb8856a4103a0992f2fac7ffca2b2a0750f8d8756c2fb6163b0e9d829ec2af60bfb05138249c2b4e7067677a87cbdf1ea231f04d5876ac136617b3050d8202c3fd6f0f4e77ac324c3fca0c39517a8564d15ea1e310b94873955cea571531e6828cc2d76151b0ebd85dec7fc58af58649826c43e0a55f70b1985de58511a2f58a6e8324c3f861f53259a82b942ba6ae753b5685ca43a821e317b3a87c243e0a16bb05e18546c3c066dc8fc7ae75d5beea09ab0ed5826cc2f660a1b0405bc3d6132614c30ed18274c3fda081d17a0859a42e521ce5424c77dd611bae7750b94ab9d50aea17430bde878f412c6dfb504c979dd619260a150f18bd9d4136216bb0f5d82d442a360b1b0ea085b1c3b8e0a39359b87c142a0a17790e6a858cc3ea608d31fd894bbb3aeb1fff05f587fac467609b30bd9859b416d61dab062faa5d41445c575851c901530aeb0c930fe1873955cea57150ae98270b52eb08dd0fe185d0c11861e3d0f7eab9d42e520a150f18ad26413620b9d05a882f0dc2021d40d73ac73943ea276ad2aa67d9d6142a1e3104d882d44c45a6d46d33ac200411ba1fff0abb85e94e0c61f190f8d8756c2fb61d3b67dabbed418bea075703a87cbc2ac6807505f585fac3fd609b30ed985ecc2dd617730a95859ac17661dab0f0982e8c3c7a1fb5352c85a0416821d410b18826c43ea217290b34828546d9a0a9d29f2781d7c7cab034d03ac2a6da392fd50c03ac558c132614c36fdac768cab121e12f7dad10a4d66ef5b4e7dac2c0dfaa2ffd1046487d2415e217290b78828542dd22eccfddac7ffd3769bbb58fffbaed5376b1dcd05377aed63ffebcb50ee68237c152e16970a9b82c3c2cde0bef04e6852cc2b3ed2b50f52a96d4463e09ab04d982dad9689f5b5b831bff45faa21f1b0bed9cf2b4b6b08010a64823744d8233e31660971ccce260b6b0bb5823ac13661db30fd9829cc18961ceb04a58586c2d96f2b51e68859b5884a151558308fedd396a099331428768c103a1e130fa285f2416c6624d042487b042ed21dfd0afe85a842d01f2b58fffa00542aedd2b585f587fadc56b09b30bd982dac3b56231f2e396f2d63ffe1dcd0e6f672d6129617eb390f6b2d7f16aa1550b8f632d6d66eb7150b0687554b81e14b528b2692d611920adb412abff43f16b0c93729a8559416ca16290b29876bd216a174d0fa6a89242f5d90b58a59a4cd4399e098570ea87edd989208990bd2a6155ae6a1dcd75ca858bc154a63feeb9ac537416061dcd73a89748c119299510b06be54412360a9b0a8d85a6c2d7615c7053c934a5982993358afcb6b543f6e08990fdbb31242f4a1dcd0bc29560c3e361e5b0ead87ec42f6285e56de087d23ca6b14b3481a85d343b9a17390f5283265386a16550aaa85d5411aa0ab30e59888043d4e09a70ad38546c16361f1b0b5d821ec104e097b0b8d8271d6c6ab5e1053b6d8d7f86a15cd0e8fa4e1467c626c12e398b304ace6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b370f97831e48cce0c090ab182364c03e0bcedf4ec7ffddd3a683705e77ba763ffefbc92e398567b1d3b1d97608e7da77313a1cef064f876bc2e3e0c0f048bb9274150a16850aca876542d2a0c993957a22742e9a15cd0e8fa8a747a6ab478d14ec23742ada0b1f3e6c85bac13d609b30bd982cac2e5609ab053587dac2f9a2b5f269679277f16a889d0ba6857343a3e2cc11360b2873313b5f070f4285b3578c2fc60c44ec21b5a13ab09dd822856bba13b9d1d064282a142d0a1e850aca876543a2a16955b8ebdc74b22e1daf044fb5c73ee3b59170e776dc76b22e17d6eb8ec53b410020c992c8b8303c122e1ecf0527ad1e57a3a156d168fa0c74bfae1da55144854bcbe6e7cd9060485484aeed831dbbc982984477dbd1d8baa916ed32319d1dd08e85f5c39de1daf06078227c122e911d0ac483264296615a50bc29242c531222010ad387c6c2e362b213e979b2ac7442ca1d0e8f644767a6a14b35a3c684763a625916e08ec7ffc148216410b4ba58753c3bb04504768545b5c3bf61d0ee6ac1142a2df61dd8228545c1122c26ccb0eec115ebda1516d30ec73bd8c3b08ed6b6a61877c6daac490ee683265406272af0b36828db943b14b319f1af074125208b70febbf07414aec21d8f7687c45c6d9fc1df6f6bd7b3783b0c93780eb90743aa60b530ecb8327c2dda0c9973b685e1545d9e41dc20e874a55bda1516c20ee60743ebe171f0b76ab2d3303b14ed7876b94d519da08910b4f7c077003a1517064f85a7c2e3eacb576f6ad1e3003b8bed5df6b3fb416be1f5f77f6c25dc3ddaacb4e7f6df4fd1fdbf0ed63f682ddc11321f110ee6b9db5c1d9c7edf29ab8db43e221f76ddf6c74a43b2e08570bb387bb43e22ba6cc5f6f0f25dbdacded7876af7b5596a0c990448b9db42f0aa5ecdef6c324c12a6089143367b7b610dab5ecd6f6c5bb5ebd9cded8e948765debdb089171b66d7b62b4a1d130ab69cc445a3da5ed8a6e8324db9dac2ed0aa182d0c3aa60b5358228327c3b9ae0ed1e68a9bb4b8e60b6b0bb5823ac13661db30fd98586c2d9686150a579fa8c3cf6097b0a8d82c6c12b61d1b2a0069bb63f9e61af05b585dac11d609b30ed987ecc19161d8b0fc5826ac17d61e2b0b0d85b2dd9d9a2ed8b59b6c5385dbbced0fafac1155969bcedd822a33b3b9dba1e50bbab53b3d9dbb0457876ad3b5a9d98cedd65ab8db42d3db4ed8e98a13b3a9db1fff0a6f82b7c2abeba6d0f8f613b7b1da0b5f0fafab2d3b1dbf7a1481ab83b479a215a5294bbe493e1db1fff0b37875bc11defc4cf076c2ddd5492178505a7b5db415b61edb0a8d87c6c3ab61fb10bd8886343ea26f00ebb6c23249d461f48f3b6c7c950eda17a505bb61db63b4a14af62ca8a18c79a25c73695a82dac2ed608eb04d9876cc3f66c834f1b6c537419261fff5d3682c8c19460aa30b5187a8c2aa61797042b872dc2d6e1e8f0bb78787c2dbe1d3d045e82b7d0cda1e850a59a85b42e9a1ecd0fcfa99b417d20b55044ca5f443eeda16def3682fa416aa0899733687ddbbcdba66d0fcfa59b42eaa08d5543487ddc143214cd7ce8659b62c3aa360f336c53352fa1a66dd1a2a61a43eed866d8ee683265ef41ba6d8fffae13564da08650ff385b5c14deee557b8a6c9b63ffec26d0fcb82add1caa1cdee136c7ffd38da15970f9bb8b5411bd9c6d8a5987ffc2f0abe2d054285a142b2a1d15044a85a5560da16970e9b859bc2a9e0bcf612687c6c3ab617db383391a1cd911b06dea96b4eb43b220b910bc8854a413ce16e70ed89007c1932095b0aad8756c16b6151b058d87c6c19361e7b0b638589c18f60b0728ac8731cd66e0a0d0b06821543caa8b2d592685d73a75ba32d064c9aadc10e21e710ab38255c3bae0a290fab82d5c186ea84d200f8295d7d5a51590f8d8756c2af60bfb0ba38531c3f6217b10bae821443da21f4d0649beab4ab321f9d0e6a874cc2ef21d055b56830e429adbead8ed28535d415a1fb10bd8821443da21f4d5b56c5375d55a16377d5687c6c160e09c76eca7eab6192614c70ad39ccdc4341eaad8a64830242cda15635a5687c6c298e21a10bae87fb4153afb2d0fda821d49b9217b304058782c3a1614e9780a85f23695b0b0704e39acdc2c1a0a0d041a856d4830209b30f79858ac195616eb0b249f36412261f7104118768cf2fa1e8cd056c256c3ab60b5b0a8d87c6c193616c705838731cd66e0a0d0bae856d4153ae3690b1b830242cda15637d96d0604155a09b30f9585bac3b6615ab1b8f62cb629ba1d050e5c858e415f21f7d05de68cb619261ed70b148594c399e1f8f6126832643e36ff950ead9acdc84463f02ea96c54358a5a08170f6bac5238a5b0c995c969cacdfa89b92d8ec882e442f2209e70b739b24412b6155b0ead8546c16361f1b0f3d85b1c18f609bb2bed6f8b63ffe882d0ec882e442f2215290b4b826042f02e82d05aa85d543caad42d0ed88537412b6155b0ead82d6c2a360b1b0f8d8326c2c0e16c70f9d831ec13760b070e639acdc3eba160d0506b7334166a1d8d05ba87be43a069a48ea16c76c42ab60b5b058d8326c18f60c270e6387d74b69216e6f416c76c43ab61f1b64a6620b63ffe9c4d5566854dc3a6e0b0f0b3782fbd849a1f1b0ead85f6dfd9ac0c90fff8567daf9a15774aa8ad793af9b15a5383385ec43da28bcd75e682c0c3ffed3cd7ae687cbbd79b1fff66e4ac40418bd8bcd9e6885fcdc56a080ae9e6c7ffd339a0c5f0b369b1cc463e09ab0ed5826cc2f661ccb050d8202c3fd69d94fae6c5375202aa8d5048d82a6c3e6a151b0b4d85aec2a0e15c7786a667363ffecdc953ca88c7c593a90150ad5876ac179e1f2f0ed985ecc2bca9ee4ff66c7ffc3e4a0b550ed285e95889a1f2f0abbb6b34463e09ab0ed5826cc2f661ccb050d8202c3fd6a74ced66c7ffdfb92cdc9062f6ab37949a08710f38825c43c5209570eeb856043f0208290514a333544920c36ee66c5375bd121f1b05838271d22918ccd8a8683265919a22010f538269c2a360b1b0fcd8256c2cb6) (ReplayFast.packedGroup 6 0x7ea30f6887f3c2cf217f8c37ec7ffd55fa16970a59ac1142b4a9d3cd57ec52cd608a15a50b41b68f42a2e16417af678bf6191ed314d17ec2504125282fd845bbd3f3f9fb1f554a2a87c6c2e3609bb05839a60d51018cfd84a0bd3f7608af5ed0feb753f63ffe0c97049b8557c3ebe84fdf87e8225c3c6e150f0af7877bc3abe175f5822bccf3e1fb08016fbe82a042cae17f70b47ac114101ec21d6b3e87adbbefb08dd6bbe828f4123ef77d47beec114153df77d8bba8e4fd1ca9d77d8400a6df42e020881050bac114122e14b3639ea0ef336fb08dd51be820f4166e0c1f71be875dd608ac21d044f78df7608ad67cd1beef5f42eeafe650541a39f37afb08010a64a45f419020c7105388575c140215010bebbd9f5f2fa0c570f76ab125c6d9f97d8ad285ce552fa09b304d588c7b52fb16730f79a717494ca1649050c8578322fbc17d056a852cd0179c17dd73e853bdf16a7d3f0b9c852cc2b4af23cd73ee4175f9baf5ecc73ec7a952cf9f67df33ea99f36cfb17757af6759f62966c73ccb3ec52cdf379e67d8e94a3a734cfb14b30fffac9f410e215d70f1b854dc2e6eb0450bebb0874e2ca97bcd93ec7ffd98fa094104948559c12ae1d37045bac1143faec21d052b85695f379cc7d8649b51f43aa61ea54bde751f708fa150f0ef7ac1158e7ae73cc23ec7ffd2f7af07d0bfb82c3d608a080f610e856943d6df07dcfdea01f4142e5e53048bb08742b4a0b66c03eefef5608a8c5cdfdec5dd58e7a8f3ccfdec7ffc15be17ef50f285dd5ef7bc73d0abb82245a2b997bd8fffb2ef5fb7a16570bfb82c3c111eb0450407b08758e7a1eb6e5dec20043ffe1701050b82a5c132eb045639eb0595077bc21d05b37f6f7bb7a15d77cde776f63ffe8dbd42debe6f411da1536c6dec7ffdf37a0ad70a9b85cdc396eb045430ea16f7fccaf9bd8400823743ffee2bd056a87b5413aa1dd70f57857bc17de081f0f0f83265157a1775675e85d34cf0608776b1485e949885cebde55e821b43cda4cc5043baeba45ad6d62937ca8c905c6d21d55046685ec43da2499904a672af6119a6604c55ec53bc3b9a178504489660cd56de2bd8fffac115017ab8bd045b8537c193eccbd5b2eaad7416edccbd8ee6b12f42cbe176d43e487d344d8233e3679e712f62cda08ed3639a1f23717b1fff645e87f5c3e3e171f579e722f63ffe90bd0e9b8557d8e7af73cc85ee82f41252f05cd05ef1cf5ce7af73cc05ec7ffc17ae17ef050f873bd8e7a8a5cd79ef1cf5f651cf3d9660a2fb31e7bb65d5f2e7dcf63ffeb65d71b6af97584b9e73d8fafa45742e3dc73d8fff856242b4ab33d044b8543c3bde155f0eaf87d7de67bf0dd0b8f6ccf611ba1fff4e9e830f43d2e0c1f0b6f8237c113e08ed70ea674f63ffef53d0bfb82c3d1a7bf05d04077d4f63ffeba3d056f82a5c2cde17ef0f8f85ce58c7a0883118f826ac3b560bab0bd5826cc2f661fb3063987bcc3c961ccb0b758202c3fd6164b04398f3454c7a0a6171b6821b42f0ae63d0ed2b2b743e5de63dca6ea67734c7b863d4142718f7d8ba863d843682245a9d9ba3d8b9cb68f7e47a17e7050b85e5c122e0c994f8a7c8f629ba0c934a1e826f4194616a30aa985a7d187a0a1951a2b90f43f3e8ced32919a60b187b0c990ee68224569baf7a0ca1ec3265d079e43d8436b7374135617ab0ab6826cc18e6db5d168f7a0f7f3baa61d7c5a821b5d8badcdd0581b165413561dab05d585eac136617b30fd9831cc3de61e4b0e6585bac10161feb0b25821cc79a287dd0bc2aef730fbb1da50476854bb77bb85dd0a97a97755f920a616d6e87b3c8cce0c390ff287c6c18f215a70b5d888042a361cd50ebd85dec2eca084525398bfbcd49a16630af88244c3a8a1648d2eef7a958bbb156d058f61776112299dcfceec26bc3b5e08ed7876667763ffefcdd762eb7374110609ab0ed582eac2f5609b30bd987ecc18e61ef30f258732c16d616eb040587fac2c9608731e68a9f25050acadd0f97aac243e369add05e7b6b77fdca0992cd6ec7ffdf792cb250acf72b76100214c9484a854543bca2fef04c985f2411821da34ea27f3763ffe2f1f05f777376463eec5cce6ec200411ba1ed50aea87bbd3fa21e2eda6ec7ffc11da0adeca6ec324c3ffe0be95c6e8254d60ba0adedc6ec7ffd61ba08970f1b831bc2bde155f786ec23b55969b0dd8fffb8db410dac0dd0476859bb81bb1fff5fae832642a6dbf5d8fffbbd7411da0a6ef7aec7ffc19320a9705f7855dc2966bb5d0f97bb175212a15e53833ae954179dbb5de7a4aac23b6bb1f730f79821cd7a91ab5d8fff856253abae35d06218757d54ba08def1aec7ffd1aba0c1704eb82abc17de081f5f2e675763ffe175f0f6faa97439bd8d5d864987ffd32bad15d0ea98265c2e6e096f0a6f87bb524ba14b3662e6657619261fff0f2985e5c396e176f5f2e82b7ba2bbc15d48aec225c3c6e0c6f412e7057615dae36cc0aec256d04aa7700df2ee39743dda8a5d4d2eb8db42bded25cc72ec25dc18eeb05cdb2ed218d58baca5d6d2ea1975f4badc5cc32ec324410edfa5dc52e9f4fd5969da5d864882ddb34bb1d290bb3aa9763ddae36ce52ec32443eed8a5d8f0b82f5c2a3ee25ce92ec7d7d04b9925dfbe8a1f23c4bbd6d50f76831db84bb0aed0abb609763ffe093777f68557bb8bb1fff580a6717610daf5ecf62ec569588b9ac5d86488295b98bb1f4d47f6631763ffe1f1f0e778327c2e3e1fd70b4fb927388bb14b35822887445312e05d542e85a7ded39a85d8a6eb4174137af05d8448ac17611dae36ce82ef187520bb08ed7c5a781763ffe0adf0b3785fbd43ca08917bceb53b4135609b30b759f364ba7df79d8bc282245a9da8b9d55ce82dac3ed609b30bd9827ac16261d132080974fb573b5d3f59a4bf673173b1fff05aa9c19c2fb61f1b04e39298cd66e466705e77f677db3a0beb04d985bac6e3ded9d840087ffc6ea216eb04d985fcc3a96e1e54cce876943e5e0c090ab19383ce5b24180cccec7ffd7d3a1f1b04dd8271ddfa2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14b358228327c11221dcd1c40a99243e36171b573187f3c150ac5954bde6b98e2e0a163115a687503ecc7177550f26d98f608af5ed044f85a7c2a5ea37d0a5982a142b2a1d15044a87b3c149ef86305308ac841372091b0e8d85c6c2a360b1b0f8d821ec3e8e153b0bed8569c822e81e562d18747c2e9a1eb13777ab0c4463e174350c29535bf0c708dd0a6e9d85c8caedbc30fa6b168dca32dd9952d18246c3a36171b054d8546c16361f1b0b4d8256c2d761f470bd3854ec12f617db37778571c463ee3a304d887d45f7ea1729046c858e42b3a1de905de9ee0c2be217bd679c878f412c61624f1d1c324c3da21e314f8885ca4153a099d0f9487d4c9d2a08d304d982dac2dd67aef04d199c54e021a5a3d311b468b8b47481f058f939dc463e09ab05d5826cc3f661f0b0f2585bac2c969744e8d1c53741926172d6eccb6c8d6946bca30fdc858e414721d4105a8826c412b6155b05ad8546c16360c9b0eed824ec3cf616c704cd831ec398e0bbd0e7cab0c43d6a0a050561828843ea61ef104ceb3ce42e52bbc91ecd6f28e2d7609bb67e18546c3e36159d049d8756d6931b4a38e5c875642ab21d410b10b428c3af21f510a82879ec12f6151b058d8256c18761f4705edb650ba14708dd0a6e8324d138609b104ad8556c2a360b1b0f3d85b1c3f4e150505de82de43dfa1dc30fa98234cb26a83f504d1878f458ee7aeeed91c200429ba1703044188c7c135615ab0ed585eacddde09b30ed985ecc18e61f1b0f798282c3c96177305a58772c2a56080b04398566c2f3609bb04e3a848c39721d590aac82ef43a8215750b10831842d020a750af8823c5182af4550b246848e100214dd0fdc858e414720bbd0ea087ad416820b51051085a0416e21ff120278304c2c91a623840087b442c621e31055887504168215595411939dc1046231f04d5856ac3b560bab3c61826cc3b6617b30fd98d3d43a421f0b0f2585bac14360b4b0a9587fac2c96468f4ba28753417c60b1f054e8264c13a61fed4c6c6a08e903ecfc30fdc8301439f2087b063d859ec2a360b1b064d8776c2ab608c70f1d85ca4123ae498e7e1c5aec3d7609bb0a8d82c6c3e361ddb051d8756c298e9f11042eb9263b78708dd0a6e87f0c160616b90adc9cabc2cda481f728c87d35bb32d7835f21bfb0c2e86097d0fbc899dc3dfa1ffd44e1878c5338617290eed8546c104e09c30469a0fd43c7a611b04d56670e3e52091d4c6c82a75638589c38f828cd341361b1c38f68858c4cf5a1d410ff882fc416823bc0ff61c324dc586151b0eed824ec3cf61627756187d4c893e1e1d0f82858c43c620ab10ea085ca413f21ef131b9859ebd5870c930ac98267531b2091d0b94903cdde2ab498f161c2004299208dd0a6e8324c12b6175b061d821ec3e8eae7556189dab413e208510558875042c42d94305ed85f6c16361f1b04bd8789c138e1f050ffe9127c3c660bbd679c826742f7a1d7d0eae87fb4c50a0a230a618264c17d61feb060d826cc2f660c730f798282c2dd60bb30ed58302c2d021e3d04788258c2bbe15a9061f8784c2c7e17c90bff824fc17e2d01505ff831242c4a1e450eff8530417fa0bdf0aff85f7c2e7e09ff0a5f87bfc2d7e0aff0adf853fd8cb217beeca1f92642e521fed4126859a41112b4990e9d87c6cc50a179b0630856d4144614c362216f90e11ba14dd048d8746c2e360a9b0a8d82c6c3e36169b04ad821ec3e8e08270a9d825ec3c4e17db37778571dd086ac31055887d443e0a17290ffe9127c2cd2159d05deb3ce43bd21d5d0bde857c43fda1e3d31428258c144616250a618576417fac44384c9987bc2fd61db30bb9854ac776de843846e8537419261fc304be8270c3ef226770ac98234c13621efd3dc187b443c621e3d054e85ca417461f29274a89c44f5ddd783cdc18246c3a36151b058d821ec12f61cf905588541337079d83057c821ec18f6167b0a8d82c6c19361ddb0f3d8556c118e1e3b724c85414123a3a5ccec1c53743f86097d133b87ff43a0a1e7b04bd8546c1636095b061d87d1c104e0bdb04e187875c931e9838a6e8324c3ffe1fc30ecc82e642f321ce70aab82fdc3a1e170f064782a3c2b1e173d717e82a142d0a1e85057b853dd608a0c0f2489877345d027377532487c6c2a0a09bb0f1887ee416067af70b368243dc6d21fb10fa885ca43bb6151b043d87d1c104e0af9792687d73590714dd0fffb5ff4190a0a850f42a020c2a821d9905cc85e643f321ce70aab82fdc3a1e170f05478563c3b0208410b9e872f5942a1dcd58228303b010714dd064987ffd180616bd06218250c2a860b430ea982d4c3b2e08b70a9e87cf429be1fcf05a79953419321f1b0b8d826ec2f8edfb1159082c0df2060c9f0ee6928047e06095b0aad8546c16361ddb0f3d831ed2a0616550aaa8741415720af8ca81ff80cac0217050e728bc046ec1f9038fe185dd4cace0843053685acc2cbefe037901b180c2a364a010bae958043bb6159d38c17f80e3f2a0a153663af00c2a36095b043dab9d415f21729055c82f6c80820b1b04bd7180fe406151b0eed879ec2e0a1d050558878c41572718373c27c80e12b6087b0afd87355040616f962ba82ee304071559047c9553378071ddb0f3d85ca480821f51055cb9e1318071fff7c018325c126e94038ef78557d48071f5f50aaac1142e3df8038fffa200c2fde9803d82287ffda9da08910f8f6200f19fac11d0a6eafff520071dd505ea826bd8007151f5d6a85dd54e89bffdd822bd7b43b5eeffd8ef185a7c3d9e0a4f064cbea15a6c9d7fdf17eb6ff5f7fa0c430acb87cddc6f9fbfdfb3e82c0d37f9dbfd85afb53f337fbabfd04a0a0bf357fb14dd064987ffd0dfa16bd0aa182d0c16a61d970a6f852cd608a15a5118f8327d8b2a15ab0ed5852bc3b6617b3042582e2d33fa1dcd7e7e822442f0aa1fd16548e20333fb08d50a6a877341122a1fd048d8546c2d760c79046cbbbf343fb90150ead87c6c13760b07063cbf6047401eefd848d8746c2a360b1b04ad825ec2f62) (ReplayFast.packedGroup 5 0x1cdf427e85a143b2a08950b4a9c85c1225b7938fffa424c11be0adf054b859bc17de1fff0b9cbd98c3e3ecb9337a1b264b97271fff0f9285e943b4a15770f97852cd667a0a850aca87454ba7e15630604a564c463e15ab3c61876cc15160b4b678a6564e10025b573c479ea3cf9b216490b75823c4136616810ea591a3b93271fff0a59aa24c150a1595044a85a5591260bcf0aa78224540ea9a5540aeb644c3e366c910bfa85f6c14f6157b05fd8289c124e15a70acf82bb42aeee2933aa38585439aa1ce50b94878c413620b510bbca6f23c52708010fff855559dea1f2f6e0685ca42cd21e317b3a826c42d76085105a88546c3a821d9b0b10828e5fbea0c612dab9e23cf51e15f16f8a6a24e3ffef7bce449c7ffc150a0bcf0448ae954e0cd9093840082375d2260c170f5787fbc3c3e1e010f6ea13f4190a0a850b42876542d2a0acf042783265f9ba17753cc1856241506d5137d42b344dc50a0aef0e66855b5e6121eef05e585f2c105609b30ed987ecc18960beb04458252c2bd62a5ee689c29849fa66e730ae682bbbaa2717550ed28aedc12b21f0b04d985cac2ada9cdcec89e057540ea3f02f489c73b5608ab113427eb59f43eedb1138eca85a5411da089f0b4fbda74463e09ab05d5826cc3f661f0b0f2585bac2c96974562ee6d84e3ffe081f0a6fac11411da0c9ee309c537419261fff6571b904c2d7a1ebd06218754c16a61d97045b8207c3dbe14df45f182ddc1132b045064f877343e2217a50bc2aa9251aba0a850fe782d3ce87a3f02f209c7ffdb0260c97049b8743c2bde9402ec09c7ffddfc61ce70aab82fdc3fee170f04c7b8bf517c60c850542826dc15ee0c990bd285c459512aee4f7f1f9f8c12821dd7055ba2f8d608a1fd7562eb8db3cfc71fff79f18737c17de17ef45f1855ddecc61fff6a7687c443e3d8be38ac4b3d8be7c70c995ef1859042c2e1f977ef1ac115843a1516fef1e4b8c2ecdbde38a6e85ce42f0a90030400823756cfad1e30b6a87b543d5e161f0f0f878043dba14ef427e82a143b2a169505678213de1c617a55871821dba3c7e1e35822876bbc3c7bae30f9285d5410aa1e550bd287e950dc684fd0542856543b2a1d15044aa3df50ec61d77053b82a0d287186e38591a1d8c3eedbae3cd71ac1142d3d9ae3c27e82a15608aeffce571c239c142e089704cbad9f582c992e38400823743ffecf63056a85b543daa16170eeb87fdc3d5e15ef05f78207c3c3e1e010f6ea6df4190a0a850b42876542d2a0acf0427832656cfa14ef5871bc38ff50adee4d871c5d5415061e6d51448256411161db30be5bcc2413ea1ccd05309d85c15ddcf63d64187c943aaa0b550baa821543caae983517ea1d8e3ffecb630b20874a42d2e1d97042bab87396c71d310fff85ce43f4a1da541b1877bc2abe0b5f520160d8e29ba1fff46b18775417aa09af0bf78287d80058d63cc01be58c2ade1d6f0477a8df5608a0a85722a876bbf2c714dd0649ad98c188609430aa182d0c295e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8a530efb82abc2d5e0c6f0537825bd613a1775782e6294e3ffec6130436a894c3feeea150b876894e3ffebc530b0ba78742d2dbc538fffa314c3bae1d370476ac1143fad8c538fffa914c2bde155f5822823b42e3da4538fffac14c135e17ef050f8547d09fa0c85064ca9d142eea08914bc26c14e11ba1fff5b09ade4c164617230f918228c2dba) (ReplayFast.packedGroup 1 0x20043ffede53054082a642fee150f05878223d608a8d3cef29c20043ffea65306408795c2bae1e370a9b85cdd608af05d0beb6994e3ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 4 (by decide))⟩⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 16 (by decide)), (sz.holeEC 21 (by decide))⟩, ⟨(sz.scStep1C 2 (by decide)), ⟨(sz.scStep1C 3 (by decide)), (sz.scIncC 3 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scIncC 4 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩, ⟨(sz.scIncC 4 2 (by decide)), ⟨(sz.scIncC 5 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 5 3 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 6 2 (by decide))⟩⟩, ⟨(sz.scPropC 6 3 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 3 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩, ⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 9 4 (by decide)), (sz.scIncC 10 3 (by decide))⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scPropC 10 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106)) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b63 : f 63 = false) (b65 : f 65 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 53, 65, 79, 84, 90, 110, 113, 121, 123, 126, 131, 145, 155, 169, 180, 193, 206, 213] := by
    by_contra hno
    have : (pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 126 ||| 2 ^ 131 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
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
      have h126 : (2 ^ 126 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h53, h65, h79, h84, h90, h110, h113, h121, h123, h126, h131, h145, h155, h169, h180, h193, h206, h213]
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
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
