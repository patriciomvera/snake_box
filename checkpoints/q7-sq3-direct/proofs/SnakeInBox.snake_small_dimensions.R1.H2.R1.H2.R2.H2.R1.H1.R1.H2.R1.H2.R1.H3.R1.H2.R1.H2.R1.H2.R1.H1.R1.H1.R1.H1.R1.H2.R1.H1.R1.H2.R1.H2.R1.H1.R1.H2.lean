import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541666164743) (leaf 22541666164741))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209030)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869320014209028) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43432789794823))) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 47830836371463)) (.fork (leaf 47832446984199) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069)))) (.fork (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378251) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550660251))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 33537051025421) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397525) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414894044227608610))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 57727649128457) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105872015) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834789) (.fork (leaf 29140480991253) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 65424633258007))))) (.fork (.fork (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239))) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 137221566992417901034094726) (leaf 128107668971721))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (leaf 59928551710733) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 61028331806735) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 61028197556239) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 53331750412365)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158341)))))) (.fork (.fork (.fork (.fork (leaf 46734814781461) (leaf 64327135158293)) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 141453323896930263275028628) (leaf 1761367))) (.fork (leaf 65427317907539) (.fork (leaf 52232641470487) (leaf 47834326425623)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568856) (leaf 1794139))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 143871470702081848601379020) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 144474900589715786290544798))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332690018337) (.fork (leaf 70925010329681) (leaf 70925010280529)))) (.fork (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66527500754985))) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))) (.fork (leaf 141303419363565) (.fork (leaf 132507192107185) (leaf 149916247450678124873580752)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 151125025727869210456785108))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310192311))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4276501)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4325663) (leaf 4227365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4276531)))))) (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4358451)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4243773) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4211019))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4342099) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 4211031) (.fork (leaf 4276567) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4473223) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4522389) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4407711) (.fork (leaf 4424101) (leaf 4440485)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473253) (leaf 4555173)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4538821))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4407763) (leaf 4473299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4473305)))) (.fork (.fork (leaf 4522457) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4407807))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))))) (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 13087637548)) (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 14698250284)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 12214558774)))))) (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))))) (.fork (.fork (.fork (.fork (leaf 37716295688) (leaf 37984780302)) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38656098346)))) (.fork (.fork (leaf 38790381618) (.fork (leaf 39058980934) (leaf 39193231434))) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39595999320))))) (.fork (.fork (.fork (leaf 39730249820) (.fork (leaf 39864483934) (leaf 39998783592))) (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 4964915)))) (.fork (.fork (leaf 5046879) (.fork (leaf 5128759) (leaf 5128809))) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44162933309) (leaf 5456529)) (.fork (leaf 44834103871) (.fork (leaf 5472915) (leaf 5538459)))) (.fork (.fork (leaf 45505274433) (.fork (leaf 5554845) (leaf 5620389))) (.fork (leaf 46176444995) (.fork (leaf 5636775) (leaf 5702319))))) (.fork (.fork (.fork (leaf 5718705) (leaf 5784249)) (.fork (leaf 5800635) (.fork (leaf 47653020231) (leaf 5866179)))) (.fork (.fork (leaf 5882565) (.fork (leaf 48324190793) (leaf 48458424905))) (.fork (leaf 48861127243) (.fork (leaf 48995361355) (leaf 49129595467)))))) (.fork (.fork (.fork (.fork (leaf 5997267) (leaf 6046425)) (.fork (leaf 6062811) (.fork (leaf 49935000141) (leaf 6128355)))) (.fork (.fork (leaf 6144741) (.fork (leaf 6177513) (leaf 6103631))) (.fork (leaf 51008873041) (.fork (leaf 51143107153) (leaf 6259443))))) (.fork (.fork (.fork (leaf 51814277715) (.fork (leaf 51948511827) (leaf 6267475))) (.fork (leaf 52619682389) (.fork (leaf 6423303) (leaf 6349397)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6669093))) (.fork (leaf 6595163) (.fork (leaf 6677085) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x56f180010b040b0a058302c2cc21c6119308f38484c24ee00bc2470fff075b83cfc0f91840e855a60afc2370756079b81f07081c1e901f2e0ebfc2070a5a46436116875d81e880f95840ec22061123081a1e5af34c1d444ffc1ce21eb427fe1d0d0a5a47ff837ec1c1c070a070f838981c548e2e06fbb734038cc10010b428fff30772151015140a8b02a302a381c2c0e4f039481d481e5c07a803d481eb00f5c87b007b3293f039f429691ffe60df07cd838ac0e68075c03d003d781f0e07c903e721d111ef48a2685a30a5a7005983611c960728039701cc6e69c14b114b4e04a42490249814de0a5f0533029a80a6c059c02cd10ab4c15e60b1458d81c441cbe0f5603e301d091f1e92604271015b0190c0a2605d9032b944361bea0322015691ed69c88467f015281b9e86a962bb0a5a705660ad879783d1ee554138b055d2d04737c29690b448c467050a16d017de071807cfa3a2d0ad970e6c1000f8e07b381c6824c08cae4657a19610cb2865a43220322c191c0648032503258198c06680339033f81a1c069203500336819d60d0706a5019181a140d1f0667834fc2fbd81da14b48c8605d90f801144c2d0c4287054701d144b951cff0400452d2188926fc8f9e07bf215b0983442d1514303b6d1436296247b9a3ca9c0b0e062449f8c65896c8312e08008eee44c5130041dfe895e04d32798d087c0aca8561040042d0a3ffc40f2cb514ec0812f0173c8b8602e102e1c13f4bac142120569829633608ae784cb9255515cf4983640e929a78eb7826fc8f6707bf24914c034e01942980299c14d60a6e0997253b81a748d3b434f234f91a7e86440645832380c90064a065b019a00cbc0cda068f8333c0cb442d1452d229fc14362962479523dcdc01cb23379b72273b31b0a5a700612fc114fe0540050d8a5891e54e00d07b9ac7c899583bbab34014b215ad72ce14b48750075783ad81d7c076054b0839c917640a260922be008296229691ffe5f44463d018f818fc05300533829ac14dc0a6f26c1148e0b30c527c2fe0238e80e3c075003a903ab81d5e075a075b01d710ebc0ebe03b0253b8265c8d3a43220329c1a1c0d17092295ce181285fc9428902ecc166c3e0042c4816301d548e725b6cae5f9117608d6045f022fc6d1d4df614b4d738604a0144817663e0042c6039c9bee3287a1ffe5f622fde330403e457db4bf12d73c29920eb7899724aaa2b9e9306ca472534f108283d9c265cd98d469d234ed0d3c8d3e469fa191019160c8e032401928196c0668068b8197819b40d1f066781968248a5f985039a13883a3229691ee6d2b64497815b041be0f7e42c5103251436296247952c8cc9af43bba1ffe0f9a07cd8399c0e6807a003d703d781f0c0f8703e728414265ca11d205e234e90c880d0e068b83ffc0b12058c07bd21d1142328b3b5b338d9a0f6d43ffc166c5f4507cd03e6c1cce073403d001eb81ebc0f87bec10fff207487c987ff97d141f0c07ce4997302f11a748d3f432201928192c0cb6032d011d11ffe058902c603de90e88b6d95b3b8e5f9117608be047ba217941c43dbe75bc89ce08e8862247ff979a111ec0a27028a028a81456051603830383c1c94072603a703a7c1e560796079b83ce81e760f3f43d081e88bcde8c2f02962296909c440ed2f66225d80f30df214535555f8296229690ad805da2f82039e9bdc8092f028888a184aec163c08da179e936c80edf45f3a2f99214e064405e795cb11dde866c06c5226d8135486a9043d572b82962296908d404940ef8a16811a2e868c468d2191019160c8e064381a100d1c0d0f0693034d8bdd2134b2b2881e05143c54e9251383bbd136c3b7e15e6595903c0a2fec08a5658a14b48fff073d224bc0a2222862f43a58f036c80b2705f3a2f991674d72c468ba346989560644064703c5d19d40d26069b0786ea68414b10ec88a1602b6014b10b42de8b03cd37ab5092805a0468ba1a311a34beae43220322c191c0c87034701980195406640fe7afa39280a1e2805fd817f0171c179311bd0400452d239e9bd0e858a050d8287c1e2e878145fd97a3d3c50868e468f21a458b328644064581928113604540339033ac0c92081758b4812c41dbe84fa606c40f1af3d2191019d4068ebd0d0b27059d23469ad4afaba85a81e6a14b485a1450d8287c1e2e878145fd90279128c05ac460b012c84fb429691a2e0699059d230e9164e0bfb03cd21e050b140a1f8193052c452d349f10f488494064309ff873d411d10a588a5a431123ffcbb7c8b1b02c702c78163e0e1e03880396c1cbc0eab075701e700f5007aa07bf81f001f0c87c407c5178c50a0838ac059d2345d0d188d1a43220322c191c0c870347019801a1e0caa0332034d8bc740f8e665ca289809281d060a588a5a6f1003c2d143e0a1e03a0a1da10929774ebc30b8ac0296229691674868c468d2322c191c0d0f069b178801f1cccb94643012504ffc1d060a5885a1428482fec186e8aea461d216e2c1cc3c2d0a588a5a6ef3a124809280a5f053501d0509c45e0c2e680f8e82d0b77cd1ed48ad7059d2345d0d188d1a43220322c191c0cde067501a280d1c0d0f069b02718878a05ac51eb8591c1e3e87ba6b8dd71c83b423da915ae05a1459d2345d1a34beae4322032381a0c56627d1d4cb942cf230bc1a2e868c468d2191019160c8e064381a380cc00caa0332014b1bb960741450b9774cbb841da20b4294051f86278a07d1c88de45c706150bc9c14b108d45dc203b4228587e18be8e430510b503dd43da915ae0f6a6aafd717829623ffcbaba8504029a029a80a5c05312ed981f20aabe3dbe0a588a5a42d123119bb4285b405b502fbc0bf00bf20316031680e3007362056228581db484e1af395d9e43e09557c7b5c16850c44dd632eb2176250b5205aa05db8177017740bbb02ef01c481c4e0730039901e781eb40b4702d31552c7cbd557c1ee6852c450b828581cac30182eb901c301c340f6e072b81ee00f4c5d7969f50f4baebaa2b58ac0256b91d9d53ea07672176aa7e423a9188c8a2e0517814600e100e4e079783cf81cf68eca42ed158492c4b586a0eb5757a0a588c2f1d6f34bb90a155ceaa7d43a9e08e8852c452d23ffcb49c849204930249c09280a5f0533014d8ba8085f4038b039a80ebc0f4603d883e2c1f2c0f9a4745223dd195c8644034c85f68b9a03e7a14b48fff2df217028ba6e875c43b0239c9144d4bba08e88a5a47ff973e81f360e2a07158399c0e6807a007af03e1c0f9207ce43a2223dd144c0cae4657a191019160cc6068b833acba328ad602c602ce9164e42d11ef55d171e425d00852d23ffc0a8409ba180c226f81df68eeb42c60ec7811cc88b71da3a2e684eee8dcf437429dd00d520d5703c4235e81aaced2e1ffe11b40f848163075c412a81ef50474452d37388b9b48dfa038e038ec1d3c075603ac83aec1d7e8738447ba321809c40a260657219101a2e5ce3475322b5c9544f4683aa429690a880f2e03d481eb00f600f666e68073e852d215b03dcc5ccf472581ca00e5c0e6b071b239b9190c9ffa14b485a26e51b73090e220e5f07ab01f181f1e874246430289809c5721a14b485a24623372cd0b680bef02fc01c600e6c0e8b47cfa28980b180bb20df50c3f8200a29690b4484e22e55a2a3c0a900f2fb8995ca6452d23d29190c0bb26b63227345d9098cd28cc100511d48a5a4271172410824086a0435823fc09000718038d21bf153e69f170358a1a980dcc204763350a5a42d1371e11cbe0f5603e303e3d0e848c86051302ec80b181bea0e4421b990d4c06b106d5036d81bb4088e42ad22f9d20e1145eb8e28e0e0385038b81bee871945d92633823a223a914b48c46447ba32b9195e8658432ca191019160c8e0324034381a2e06a0066d019181a140d1f06679714d145c0a2f079783d1c1cf68f4a45130321a5ee4100514b485a26e23a2a3c0a9007b207b3a39f9190c0a2605d93a7bae20229690e6c0e6f471ba321817647f6a14b485a24623370dd17de0e8b47cfa32181764e4aeb816dc32073fa3dcd176498621674dc142e1681d19164f2fbe08008a5a42d0a8a184f9c0b2711e7b4cc9269620e1050d8a5890b588f2a45ff0c65809640aea477722628152e4c01040ba3bfd087c269a205c8bb21e6b83bb90e8c8b2711e7b4cc9632ca58a25512c1a14b485a1431123ffc0b5205aa05db8177017740bbb02ef01c481c4e0730039901d680f3c0f5a03e081f210f940f9747432f58d09c40a260657232bd0cb086440645832380cd00d07032316f9515ae1edaa8f01eda0b42862247ff830bcb79c85a902d502edc0bb80bba05dd817780e240e27039801cc80eb4079e07ad01f040f9087caaa9b0474452d23ffcb7780e2a07158399c0e680eb703ae01e800f5c0f5e03a2223dd8b240ed74288d6308200a11d114b485a142d121889b6f48498024e024e81bf60dfe071d01c780ea00752075783ad81d7c0e72447bb164809c40cae4657a19610cb48e8f43220322c191c064a0288813050cd006990350035281a3e0d3f06c3a3629b50686a6035482e681bdc0d6603770403c0ad8459148118223917ce8be643a4a10d80bc20bcf04cd24cd816e41eda0625afb44639c10010b42da812d96a2b58b6d68a8a054701c2410141ef9465721910193e0d0e45133e90023a223dd195c8658432d21910191c064a034c81a801a3e0d3f1d3482969188cdb50462d818b80eb20e8754aa11648b5068ed645cd01444f35c2b5c1d4c45922d41ac06017340e1a052d216890c448799072b83dc81ed60e7f476728a180a2216b80961a6d882c7811b4035307c85214e0be646bb8375c0bc24690499b0172818968c6b17b70400423a21685b62a5b0a424c824dc1bf40404047ba32b90cb0864406470327c0ce40d0e068b8342883de0b3a427482c9c1155164e080085a1454502a380e121ef94657219101a1c0d1720f78aea823a36be91c4c08f74657219610cb486440647019281a2e069903500347c1a7e5a821edd04746d75210c411ee8cae432c219690c880c8e03250345c0d3206a0068f834fcb504386ab5b6870a1e7e232b90cb0865a4322032380c940d17034c81a801a3e0d3f2d4107a68200211d114b484e22d58a10c810cc0867037d038381c3e0e2e06fbb6ad81bfed72a052d22ce9164e056c070da8a180b1442d1450d8287c1c148e0745fd87f3d191c066a066d8cbe42060070162848702852d214440ad805da11433e14823a223dd195c8caf432c219650cb4c59203220322c191c064803250345c0d3206a006838347c0cfc0d3f2d4116a0d156c0b9a02b603dc81ed60799072b829691d9c8e7f428885ae0450c163c08da0facc17cc9b6203da24b0d179e06a60931a35deb6b55d702d0d0bf25ff4100108e88a5a420481028111e0448022481128112c0df6072581ca00e5c07310735838d909c43908052d215b0450c5a5f071f35ca816748b2703962162885a28a1f039122fecb0be15da14b4851102ed058f07d6616b805f322f9d0e58d72c4593912ac16748e47468ba305c0c88560608008fff2d212102408140e3a03980399d1cd45324461794c8872b43ffcaf745a3643af03e69983697da469b232381a3405a0456b87b88200368b9102c0758291c230bc678e56b91d4d0a5a47ff966149b0459862cef81cd00eb807a003d703d781f0e07c803e481f39b4168ad6108288474b42007444513029691ffe5a1207bd224bc9a8e3dbe162c4b09799d0fff1e42881d11edeb53e966b0a5a47ff83dbdb3d059f70a4992cd51dae85122cfe01d1115ae2105108e8d4f8af2c29690b1840a9454305fdcf84d2f5d1ffe59ef6cf90fb483a242969144c092f9a610a5a47ff88414423a393903a22289a949429691ffe05421e67216300b12074447bd2fb4980c42969b38c871e03a801d481d5e075a075b01d8152c20ea745d90138814b4d73844bb01448966abe0042c602b5c2f8a0e72508e8d4f909d5304081d23ade291c94d3cae7a4aaa07b383dcd0a588a5a513988414abee05a058d20345d0d188d1b43220322c0c940cae065d834e8196e0cf62cc6a4914790a07466cc5a29fc0a800a1b14b123ca9b33889b7026e03bfd97f43bba08008474429634ad96b6a0f7e49a59539c102e84210aaf023dd146c31d626658eeea5541589476dc4914790a0746695b2d6d6999437edf5ec16850c448fff0617965c90b520bb702ee02ee8177605de03890389c0e64075a03cf03d680f82554d0f9158636c5322b587d2022492baf165a9a6441e66b2d0d3221d4f3c845d088d98460303a69056bd94b8200216850af0a292054b816b1102e860a045f57af852d216890b320a1e24fe963b1944e563c0db206d883b5c311b0f90a2c68d9c414b114b485a2431123dac1cae0ece42ed163610c880cae066f01a100d1c0d3a035216378b21e869a469ba1a7130988c8b03240192819cc0d0f0350819300cac591903c222878a9d258ec6513958f036c812c345ad103bd36c406a60ed70375c3e428be642f082f6d18d75e7e08008452046da108810bc84180aaba2bb9138ed7b126970a5a42d0a188918748c3745c315c810b6c05b805b9163b0570284522c7c01dc979ae4d7e450d103b90c120c170625a4d2ebd5c14b1aea2051a04e3880b109d08c8e033a234680c9458320344d79d852d21689143c1b642b1e06d8825868b6b4ed701a9817cc8d7706f70172a3484296917f6421903c221de9143d53a614b48ca7065b019c81a1c0d17034c962f917ec0bfb03c22287836c84a272b1e06d88ae92d72e2077a36290d520d660447210d8446e23cf0b3d05a1461d230dd170c572042db016e016e418b3052d216890f68d7a803c22287836c8563c0db104b0d16d686a60553035dc1bdd1a4208008a5a42d0a18891ffe588642a202a281516054603a903cb80f5207ac03d725d8c09c4056c2b8a23d2d17340bab02e88494d187485a042f0818c41a2e9821432202f3c92e561902c1256440200211d1ad7221052afb884742ec605a059e48c69042748d174346219101916064e0657033ec1a0c068a069d01a84156c54e509a596199a9d0842202cb397282003539c40bd58eabaf41001b0b284081f48563a86872343d0c880c8b034701a68fe5c10010b428fff2c1da151015140a8b02a302a381c2c072903a903cb80f5207ac03d721cf944920a5a4bb1957d81e9cd83d453f0287cae108f0645cd21f182c515c86adbd6084af59086a0b428d17468d21910191c068e069b23bd82d0a1889170c06082b902312d0b700b6e023a216791654057a047ba2ba93d108688464706a2892295eb01d4e57e003d3014b114b48f6e07b581e641cfe8e1a072b83b39ae54295c049788a180b40d7f945cd040b90dcc8dcf43742f35c0d4c06a906ab81dc90d700d7a06ab013703166236b43da35d980b1415480f09052c452d2ce2831662bdb605da162814360a1f03c721e1117f641684fe7a263c67360c8e03bd2333819b6095e052382628134e8ac6134d097607b7029690f4c0e7f4288838681cae0f6b2b12a2b580f320e7f4200a29690b44892f0b1e046d0450c05da05f3a2f9993ce1b640db115cb125868d8a435301aa41aee06d806b311a41088c85ca0214905b82d123ffc16d405f403d801f281f36c0ac4617d7ad860b822fc186e9f8411b70f72456bd6b98296228dcac2815da08a408db44eb22bb913de134b44e3a1a190c9419c618968a3a266d134b15dd052c42820285c142c0509050703a2d1db4878a43ca229690bb457832bb735e011a968d4e453b814f80d4c0d4f06cd0367809e2b8390a03096e02330b2d495542969aedc8d4b46a721aa10d4c0d4f035481ae01b340da606cf035e823c21f464539014a424887e0e0802931a441521b11115e04aa06a78366c279414b117f6051a049f830e9813cc141119f069991241164abadd58ec61d45014309815db4653a19100d1c0d3a0f14124ec309c60e60a5885a1428d159090c880684034715d1c2d642969143c764e094809d74673219d11916064a034d01a241874d4ce186f3ade1cdf05a245b540ac8283014229bec10050b44849c049d024ec093c0ebe020702d7c0b655c3e14b48a86904312b30b450d66088d0d17468d21910191c068e069d034d87d1c9e28927742af205d05a147ff816b12b762e7e0b1506220d70cfb2435301b98f95c296909c205daae1b56442b86a12600ea40eaeae1d40961d1f50791d4f570842a201d440f5450790f4d562b2b81238ec0e520e5e283c8e57ab1b15bf51636075603d4d5edab43011d114b486226b6aa25d8ac8c564a42c702c78163e0eab0f2f23c2d1a2e868c450f0191019160d0603470343cac7805a147b522b78878a05ac42b606d90a9d21b620961a3bdd0d4c05e906bb837b80acc8a9f8d210474431135a90ad86858e058f83aac0ed09e5e468bafab90c880d060347078a0ad881854308556620b4304006b2415ae4ad640e7f508e85f141d4c0ece62c93f10820021685a0f2a11d0bb1884c4126f48d214b48784475303b39143e056c049788a180b40beb3068d2fab90f688c8e7d1f040042d0a2a2815160546054701ea016940ecb47a5a14b11ffe31a402d02345d0d188d1b43220322c0c940d3a067f834a819ec12536ad7956b8157e85e4426e55ab820021685acc056752b3f22a28151c0bfb249d5679283c83b393cc21e28825b040042d0a24dc0e39534608e885a1431121638163e0eab03d401da13cbcbeae468ba34690c880c8e068301a383f9e8bfa02d6217181714159a08e8862244bb15918ac948b1e0f2f21a311a348c8b06470343c1a4c0d3607b5216851ffe0bfb21e2830e9186e8b86173f04006af621024a0f2395a1c9e07a8ac0304004204563a8653819c80d3208db4275227bc61bd282c807d24ed11c4100108e8880f023d5631851383a781e5c079c03cf561ca83c870c87ff83adc1f0e07c8227f0f6f837f0383c1c2c071007139586c70d414b1ac028e9e079701e781e8c534f4617831f80f328b0aa0f3052c428201424141c07826206878c84ebac728344c10050a588509050701e090f18964420bf2361d0d8886a606a781b381b3652fc44b7011984ffc14b1abd8875603d481f041f164aaa4617831f8161557b62c101a120c4485a0468ba19101a74228a03112312d0c1046f2a0503dae0800852c452d21685ab548a8a054581518151c0f5707af82d28169e52394617831f80bb455d84aa7a14448fec2969aba08511050f01cf91e0c8bfb022955b08296218891ffe55b7039f2285c1e96976302d02345d0d188d1a43220322c191c0d3a067f83498173e0c3a430e356e01896863624b923b70c450a5a514783d390b141255454310628807cc69057748a283114188915d48bf6425104c90a7155a342c102c2814b4bade09bf21446063414b1a9aa5580463d031f80a600a670535829b8982052381d6f053b8265c85da069d21a790c880c8e064b0329c1a1c0d0a052d215b01ee6a2105ac5a842826963561251303bb91e2c8a1e944f555a2608148e075bc05da07b9a8414423a4b286275816811a2e864406571557c14b4d56003a3214440ad8052c452d224bc236822860b1e095d836c8358b085383bb941eabc9a6a7c8daa0a588504029a014b80a634faa080085a1461795551126e0758a9a305a14311355290bb80bba05dd81778168e05a62a6107b6a814016850bb4056c18850cf2463481e611082884740b408d174346234690c880c8b064701938195c0cbb067d834180d140d3a0352032dc0d420d36055b153f0aa220e7f4aedb5394269655252a770784823a214b114b485a147ff82878944e54e903b921de984323492061d279b89b100b9f42dc023dd15dc8a4b6bf7052c452d21444125e11b41143058f04aec1b641f5982f9d214e07b443b924d200bc2077a686228b01147442193db9052c452d21410142e0509050706d901cfe878443c725240125e163c0b5143e18229104b517f60aee6a66222ba283ca30a14384008200220b9b31411d10a5885a14593943114580d4cc0d93816b116dc1edc4f440296c11eeb826443f348b82963306d18fc1624a49d52651d4d0c1721bf0b9faa652305c9a5c16850b85531e0b4285fc02dc0aea82d0a2e18170e0c3745fb125c852d352310a080a7e053f8150015ae052c6a5a03a19092805860be2950b2a0cc11d10a588a5a42350286c143e051103c8a3c390ed4d4992a2da13703cc886684334a335d0c880c8b0325032b819e6068218afa149011ee84380ac3052c429b0f58d195c8caf43220322c0cd00cda0f320798c0ee8cc011df5052c452d35199092404940533014d87ac68e864657232bd0cb084e203220322c191c066806838191815ae040042b608a18236840b603ba21331086c086f04472205d0d6286a60373040b87d660f7742a89263aa30216080b0c0b07074330b447bbc14b114b4d420450b0138aa2d535e83ba55115205c86e646e7a1a980d5206b106bd02b5ca89e542d1d0d11e102b60111910f45447459383ddd0b15040e167e908926eb0400452d22b5ca85a0e8642b6024bca856228612bb05f147d66077447bba2c9c24ec8b3f42a881a31102e8c8b0437812800cd2265e2f8a14052bcb052c452d21370136e0774477d27f283b188a77029f02a1a83d414b114b4876a427095019142e0ad7020023ffc24a685a0454b8345d1a3495e4432203238190e0caa0693034d8102e8b9f061d210880ae8236e1d0cd403265d8f7787ff81768a7de0ad70bb194fe41e1c8bfb02d034fc861d50f00a7ec8c170f230fff0bb1816810c388d1a45cfa3238693414b10a120a0e078730f003c8c14b11ffe535f42350285c0a0c0508028513608a470527c29ee23ab899723e1a1ffe53b5109021f391e94076007952603d1cdc0f9e038c83d980f980f67073783e3c1f3e4aa8113992aa560c6058402d02345d0c88440d4b220361d1b1486a603548352c1aee0dee11cc015b02f82312017818eee87ff94df41f340f9b07150399c0e68075c03d001eb81ebc0f8703e481e211e4c8ed76554a161060301493052d23ffc881a8d8746c521a980d520d7706f70369c790817c10f8485824420a05a061b002c9c1a2e868c50ec0191019160cbb0665819b0196e066903508c1ec1dd6898a051f0c4b0150e85281df70401452d21689188cbade424e024e8093c0750075783ad81d7c0e9b43a623a3d09c20bb302612361d0d8886a606a781b381bdc0d9b29b08317d0a54819e14b485203ded0fff299821608a6a88750075783ad80eb88ebe05850491604e43ffca69c534b43d022c2875bc3d2a1ffe0e2b458540bd829623ffca6780f9a07150399c0e680eb7079f81eb81f0c533d2998a283e959430be97d42c2814b4c0ac20748eb780e8c8f67073783e3c09c5031a97e03dfa160d2ca20800847447ff94c850812040a023c023c81c740e67473514c8c75bc39ba185e0ad7a0f304744296229690c448fff297ea2c6c0b1c0b1e0388039781d560eae03ce01ea00f5407c007c323e289972874142cf228580a120a0e068ba1a310ed086440645813840d140d0f02ed10ed4999a1eea15af4b8e105484aa38b50fff07cd038a81c560734075b81d701e7e07a003d703d781f0f27da14b48750075783ad81d7c076047392a5840b180bb202713e008200a14b10b44d27026c1148e0a4f852a245078282ca564d2c7424e024e8093c071e03a803abc1d6c0ebe040f81d811ce4a96103a623a6d0b180bb254e53ebd2056103a498363ade03a323d981ece0e6f07c783d2881d88f2a452d21388817c29ad1ddd0a5a5e6d83bb9125f35ea1ffe0f9a07cd838a80e68075c03d001eb81ebc0f8703e481f390e88878842c60a94e054c29691ffe528e07cd03e6c1c54073403ae01e800f5c0f5e07c381f240f9c874465942163015bc3c8345434d47852d349ec7d7a40ac20749306c75bc4aa803a323d981ece0e6f07c783d2889d6358b205f0c1a477743ffe6c2c1d401d5e0eb6075f01d811ce48e8f54b082ecc0b1804e17c010400429621685185e0a16028482838a4c4893703a703ae82ec6211d1098d234a9240100108e885a142d021a311a348c8b06470194019fe0d0f2927141e515140546054702028157e98db15d705a1431122fa817d605a405a7135c852d23ffc144e0e0f039303a7c0f2c0f37079d83cfd0f44076443c0a3c5da16a39ea75bc3d9a1ffe0498075baeb7875fc10010b428fff040b012600932049a049b037e80dfc0e3b074f01d440eac0759075ba3aec0808040605a5816a0a2cc07544296229690b408d174346234691a3686440645832380c94064e0329032b80cd80cea033e034180d080d2f069d01a90193606690677033fc1a1e0d2a064b8349819ec134b28f9a1410142e0a160284828380e708e8e427084c461dac4914a3b20738452d210b8a3ca0e8e428883ffc173e1311113f030e917f70ed60a588a5a44bda25f9426609b705cd01d21125e074a59cda15b1143411d10a58862268e6a311c17ec0c374f370184111ee8524045d04fa83112312d08e8852c4311215481656519642990296ca3648609031b015a50acc89a728bc821fd08dc88db44758217908a4051e425f21860a3302baa08e88fff030e230dd13ec1aba45cfa2fec12f6d1a74475c62a823a223dd0a3cd19d046da7b610ae80aca055fa1324929c11d111ac048a0575a2b3915760aba132f052c452d34630186ed17745fd83a5d0a180e9a452509f68296218891ffe06090637818d80a70856968bc811b911b6885e444f8137012f405e40439030e90ae8158a08e8848a118f061c461ba2e6817f60e97429622caca2ce856c2859145a914941a2e8c55052c429c227da859c3ffc5cfc14b114b4862246232168186c044eb18b32345d0d188d1b4647019101916064a0673819d80d100d16069301938195c066c06830326c196e0669067f834a80d420cf6286004914a1888b9a286503a69a1a00e974286143680e70d0db688d310351b0e8d8a435301aa41a960d7706f70369c473017c10593944881896d10246358182014bc0c5f4c0fa14800bd40a874294074a852d231190c600bf60fdc8317d0e90852a40750e8e44bd015b0164e510245fb07ee4186ed110285950a0823a214b10c448a5b0319028ec11eeb8264439022ec0ac28562446da1592721411d10a5886224625a1820186ed0eb452d8607da1e808f74f3b222ec0ae2236e08e88fff118d824280bc823d542b122b1c15be2bea08e8852c4311214e1345c06380293023dd10fe367642b4215a5113e0af70575a2aec485c767023a411a8a1a40e8e452d224bc0ad8042e2841958e87ff825d85cfc14b10c448bfb061ba13a50c1102d60a588622460b830dd13ec8bf662d50622461d2187117ec8a060a588a5a42820285c142c0509050701ce11d1c8e97474d213840bb50f02a1063a6a14b48a86053b029ec2f829f7106bba35e90d4c06a906ed0373c3f900be7485381d210bc21f85132d052c452d218890c100c170625a3a69a1060538425f28494148c061803a423199147c1fca02f085ef049ce84465009035dd10f4074a4353013511bb40bcf0be3052c452d21370136e074843a5228f83f9405280bde20128200a29690b448fff2821210500938093a06fd838e80eb8840e040f82d7c0b644ddd0bb185824420a211d25072168186c031664747a2bcc1a2e868c4647013840bb406440645834581a4c064e0657034180d420ade2779a141009848d87436221b190d4c0d4f06ab815b00db00dab06dd82a7815542abe1ffe50280715038ac1cce073403d003d781f0e4ddd0bb185824420a211d25072168186c0316664fb0345d0d188c8e03220322c1a2c0d269fbb04014296229699ffa84120218837d89bba17630b0488414423a4a0e42d030d8062cc8700468ba1a31191c04e102ed0191019160d16069301938195c0d06035093bcd0a080a170284828380df88e0b42b6024bc4010972b46b3225bcf99c14b114b485a246233379512ec04e1271493f650b68062c062d038b80e6c17630b0488414423a4a0e42d030d8062ccca0c068ba1a31191c0e8b43220322c1a2c0d26050b81938195c0d060350cef38200a23a90a588a5a67d62209c112e044c037d039982ec61609108288474941c85a061b00c5990bb40d174346232380c880c8b068b034980c9c0cae068301a849de68504050b81424141c0e37472321c913e9686b8435d21a980d5406e606c5c2d882d1231199f208b66062d818b81c4c4a0c0bb185824420a211d25072168186c031664743a345d0d188c8e03220322c1a2c0d260327032b81a0c06a19d1d052c452d33d690e140f2f07ab05d8c2c122105108e928390b40c36018b3217681a2e868c46470191019160d16069301938195c0d06033481a849d1c4373473f214100a68053102b6024bc3f7a8db6436e236ed0d4c06a906ab837b81acc06ee03630403c111c84c4481182f9d086c093e0f6d87718475214b1188ccef242c8016441c3e0c4f0315056002ec61609108288474941c85a061b0113ac62cc8af3068ba1a31191c06440645819841a2c0d260327032b81a0c06a12779a14100a5c0531050b81424141c44db03a121e190f20c40d46c3a1b111b1486a606a781aa41a9606f2037501bc41acc06ee052d22b780fb0b58b02b6024bc0fa087d6674e83edd0fb88fbb43ef23ef9164e0fb247f903fb80fe807f207ef01fb00fd407e807e703f281f8c07e0278222fda77c416850c448c4b6257217a0179e05ea02d6217c50ef885b610090bce907087ee41dce894b04a787d2a74743738475231199d1485180707023ec0c500c560bb185824420a211d25072168186c044eb18b32176815e60d174346232380c880c8b066f834581a4c064e0657034180d42052c452d2166415bc4e8e073db0dcd0a22053102848283889b609c603c121e316b1607d46206a15b00fa08d874362236290fac8fb743530353c0d5207dc46e581bc81b9406f1037703eed0b300b2603ef21f611f7c8fbf43f0a3f1d0fcc87e843f521fb11fbc87f243fa23fb99d3a0ff205938fb282d123fd91fee07fc47d9a3fe90c320ffb43ff03ff80fb48fb64b0b818590b9217c60a588a170ef9b392e3bbc100108e885da274112ff910cc043426d00e1b829625d8c2c124e302730214100a620a170284828382c188df7039e2168186c0068c4645833fc0d4205a142b6110352cd08d8746c5217040d4c06a902d62352c1aee0a9611cc05f058aec14b19c822105108e8168186c03166468ba1a31191c06440645834581a4c064e0657034180d42477761b9a8da9164e22c045fb10be93f720a5b051d8d5646916e09a0ae02bee08008474421902198086805a163bba16811a2e868c43220322c1a0c0cff055fa2a589b1016b214b485112506229690ad8092f11433e9f8200211d10a58888f02240112408940896072581ca00e5c07310735817689c268504050b81424141c0e3661da8e418396429699bec072c508e8236c1c6c851102c505f952aee093e0955212b88eee85a0468ba1a311a34864406458323819d40ce60687834d80aeca316030c013f21dac5d8c2c1205a15161a16811a2e868c43220322c0d140d3a0687815d9878a23b602d622e1c57f537719b464ddd44478392c0e50072e0398cdd7a272ca0e871f83b580ed20eca03b3014b19b464da64bb1937250a08052e02988285c142c0509050705e0d1c7d136a9b524da7020028414423a316642d030d8089ca0c8e068ba1a311ce68688068b034980c880c8b0327032b81a0c0d2b067f834a80d42236a5161a2c9c45808bf60fdc8d565ac6c11a886eebe641c7d052c65ff3368471f414b11bfe8a1681ff052c452d2168509c205da02d02345d0d1886440645834180d08068e068784d2c878a05ac66c411ddd0a080a17028482838876a37de0b4285c205c38acf874f83cfd75bc1e9208028fff0208902f4715c7f2879ca8d874a88b1208296216850c448fff26659337c9ad085dc05dd02eec0f908f776608231f8160e0ad7020025f15ba4414b19aa48c7a063f1358175bc4c1b186b8f7e852d23ffc1f340f9b03e483de90f9c932e605e228981a748582269801911887429691ffe4d2707cd03e6c0f920f7a669601f39144c4d3002d0a3ffc0b1840a94f84a9ebc1bdc8788435302c180d7016234b0482399815608e758d203238116e0f26444d88a481a2cf04e15ac11b40f8481632054c3ffc185e49f6250602c1e4f4429690b448c46668aa2ef8177e05e007cb02d6c81d28c2f2506113f90a80053c050f88e110ad862f299f84c1b20560eb781efca2730583131890a588a5a5082884c40ad840be51430141014362962660083ca91dfeb5b50523826dc12bc963a185e0a5a6673933d0941844fe42820287e2fb416850c448bea05f581690169c0f7b456b82c1c164e0b3f468d232389ae425d899c48f7b45838637110752839160e0ad789cb04744296218891ffe058e058f03e190f74ccb94583831f80b3c8d174346219101916068a06878591c878a610a08e8852c431123ffc15e64cac42c703dfc0f800f8643e203e2899728c7e265d01da10b15306a0b1532e275bc3e3a0a588c2f050b029690ad838ac206622cf9143e154d068d2fbec785c14b10b42862247ff9308499228bb705dd017780f9087ca077d3304118fc058a260d01da9136e056c206c1142c15ae079145850798d0b4091b70cd90a5a47ff9320c1f340f9b03e492ff80f9c8b1605131306881788ed7463d4bbf829621889989e8c7a063d818f818fc05300533829ac14dc3ade260d83bfd815814ee03e60312d1a748d3b469f234fd0c880c8b032401928196c0cfe066d0333c0cb4098a26308520205f410010ad83cd70817103600b141cc351399142c52c48f2a5893a2578206085e90565010f8856058120a58858a261ba17d01f2c077e660db30680ed889b70296229690ad840d820663142c143e0f27456b81e2516140a4704af0c7f82d0414b114b4cbfe25942eb781dfec0ac04db81f3097f28a1b14b123ca9148e095e11398c7f8167cb2034322033c8640ac5821ffe4c192607a17d01f2c4c151f353ade1f3d4c1414b50fff05db81f210f94058a9827051185a30a5a6168a1502600ceb787cbc29691ffe4bfe260303e6c0f9207ce458b0289a5dc4eb78815807cc2600231ea5fd415b2284c296997f92ca20a588c7e941d4bf942a00bd02284c14b197e007464acf81250575a9405513984df9082c11aa16a423a90a588a5a462323ffc96824bd74517028bc1e5e07a047a38321875bc8492024a039ed144c04e20543a36990d4c06e61023b5b18296229690b448c4665d312efd190c3ade424a12f150b680bef02fc01c600f7c8e8b458b0548461f4296997800f4f027102eca563c4915e8d43ffc1f360e2b07af03de997564b0a0e890a5a605e22a183e128dee437c237c90d4c06a906ab81ae00d500d7b40dd052c424a014287908326a40e9052c452d23ffc0a080a7e053f81500144c050e25ca83e6c1c560f5e07bd21d11092805898179040042962188975bc8927024a0297c14cc0536093028dd50e788e8b037e039f8195c8caf432c219650cb486440645832380c90064a064b033180cd00672068701a8019b40d0706a5019181a140d1f0667834fc2696056c056b92d281896a3cf25a781ce9127e4b5165ae855151316086f0b02a205d0abd0a1e080085a142f50415535748421060d010b90b588418022a02ffc577c6dc13b026056131e450904c5039d90bd4798e0b42b196107081ce9131405ac6284839d90bd2798e11d4852c452d23ffc08fc0734472d2321875bcbd04424a0289871bc23a914b48fff2594211f811fc0e66039a239bd1cb48e3f464301449e82429691ffe4ab1258b21d401d5e0eb603ae23af81d54876054b083a3d1ce48bb302708b430162cf8021ffe4b0607cd838ac0f400f5e07c381f240f9c8f7a43a22b430162d0b4614b48a8620c51f09852d32b1495f83ade2056102f40f980f6707bf23d2a56d423a914b48c4642490c06095d08a2e051781c201e5e0f3e07a383d291cf68f3647652b430190c0bb3058b30e4852d32b811eb607b207b3a3d3d5a180c867a3542ad052d32b601f3e0f7e438d03b6d93781d1a14b4ad0c064312b481db43d1a1d9f05a2462322ecc958e8bef02fc01c600f7c8e8b430f22c58a90cf8010b12d6ca14b4871107ab01f080f8c0f8f47bb21d090ed285121d6f22ecc190c0b1602708124873a81498186da1aa62cdc14b11ffe046a024a12aa51d5e0f875d6f0f8f980c4aa5852d2eb7809c23b6e14b48fff250f129b81f360e2b03d003d780f9207ce47bd23b5d0a240b0b056b8841460c6058907ff8f2e93e128dee437c25fa10d4c06a906c381aa01b9e09875102076440f10a19f029623ffc1bdc86f84bf421a980d52093e06c381aa01b9e0987501c8f3943b220efb4775a3c99136c051a0523af69852d302b075bc40bd03e603d9c1e940edb65252141014340a1e079523c5944e6137e0200211d10a58a3dd508e884140b40be15068ba1a310c880c8b0657032dc477808f7445d0149011b695c73fe3227309bf08474420a05a058d20c4281a2e868c49a58191019160cae065b814b160c6056c0db2128981e2cca270777328c01dfeb51b04db3069a287a361d1b1486a603548352c1bdc06ee11cc10a784a7c3768200214b10a103cb542290236d15d684226e8b0401452d216891ffe049c049d01d401d6c075c475f02d7c1d54876054b083a3d0a24f752185e0b0a9413457214b506f848f5239887ff9156893760f9b039a01d700f400f5e07c381f241ef4c9f693e90db646dda1a981aae0d4b037301b1a0bf4141089fc8e920a588a5a47ff9276d0928126043a2326fc89fc8a1f076bb0b4c3c450a9476bc10051b6c86dc46dda1a980d520d5706a5835dc1acc06c60be096b08200214b10b42862247ff82b5c0b40b1a41885084742c12176310828345d269606440329032b81a7422c3615210f141dae85ac64dfa2e180b8447172bb70a5a47ff81d110a230b5214b485a246232138892c88b6605b382ef8177e0c5b03170399816b607bc64d582b7a4d3c14b10a080a17227f0e87a4b6015b09322497864d09268076b4e846152410050bb4164063132376d1bbe86a606a78355c1aee0dab035a05f04153c883b111d0a5a42d0a2b5c6348310a0b0485d8c854822c349a583b59173422c60b20216b11bb486ee45c301a980d520c3746a58362817f648451e1f49720743b18401dac85da20780aaf852d313f90b1405400557253902f9414b114b48494093023a1d8b2444fe42888ed68200a14b114b485a2648022a3c0a90072a079783d581e9ec93142490125014d41260473f232b9195e8658432d2191019160c8e0325034380d320ceb066f834281a3e0d3f09a591648878a07664be42144492768b9a02b6493a8bad062282d0a2e180b880c37648aa2fec116e08cf04e3286382b6124b10a5885da2153076682962296915ae05a058d20c4282c121763068ba4d2c0c8843c50683034e82f90c91342820285c141c0e7e478da24bc119e058a09c70aaf82d0a188945868b8702e102e18186e8aaf45fb036d90db88c4b435301aa416560d7706b3015a52f82e9ce0802852c42d0a16890c44856c22ff11668916c849c049d01c780ea00eaf075f0103816be0eaa4747a39c90bb40494050b826191b0e86c446c521b190d4c0d4f03548355c1aee0dee06d5835980ddc0dbb0be08403c088c8be6443d02f3c917a8b0e054f02abd153e0ad702d02c690621416090bb188b0d1a2e934b1163019100b588d06069d02e180ad28c374595975782ad2152815ae05a043462322c19fec5760800852c42d0a18898efc4776454f91cbc913448a16440238dd09280a17056b816816348310a18e9a58242ec722320800852c42d0a18891ce6980f024a48938200214b10b42862243a121250142e0ad702d02c690621416090bb1884e91a2e934b1161a1910878a064e0683034e80d4805ac42e102e1a2b8c14b190dc85040535014c4142e0509050701d01154c0ad702d02345d0d1886440645834e80d4259a20a588a5a6418a1b991b9c8dcf437421a981a9e06a906ab81ac41afc0d8706ed036181af40d562422239ed09280ad702d02f8544274a11d0b0485d8c1a2e868c43220322c195c0cde069d01a90196e0ce60350915a40f048a1e38a10401452d216898f1a1b645e6b85f0417cc8be7450f02868088c888e42e5010a4445e883a04c3226b825d414b114b4c81f079b01d018f1a0494056b8c690621417631161a4d2c458c47f4453f85f0525f44b0e0a588a5a42d0a16890c448aa7055302dad0b6c47a323db91fe415ae42c202d02f8542c1217631161a345d0d18b58b02d622e180b8406440645830dd1a7406a105fd82fd82c268c4b50972287814b60a4a2cd1052c452d212508fbc8a7f02d0a188915ae05a0509d258242ec621051161a345d0d1885ac43220322c170c05c20683034e819fe0c375a8002fd9095c100514b48c464961a6d880d4c082a5a72835dc1bae0dee04158255c2f8204c44362236291a9e06a90368835981b4e06ee044722f9917ce90a7021d02f6d18ee0a874ffea100115ae3e15108e884e943d2b4e010bd08ea4296229690b428c464517014601cf68494056b858242ec622c342d622e18186e8bf305fd81e09143d1e3a11d4852c452d21685188c853e02a011e350a300e7b424a02b5c2c1217631161a16b1170c0c3745f982fec0f0489562fd30401452d229dc0a7c054005430403d3e3897bc037c25fa1088c86a9041d010a4983c14b1173405da0ab42603c09280ad70bb1a2c38200a23a90a588a5a42d0a16898cce4740444b822680e6c0e37471fa1250142e0ad702d02f8546348310a108e858242ec60d17434624d2c0c880c8b0657033781a7406a4065b833980d420ade23132c74d0d4c22c361e2915a40dcc05ac472321704170c0a1e05b5a30dd12ac0bf302622600427942b780800852c42d0a18898e5e47360739a603c09291ca28c4c86a606a5835dc0d8406e606f7470e8200214b10b4286224745a1250142e0ad702d02c690621416090bb1884e91a2e934b1161a1910878a0652069d016b1170c05c2061ba2fd8425c8c4b4d1702cac14943676421108c7a38611772384414b10a080a17073dc6908200a29690b44c6b8453f8150014340a1e235d11b89081846ee0557a15381076083f05b5a22391acc86b443548355c1b140ddf04c322e585f3410050b4486dc46dda1aa41aae0d66037701b18111c90a711188be68200a20a98da20aaf46dba1b711b768d4f03548355c1afe0d66037701b1849ce044651179f2482d131b0c16d68a9e425c036ad1b5e8d4f06ab81ac80d8806c112738256c4c3416890b800b7b0f9227ca40ddc8446435483628f96c1e318be81e0a11d485a142d1231198d208a2e028c039ed15ae05a05f0a8c6906214213a4b04884742ec60d17434624d2c45868644064590f14195c0cde069d01a90196e0ce60350816b18ad205c105c301e0916d68c3744ab02fccbf4c10052f82100f234031a18155e883b041f82239427613120db88dbb43548355c0ddc06c625cb04014415319d0155e86dc46dda1aa41aae0d6603630111908504aaa0b44c66e054f22dad1b5694ef4521040142d122dec0b801f290f9aa10a0223410050a588a5a42d0a16890c448fff072f81f180e848769424a0285c15ae05a05f0a8cf246348310a108e858242ec60d17434624d2c0c880c8b0329032b819bc0d3a0352032dc19cc06a1056f118994274a2c361e281a988ad20b9f46a581b980f0c85c105c301708143c0b6b461bb18a417ec082a50972312d08401a2e059582928118ed9da0a9c09570ab68aaf8200a16890d620d8706db03768155ec61b0262220fc0b81184a08028a5a42d1229fc0a80088e45f3a20ec16f60daa06db3493912411648280a15db4c260329d0ca88644064581a100d1c0d0f09a5878a0878a061c461d22fd8fcac2969125e45f3428201444143e45dc2152904091d8c8ad78251040144753179d104c08970226011f811fc0736040d823e88a2c237e0a58c5bc475781f181eec858a22eea29a8142c45d90ed345db456bc2c2a2ec90a943b4c100514b485a242ed05ae08b40120902aca1569154c054a056b8c69062140b6b49a582df80a9c05c005bd82bad15d4882a4bf0862c911360bfb029f0279c3c3423a90a5885a246233164489fc8a2e028c03d1c1e6c858a22cd03b290bb416b80b37a28388b40055942ad22a9815ae0b6b6161104a016fc05c00bf4878286db21b710d4c06a906a583598b1dd0a9829641a390d2086440324034381a16134b0aed42c90c4504014296216890938093a049d812780ea00ebe020702d7c0b640eaa42c5115d01d1e8a16204b249810cb0865a4647019281a3e3f0c4fe7a34fc181c3ebf7d9b097602ed3db58288c4fe861bb086417ec0c4b509722cac149c310f0ad304744296216850c44a3bc047ba8f300c388c3761bf02fdc0b588c4b42e102938d5d4100511d48fff02088104810d4086b047f812000e280e2b438c020680e1ca9510296216850ad81f17229501bf109280a1709de21ac50d6886a606ab81b981bdc0ddf08170429c1c0c8ad702d02c690621416090bb188b0d1a2e934b1163019100b588d3a0352438182d12162853e686b14359235990d6886a606a781aa41aae06e606d581b701bbe102e02ad22f9d272a0b7b153d0d7246b9b03601a9e06a906ad83599467c16890988898744ab1578852d2286e16fcf35c205cce6e080286e6437421a981aae0d8706ab0261d60b213121ffe046a2271a1f2589ea07bc54aa016282a750ab2160e0ad7052d313941dac84e102ed02969125e056c3cd70c96464ba1910191c0cae0930162382962285a1bcc14b187508a6a0297014c4142c0509050744daa1c005a1858510f81887eb0180200a23a9894a0eda076323b1d8982902e43732373d0dd086a603548355c0d6206b806bd0355823c2251c45559756852d224bc0ad8228612bb058f06db48be643b0a2b5c1a2e868c45e790d800c880c8b0350912b917ec7ee60c448c4b4304212e86c3a362d0d4c06aa037301aea1db4100514b485a24623311d117de0bf202d7016c0189c062903ca21e290bb4092f02b6058f089008d874362236291b1686a606a781aa40d540d4b06bb8366c0dd40d66035d0e459088c888e429f041a0ecb47ced255484c446a5a353912d4094f03530353c406006ec05ed85f1852d2176888d007804497815b02c7822860b5c06d88292043b6450143c00200a2969125e056c08da058f0450c16b80853903b80b408b270961a6d88420a068c50ec01a983b268c8b06bb836291b168cb7035481aa888920d66035d0a7d446fc100108028474447521158115e04824415212240840c4861ffe0f9b076ba1e211e4cb018056b829690b429609108285d8c86c0162342d0232381a2e868c464b834280d1006440645832b80d480cb703508d62c125e07d047dba1f711f7687de47df23efd0fc28fc747e5a3f3d0fd28fd7620391035173405d40ba8816b10bf8437d0c35040144c3a131187c2896e0255100282002100511d48d8746c5a1a980d540d4b06bb836380d9406ba21f9a241841c40482440ba2328084018b43d4304744475229691ffe08f742448120908ac08df445b8119852fe14f5607f03bed10f404c604b5211a970305a287ff90f481f360f7a476ba1e211e4c88cf02c5055dc855e153211d010b5510242969878e87be476d21e51119e05da02c5013842aee15323e77301821e243a982fe3ec982ed10ed41e148f1e4b2210b6129200d8746c521a980d520d770377047840ad85a8a0b141577215785f95130ec27e48f0a35e90d5206a80ec9876443c050b50767d0b9c874a8b0727d30fff219c10ddc1ef48ad72152029691d9e84e102ed029690b428fff02b606d90125e11b40b1e08a18214e0ef66161058242ec605a059e48c690621422c3468ba4d2c0c8822c6069d01a90173ec2192fb7060a21be85ac91e885a1831121820476c23d8189742ef093042f1856bc3738fe5013114730c4820c44c2a421b010d842ec6162342d0232381a2e8d160693019100c9c0d062187030dd0c10060a86b343550a590d3a469fa19100c940d17032d049802d0414b10c448c4b61a52249c14cc12604657219610c880c8e068b81a640d400d1f85f9040042d0a58242ec6162342d028b0d0b588c8e034622db80b70065103440322c0af08cff0350a31a8200214b10b42862243df30bd015ae430b0b0485d8c2c4685a046470345d0d1886510344034581a4c06440645819381a0c0d3a067f81a844586c31051db018200c1442fa4625a16b1146e0632051d816e00ac4a3170af10622461ba2fd8189685944585052c44938299824c08cae432c219690c880c8e03250345c0d3206a0068f834fc85f4a27a167505a14311230dd18748b860304308ca1778498015ae16090f143eb9832c21969191c064a068f87f3d7e188d3f476d0fff057982c2885a88f9b452d2a538125f0b7a119e239a0b14056c20f0107782c7642a51db505a249552b8102624138052d4162a168c19613dfe88222aee153a215782969125e295b20f01062a149c19610cb48c8e032507f3d7e188d3f84ff052c42d0a249c24c08cae432c21910191c0d0e068b81a641a140d1f20f784d2c18748c3751631b2c9a8a081786e7a4bf9d70415b0f7342c280a58856c2067a17681dac8a16056b8188981fe92604657219610cb486440647019281a2e1fcf5f862fa391a7e0b3a45fb031b898ac29691ffe428f61400f3f852d23ffc8516c2801f350a5a47ff90a1985003e1a0842d1e614b48fff214130a003e44296984ee84e2820717587d1d1f2b213c01311130e87804467c104a0be9d93852d23ffc1c540e67075b81eb8841e84da02a1014e814f430184270026e8137c0efb4775b099075c41f3a0a588c7e050b109191396051a0585011d10a58862247ff9070017f61fcf4647019600cf4069e18afac5800a4c0a4b07932312d11ee88cf03180241811cc91b146f10fff03c4306210d7086a60367010010b428fff05851086d24c08cae432c219690c880c8e0325033180c8c0d1f0fc6a7f3d7e188d3f0f1402fcc181c3ebf07932233c140c84ae025f224f80942082f04f3a16b1102e845602e081080f66cf21207fc3ffc7b7c14b10b42862242fe02fd80b588c4b4fca817a40a4c6aea0a588fff2100a25d8831807ce463f10431141c420303c4305f60bf50759161507021ffe0ed760d3a14b118fc0a160585014b183da89270930232b90cb0864406470345c3f9ebc8405fb08f3c59d507a582fa0fff20c18f6f87ff81e2182d8c1d720ef0223981be8877043b41848358a4be93994352d2a6486a604670232c0d6206b881690ad681d10a5a47ff81380831807ce60b628e802fcabce54abe012a01a968d4e4a9921a981a9e08ce046581ac41abe1fbf443ba03b829623ffc124c0a6f052f829a824c08cae4657a19610cb486440645832380c9406990350033ac1a3e0d3f20d48c060834a3b5e1ffe220803e727c25d71410050b4285a247ff825d8831807ce4faf22e682fca89874257104311edebec804fd230dd758288b705fd010802a6405ac441521704a4247c2479b488161bdc9391247d08e7447321158115e08ce52bb0fff20bb22b5882fc3e691daf23a044090d4b4a9921a98119c08cb035c04910473c16891ffe416d076ba8e800ab485594bf2a2a9899ac2b5e07fc3ffc82560f7207b7a11d10a588a5a4311215b08206a2860539814441436077243c723b390a3404dc049f82c2817f61fcf464701960199c066a033d034680d3c315f58b007ab41494077a44c5823dd189684ca4483018c0086c1e95361504004f83a7c580d32869a469b212f90c880c8b064702118190e0ccb066f034e80cd20ce6033d0205d105cf37217f6184f0b410ad7207f9047916140bfb0f3085d8c186e85a0468ba1a310c880c8b81cf052c6081055dc75c0410c43bb23b690a340b0a05fd85d8c187485a045cd034692fca8c8e049f202c87ff9040c1dae8f2651d00233c2fca89874a991d9182b640c9852d2144414363b1e1614f9a608008401423a2241810ee08f74a7aa21e810f60887440ba1ac510565592116e561e29c8590215ae1dca15ae1e3a15ae1e620a588a1605078f169d6f07cc858540e5869d01a85f6443ffc1ede96090bb1878a07dfe187214b4892f047321ae11ae686a60354a4e9835c235cd0d4c06a90373037b80ddc102e0807902b8b2021565154e4a6275c040c148172565852d224bc450d030614b4892f02b608a185d7e953a1d70040b89cfc15b205d4eb7838d42b79e674facc3da429693da0092f08da1027cbf7428dc625c100511d48a5a44978239d111c841c04871fbf9d6f0f9f82c6102a079b2f33a14b48a860f84a1be11be486a906ab81aa01af6947279ae40ba09d2a20718750a5a43b02a584812e8a2656c30bb27c01409402b6407e82962296918f40c7e02980299c14d60a6e03b0253b8176440811f00228980a1c0510073923a6d79c61d320b180e724a02a069829622969807e8a77029f01500150c296146430403d0c8006420bde028581bdc8def43530353c1ad406b806cd01bc01b3c0de620260168580a80e725f91a30380a000e9b4304830587fd43ff01fdd216b10bf41fb4461d25884a02d01141d5486160593814001d368c171f573fd4829621370136e0749474b27e450bdc7e2e11d4c0400605813c00b14f4fe0b1047a60a58c039450b014280ec0c0291ce50a5a601281d8180520e7245d90fb587c00850e028803a6d0e988ea7456b88f752f8a501614b48a2605d901631f00429690c44bfa64539814f07fb48c4703180fc3980320e72450fbf01829630021136e0e96520421a981b340ea7456b884747dfe1fcd4be281d3117e614050c0009e6852d2ffa87fe03ff84a02a321d0c8c8644064701a640d3c0c3a51d40fafc0e98850c1d370a5a42d0a90243f68074c42d621430182c3a6e0d1c86914322019280c9214053d951e2845cd81a391a3c869143220322c0c940ca7034c01924280a23b00237218411174fcca0c44bfd31f570fc2c18968b2b15760b3f9fdc839c97eda1e281fce829690b428622520487da40e9885ac428603a6d0c1223660f8b0312d18748d3a45bb8191012fc8ca704f9846e91243faa852d21889143e0a1b03a623a6d0c120c4b469d21a790c880c8e034c8347c3c507c1e0b42bf6d0a02878a1fcfcfc3c1ce4bf2346070fda87eda1e287f351f690fda05ac8a02a3a9d15ae5f160c44bf051fbeafe190c880ca7068b8167918dc23cf4625a34ed0d3c8c8b064701a600c8c14050fb487fa030841889190e0d3a0a028312d4812060903a62fd1074dcfde10c880c870fcaa5014fda41889198c0d17034c8167918dc0c4b434f232380c8c1405441b0d1f464701961f8b41889188e05a15f9ba1910190e0cae0347034bc1a7414050f14090244676074c5fa9030e91a6ea366032403a6d0c208cca1fa21e86823a2168517e605fa1f5f816b11d368b8e1fa208e40353a3f3a023724c3c2cf414b114b484dc04db81d251d2c8a3e02940aa4979e25f06472017b35f9a88de868b8abb02d04291811363f200a0104744f1422e6c1a3c8d1f4348a322c191c064a034c019600c920610447ba5014ff44fc31191c06587e3f1f9709e53f160f14018710d32869c432201928190e06567e21068e4348a19100c940ca7032485014aedcfc087d5c3f0b7de70d1f7d530d3a434f21910191c0699068fbea8831122c9c7d6268a6181cfbe60e988ea7456b87f350b4091b742550c8e05fd9fcf9f7922fd83f9e8c8e068d01a7855d8542e7db20eaa42c5029690c44bee50fe7a32380d3c0c4b430483a6d125efb3214b4861802fe07e550c88092f034c8fb301d368c16113f26aa5f47418890c103ea71897058c02c4839c91d54b6776e3105a14311218280c106ab21d3688cf0281255a447342a58575414b10b42862251d4030580c1205ac4625a28dd1ec416857d76188a1ffe3e741c550c160304a3b28bb187f350b40861c468ba49411db4162837d2730e0c10059402cf2345d1a348644064701a381a6c1e280c390d3a434f21910191c0699068f8fa393c507cca0800847442962203c0810043204330219c0868080604058f9cd7ce88c7e1f45a2b5c386418280b428d1f111c1fcf9f3b037fd0e18be15108e8217836c43e7f06fba16281c368b2771db3cb502d02381d0d189dae064582f9d19fe05e10ac3052c450b3e699d6f071982962f8001f5e871947f5831f87cb08a16038622b5c2c1205a04f14034692b288b0e164e1609059fa78a01a2e8d1a4322032381a740d360fe7a8ed830e416891bfebe141f2428bec36c412c35a7281a981aee11e10b1e05a315dac8be642e5239c8296237dd142e1b64038626d8825868ad71a7281a980faca11d06c701b781b7c04c6055b83e9d1f56be15042f011b911bc87d047dba1f711f7687de47df23efd0fc287e447e721fa10fd48fda47efa3f987c3a0adb07d7216810ae0495a36ae136005f32386d0adc0bcf07d722bdc93b4589064bc14b109240494052f829980a6c0df74b1e046d036c80be645f3a40ac214e0bcf02f081c050e0489aa4a851b2b8296230bc0ad83da41ee98f7807bec8dfb06fba1251d6f414b17aca84014296216890930049c049d038e81d3e0752075701d680ebc0b5f07392f75009840494075523a3d7bb83a9e188c8d8746c52b70c6c5c14b10a140b27056b88760420a211d0a02a36a856f3d3a8200a16897b6e1fda46ff01c78081c081f05af816c8756608ea46232f59c7b263d3d435481ab81acc0dd603770408c111c8be745e7210f118ce090e61bb04015ecf85a2847523a3d0984a31046c3a36291b1686a6035481aa81aee0d66035d01119111c88e6448710ad9ece8f599080285a24fed22a3c0a90b722080285a2420a037f80e3c040e05af82c2c1ce4bd6751033d8d4811a1aa40db406dc055505599ec2a1a981ab406b1035c0223911ce88ae08790c46436c02aa80ab286dc46dd21aa40d5406ee06f582f9917ce8620431d031191b7c0dee02b70317d0c040c6a031a018850de8a06646a78a37c0dc028d544570af29e7d3d6082962eb790928ad8a0c44862406251260852d215b0125e3d4e02ad22a7911d48daa46d5a36b90d4c0d4f0355037b80d640d72037a01ad9ea0423a91b6c8db7436e236e90d4c0d4f035481aa81bdc0d6b06b301ae81bd6154c04472ec9c473c1b580db80a9e0ab5052c47392125016160bb202c48f4b009840e8f42850f4b5280aaaec420b213855db0c4646c3a1b111b148d8b43530353c0d5206aa06f701bc40ddc0deb0310a55300c0c8c6702b60be782962eb79092404941e8982ec80b12ad8a08028b161e87210481764c66a080285a25e83a2a3c0a900bb202b63a7b91be0814175c0811e0802852c44130209c75bc8494071ba2c59396c1e580f544982757e11e910fb2379d0dec86a606ab835dc1aeceb0a188c8d77435e235ed0d4c0d4f06ab81b201b2c0df204cf26b74abec296909bcf3760a5885300533829b829dc1405419f1356130f3ae50a593a720a593bee0b4514b64980277783732373d0dd086a603548355c0d620d7a06ab24e787ff8f20c0e888b0b1e63a14b17910c06214b48fff1e5f214400f10bc84108e884143758f2d61ffe3c89076ba524c1ffe2385108e884147936f2ca0a588452028408de829623ffc1edebc9d03c4284e90a680a6b0297014c40b408d1743462191019160cae065b8bf3d2fc8afcd04a78eeb8296214219b6c10010a588fff07b7ad4f8621431a407bd24d2c73a8220203c4211480a1008db4575a10880830205e0a58850a1e4208414280a84ea1ffe8e1614b4846a05130ed68125e052c47ff8efac75c40f7a5df8229b80a643c53076ba3ffc29263c5c0473a2399113608b71db70edc10d4c0d4b06f70eddc37ae062043c42eda1181c0ad618b327984191c31a4068b3b7c835c21ae91aec86a603550355c0dcc0d8b037b39cf829623ffc09b809b70775a3bed1ffe3bf8456b08e7462cc85a047b7a32381a2e868c45938798463480d1603220322c43b00d3a065b8f08d175c277743732373d0dd0a774035301aa41aae0788435c01bc01bce0d7a06ab0239d11cca51c044d822dc1e4cbbd076f905a147ff8c2290d4c0d4b06bb81b981bdc37c903c42f018782408e75da90226c76fe3c9a76faedf208008d7346bb21aa41aae0d66037b0c4d80c40881746070154457fc10011ffe08b70473235cd1aec86a906ab835980dec313612130205d08c43c9a206e86a9036e0373c1bd42777031026fb4aff4ef151734efb2174e0baf16d73be929270fff05833be787ff8ef9875c43dea0a588fff057989ddd0dcc8dcf437429dd00d4c06a906ab81e210d700d7a06ab0283c11ce88e6528e03c9977948ad67669062246070306c187c8c4b4318060687ff8c599191c06641da62079829623ffc440a0f7a45830ee610d7086ba46bb29fa00d4c06aa06ab81e210dcc0dee06c581bd8484c0f2645050ed6d1ffe3b1e456b0841462ccbb4d0647019440cc80688068b0347c1a4c0d2e07b7a2c9c41bea1d8068ba1a316c9806440645a82e8473a2399113608b71db08c599191c0688068b0347c1ffe3b89435303dbd164ec22a1ffe0d4b1da903c990b428fff07b7a2c9c6f9207885dbe28a480c1c16b20b428fff07b7a2c9c6f962bfe08028deb50e8a1aa8083c0d8b1db4882a86c38379dce7c10050dcc92c04353010a9097c10a84c3c6fa8725686204df6a36ed1aae06c6739f0ad60200a6fa475fc86a61d993afd9ce78ed7852d213680a823ae207ff83de976743b5060310d4b06bba51c852d23ffc76728fff1ada8f6f849f89470097c895e1e4d052c47ff8792c37d417f70df4890980c408f26502103038148e095e13f50ad6766f377404df0eeb9d8f0239d11cc84015d89a1030109e046404752ec990d4c06b106b50ebf90888a774048708b68475235dc0dcc048253bb8243824d09fc0088906b8435d235d90d4c06aa06ab81b981b7406f613bb8b81dc95c100511d4bafd435301ac40d7008e744732ebf91b9c8dcf43742353c0d520d5706b7835e81aac082a528e01071d73c9ddcde9c100511d48d4b06b7035dc0dcc0dee041529ddc7256ad470838090980c409bed436e236e90d5206aa06b301ae811cc84694247044498ba81468127e5e364fa2a777437324e449124100514b485a246430e9a10a880a8f02a401c281c2e0728039501d440f2c0f2f03d503d581eb40f5b03d881ec8103c041005af016c474d204e202b63ab88abd88ea8653033ac9734296914ec0a7b08f0a81981af6958843ed0a5a5d5181d991766051274e30a5a4623229d814f611e15033035dd1af686204310a1a981aae0dda06f902f9d387c2f9a14b48bb21d3ea141014fe050e0513014401e368e7e4783aea550b04058974ef052c42ab21b710d520d66037702f9d0bc23a8303b8a13700a34093f1bba25015111c8c87421b211e82f308fec1e9e85841082850151eece9e81cfc858c5b912dc85d3a016081e9ea105108eb93982c4adc8843d0446826e37748fdeab6f51b6c86dc435301aa41aee17c120470ad70f4d0a5a42d12311974028bb705df02efc0bc00c5b0317038980e280731073301d641e7607ac03e003e5816b63a2f4282029f80a7805120287028980a200ed643c923a1d1e1eba11029622ec80be08ddb46a788e101dd484dc15b421468280a8c874323253b90c880c8e0298084150cd006720679033380d3c046c62f70bb21d08216087454058c1d0f295402f8237690ddc8ddf435301aa41aae0d4b06bb836280d683a1102c4815b049ce07bc47b723ba9423a21051a9f0b57972722d581dad0ad71edd295402f8237690ddc8ddf435301aa41aae0d4b06bb81b700d6804014be0815b125f42969188c8bb21cb8a2c6c18bc0e1f038881cb81cbe0756079b81ea40f820f8b03e30313c0c5439cd03a1228980b1812450200a29690b44856c049786fa80c409c884373237390d4c0d4f035881ae01b6c06d90223223990ab2884f05cb816005554352d1aac86a606ab81ba107e41311615e261e14b484e202b602c2c0802852c452d21689731a0ade1cca087d073320f765b8c01da536c4399b4283014200f208786498d259103b5c0d87436221b1917cc8be743530353c1aae0d8e036c0375c0d920dab0375036ec73000b6b45e7217b00b94094f051f02638155eab30099d15e4106f8f6b8296216247310076942852b7a852d214100a20078642290237972fe8476730c398803b4a501572fe841614b4851268b9058907bb2e5fc420a211d1a9f0f6b85e5abf6856b8f6b823a214b10a60132e459b034e91a7e864403250329c6cdc065a0ecc88db852d21689188cb91542fa02fbc0bf00c5a071701c601cd60736075d81e880f600f8a03e5016b8189c392402b60e4ac1d16a94e1c9b030ed0c3c85890282029fc0a24050e028801ef91db4879443c5222fc08a43947446da7494a02c14b14826132e127ca1370136e0776477f2e4ec18768dea4354903782c48dc603df414b10a1414053b670de7437a237a90d4c0d4f03548352c1aee06ea06b301bb9c8b42969144c058c0aff2379d0d4c0d775a8f0582061da379d0de88dea43530353c0d520d4b06bb81ba81acc06ee02b60a53924cc100108e8b4711c7c21024081404480224822580e600e6a039622c19c83c2b5c72b43959164e05a1506fa345d0d188644064581a280d1c0d0f02bf22bed15d685c671bd0400423a2e375101e040802190219808680712038b0e3b070dce3a02d0c16850e188b27056b8837d1a2e868c43220322c1a0c068e067f82b3960fa2afe152c16b208e886225c4c21638163e0710072f03aac0f3807a803dd2e3404f9c1d0614b485841c56ae2c40ed085120270815b01ed48400452d2e2b036c838990f2f2852942f08d1743462346914f60644064583238190e0d06067f8325c6a0035141a3c885e8a02a321d0c8838ac64f338ab456b8f6a8296229693cbc8d1a4647032a841fe0f1f42870e27c0ed0850a3be70a5a4270877cd0a5885080785a15b1637c11d10a588a5a43112e125144e05140515014581c1e072603a703cac1e7407a103cd24f98709484e202b601e6115ae38761c3d0837d3be6853402840887d58de1e0614b48a7f02890cdd83b24296970e0851203b22501561aa321e0800852c42d0a9f35162e20df468ba1a311a348644064583238190e066c0334833fc280a07644db206d8869ca12c3476fa1a981aee0dee0be08d3906bf4b5000777a10d8136c09a644d521329108c0b8b3f0327ce1cf5040042d0ae0090932049a037f038ec1d3c0758075d02d2c0b5007545c13ae0e04f9c1ce2119449120a588a5a47ff816100a1404e202b603a9915ae213119e482e78097c84dc04db81d213b181d2a7046296a08e888f7445d9ed887472144809c204744753215b04f9c31994db201ce10b040b170db104b0d69ca0ad7059381a980e90a1d8106fa35dc1bdc068c4be08322c6bf4b4e4065b810d80e94a31b089935f69b688de446ffc879e6b6d37d316860d1dc6b6237f5471783a290ed8858c6b7b052c5bf0a1368633427ce0739aad890ad81b64058b86d882586b4e5035301ce91aee0dee04db05f0469c839da633427ce052d21d010e7c0e7f4739a884809c2056c0db206d8869ca2d2d0e7535b11ad922c18633412451be629f3871bc15b1bde41540452416b2080288ea53c089fa011ceb08a57a0a1158115e06a60415235dc08c8120a4c66073e0296298cc164e0e8a073facfb915ae20df44c78d930420a1e6119e48c69043b02131068ba1a311a3486440645832381996066c068301a281a740c9b0328032dc19fe0696035082628265c1d8c073b226dc45da852e0298b12c82962296908d4377342c101610443c13a707a701c381ef60f3615eb214280ad807b442710712d14fe050e028803c791e14b35d127ca1370136e0ee648248ef684c7abd2852d2dd890e100e4e079701e781e8c0f36508c8dc6009c4056c0765214486d7015e4106f879982d0a18896eb68bea05f5817d86b8c3dee0ad804004296216850c44b74442d48177017740bbb07bba1ed941be8ad7068ba57910c880a6b0643849d924a68551054b88178296229696e583716439483969423237180271038fd0a24372e429a014b80a62050602840b34c1c8c872058900253c2624579041be395e14b485a2470b01c3952a221191b8c01c010a2420084358a35990d689f29435301aa41aae06e606c50377c95a414b10a14b7aa080085a15b8122a280a8c0a8e05a503d391e96a0df456b81a3163480aea464582bad19fe06960229079e855f414b155ae8504029a029ac0a5c05310285014180a1012451b6f83b3d6db48d17434623b390c880c8b056b8321c195c0cbb0665819b00d1c0d3a065b819a40d42307b04c501d8562581d8c0ec51b64162c86d8869ca2c411dbd20df1d9d211902cf2345d1a34864406470321c195c8e9611d48c465af4a2b586bd8846a1b3d228b80a300708072703cb80f3c0f46079b216106d7e36771d950a5a44bb0144809c21b621b5c02c9db5ac14b10a0c050858dd040042962da846d088644069d0d9d9265c059e468d23238192e0caa046da20b808a4085e5637221180a489fca080084744211022fc117608d616372da390c880c870657034e8102e88f74997010580b3ca4484c0c068c8200211d1192c0cb6068b821790b3c841609972912099f41005194e3644446da108011360452041521e09095487de6cc23660456b8e578593b624823a232b81a7408f749970227c0b3c951011b70400468b8d9110b3c842109e2a7f3844f88db82002108811ac0af6040ba1060575c2b5c70d4296915bc22121b26a14100a24050e02880892455a8ab81422902b5c69a48c8743220329c11b688bf0f1d364655a9064e464f2191019160d17069db61d856b82c9db2041001192c0ca71a43085e852d213880f6c0f4b03dc0d89510f43624076726d8836c834e50961a1a981aee17c1022321ac91acc86b44f94a353c0d520d5706bf836281bbe80aa6c3894054643a19190c880c8e068b81a78265c167a08e8852c476726d8836c834e50961a1dc90d4c0d7706f705f0469c8077a5afd210d86bec059e429804cb91a748d3b469fa19101916064a0653832d80cbc065a111b8d33911ee88d62813088e50a527ca53b5cb0fe08e88d1743462191019160cae065b888dc11ee88bb6a3135b1056b89f3873fc100114b485a15ae822a28151605460547038580e520f2e07ab83d7c1e9cb5d8039f2289892ac1610164e31a407a5a837d15d68d17446b227982d0a18896b768bea05f5817d81e8c0f7b5adf216100f70a0df468ba1a310c880c8b0f3b2343cf3749f387454296909c2c32a69c4b5881ad88d6c96b6aa7ce1d0d0b06108287985ad849f383a04d37c73dc10010a58b1a405938763943b00d174346234691a3686440645832380c940cbb0665819b01a0c068a0695834bc1a7406a4065b819a419fe0d2a034b0325c19ec132e1ac5ac55d6b1409b71a828d31040bc8394200414b109b8c55e08d40ade1109049140ad80a5a5a7c08414423a14051abca14486a7c0e5a079b35789a9f0ecf9abb2d4f83874d4f81d9e9b640db104b0d69ca06a60773235dc1bdc17c11a7203bd96ac205a0468ba1a310c880c8b0657032dda8dc14b10c7c132e469d21910196c0d17118db1978200211d12c4685a046470345d0d18868803220322c195c0ccb0336033fc1a54098a1a828205d0842042204230d50411b6889f6a35052c429a014b84d3410010a5886224593876396348210a10ec0345d0d18864406458332c1a0c068a0695834e8196e0669067f834a80d42351d1a828205d0842084702110d1f10ad293fc5a8c217a9857410016a24b4926a1f08f74595011d10a5888f745259ed8820021059a2ec262c698834c2102f0400423a214b1136c2ef7420b010e0102e88f7452595cd8200216850c448fff020b34818200221e808420446440ba7ca5082c041862b1040042d0a18890bb80bba05dd83ddd164e1d8e468ba1a310c880c8b06438341819fe056842b0a1085a3c4c4809abc429d269ac50a0ad8079969bb089f424d0a5a45132d08856f0491414b487b61a6b87f6473fc2969161621051a6921449a68c501476746d881c340e57696d04744296229ac265c88db469d222ec0c8808f7465b2237820021085a3e4100108e8852c420b020b8105e2237047ba22ec11b68534029884ca8200210050b4285a243db084140f689b6409a404b0d3cc2348502d021a981a2e8d77032205f0461a68a9f042381540102e85ac4415816d810548b6b514821b110d8c8d4f06ab836ac1b760a9e155f0400423a2108410fc0817447ba105911bc10010842087f440ba22ec105c236e265c8d3a43220345c59dc20b80830056242bc22dcc953c10010b42884762c90847159d0416102f0a5a471fa13841c7e8e3742c630e3852d22bcc0b1233f24513838380e100e4b072703a781e5c079c03cf03d186836b4331a260d1381d9484e168410418157f05a25876872dc683084c4437a237ad2a0e0d4f0355035fc1b742d6242e0055a83cca2b5da12429690a0805120287028980a200eca43c6239ed0f0494054643a323d0c8806480653834381a16134b05858114811b68576445d02ff8a80c14b114b484da1a1103b2909b809b703b821de10ad8202903cca2b5c68488a7f40332a3f19350e7b852d214480ad834041876872dc61f6d06214b4b41645132a3f970925448e44429691cf6b3fe07652144809c2340d1a020c1a43b8414b16808077044db01de10ad82e125876872dd886415b05c24b0ed0e5b81a980dcc4d5e0a58850a19fd229b95ecc296962ce89bf02b601e65161615e4177c9888852d2c74912ec04e267d5073e039c03a281d0cc61e0800852c42d0acf190932049a037f038ec0e9c0eab03ac03ae8169605a819db81ce10a1433c70296229691ffe056c13e6a29fc1616213119e482e78097c89b7026e01d2920921d220d249e7e1a4d0ad71d4d040042d0acebd15140a8e070b01ca41e5607a807ab83d7c676e073e47a5a2b5d9db4958452d4296908d427cd428803c192a360452634b0400423a229694f9a8504053f81438144c051019cd2112008920478047901cc01cd40e36472b22b5c1616c72e0ad84126662c337619c003da8670a8ad6038601ee00f6c0e57070d039fd0f08b38a124a22cdcffe414b1136e04dc03bd241243b941ee00f6c0e7f43c222c2d0f94cdad0e828f0b4a8e0114811bc8caa46470346815ae797a0a588e0f03930887d0ad809b7026e03bbd20923b7e161621384003052c42d0a18896646335a45f502fb81d148789456b82c2c08a4200145339e718296214c0630a4cba66928ad702962168566968b4702d303a190f228b0b0c3581148400288de45371d2699a32c75037e48dd516160ad74343056c02962ccad0a600a67053704cb956c01d364a7706b701a748d3b469f22c2c444206440645819200e78b187466d0333c36e0904904c50738873b414b140e8073c471b8c61d6440904904db8e768200211d108640434038901c581bee8e07470522b5c161604520eb7b2f88200211d10a58b2e042190219c086808f3023d01c480e2c0df74703a38290e188b0b022902b5c65f0863e0533829b8265c8d3a4322019a019fc069411eaa24fc265414b10b42862242d0258241a2e868c43220322c0d080d3a0352033fc1a1e134b02b0a8a480aec863102d62312d149405e8060d1aba996003da80f3007b803db01e1108e88e7f43c72216c280a8b0b02290321d0c8c8644064703268194e0cb60334019c819e40658066701a7811b6932e18bd822e810e6244811ef0ad70296216850c44b27e194e8c9e117740bbb02ef016981d0c8f0e43c8a2168280a8c8746452191019160ca7068b8327819b40cfa068382c2c08a408db42d02154811740a6e0567a798c43fc11d10c4485140515028ac0f420e7a43c0a3c5d280a856c0643a32290c880c8b0585811486210867206758152809d484e842ad22fcc12ee0dba44fb21aa8181c0deb187707414a02a321d0c88151c068b9e5e82d0a188964d68bea02fb03a290f1294054643a2c2c08a4064406870576993425015161684160a5886fc11baa1cf11c6e056c192ea26dc09b80e764824873a823a214b16440863e02980299c265c94ee069d234ed0d3c8d3e469fa191019160c8e032401928192c0cb60334033f80d28065e066d0347c199e065a191981ce913141049073b22578134c89a7443f010f8159408f74217221b91eac100108e8893f18eb023dd6452886f040ba1084084450260b42904c426522f18131685ac44af021f80bd226ae0a5886225908a146863e405a04ef8a345d0d188a4a03220322c1a7406a118cb0c4b829621ce920920e7644af0291c63fc0b3e5901a191019e40538451b828d91e7c332c0cd8140844c502b2cf31c11d11a2e8d1b4322019280ca40cae0a04233d862f2848a021f08c68296218890a3431e3468ba1a311a3686440645819281a7406a1067b0c65862d4c57e08e88b3e42cb0c7690c880cae069d023dd087050ce196c06a018cb08f3d087008a7121722204275222142750a5a58e48c6601c7c076c076581da18e3c847446dc192833a4296963303a3a0ec8076a18e1a14113e6c2969633c31be18c4a13847674491415ae0a5a58ce02969633e846a18cd8100114b48e3f0af109f35420a211d18caa14401d8cb10a022904d2c11b68422040ba2a5c15d68d0e4687a19101916068c43f12d0c63330a5a58cc0dff8380214498ccc9f3837e415b0e25c14493e6c8f3c59dc2ff8fdccc64445940e734af1213a852d21438144c0510168623b1d2bc423dd1d8d056c15ef8ece82962c59439d410011a74869e5275a1910191c089e0653832d80c8c82160a5884dc62eb047442962c581480a95de0a588622428d0c57d127e316004eba292813160c4b43189e6485250c4b82962283d2b04af483b841a78f3dc13715e9410880ad28aff45c5162c8a0e852c82962283cf65c35980ddc088e45f3a10d80bc2158a0800852c42d0a18891ffe30ac4210810b9082c082e0417810600ac48578431882dcc0c0085e4428d01329546e262e080292aa4262280e512d60dcf441521aa4107404aa037c087290cac100508e888ea441588388105488f74220812242062221e0b4286225893a17a80bd2c2320800847444d3a26a91094087e14df081786c3a36290d4c06a90373135e8371237191b8e86e443530353c0d5206aa0373035fc0ddc0d8b61e5042110ff0d17186b85a0835301b9901cc1a114206342a190e86464647a1910191c0648067f034381a2e069e0685854fc61e0542e1bce86f446f521a981a9e06a90373035fc0ddc1d9310020be789a581e0508a42bae1b0e8d8a46c5a1a980d5206aa037301bb81bd679b661c0296a11d4847e047f30c78a4c02a1d27fac36e0c42a37e11cf0d8a06f504aa9615e1312265c8d3a43220345d06fc33ec1a0c0ab602b322b39179e087a05f325fc022348be42554b0bc09890e3749d928be40d708d764955213110d4c0d57037301bd9857c100545f630af46f3a1bd90d4c0d5706a5835dc1aec11e10473ab85c473480cc2d14312d14768386080085a143112c270102e882e054b810580af08562431882dcc189685ac42f4015402b4c10010a5885a14311210880aa20846057fa15a51714162c431b03079148e0a0b141514088625a83842d6416850d700de704732239d0c428620445b8226c17e60c0e02bc22bfd152c05500b590400423a22c9c58e2098b1839210e010de2a9b11ef05a14311213312aa40bc60625a16b10bd0060c425d0fff179f22b5860c6305f42b607c987ff8524c1db685da0f9d0fff182b815b01f36075c07c3b0558255025ac41543ffc0ad83d7a0a588a5a47ff8c07518f4054002a102a180ad80e2b039a01e800f9c8ed74f84a37b90df086a6035481ae01b0e06a806e7880e4440804c444c3a3bed0f10893e0ec8814681e4c8a470505053b80a708cf24679a33d90c880c8b032501a381a740669068d8ac511ede858217b48bd690e8884380473222dd0f7c3ffc5e80b01942b607a0980a229691ffe04e202700ed78475214b114b48fff02b6038ac0e680ed742890bf990b04058902c603de90e88a11902d025f1440e88506068ba1a310a5c0531028403c990c880c8b03c4232b8196e0f6f563883bed0a50096a04c3a361d1b1486a60354835dc2f468da70be081108f6943ffc5e9e0f6f508e884145ee605a0468ba1a310c880c8b0657032dc0a588fff17de81d112bb6852e0298814200f10afcd17a38bd29102410051ffe06e64374257502fc886a606ab83de909540d8706ab0b1c41054898744b58efb8296229691ffe27d1049783de95f000788428d0bea83be2ac71050503bed1e4c852804b50be654242261e08028fff05230be141df6af99437321ba12c3e92c043530355c08180d5a03588361c1aac87360b44af9402622261d461255e211d48a5a46c3a36291b16a310435301aa40d540dee06d3837ac150e91dc0487a1a5823a214b1546e8a4b021c08f78200a23a94fd0277417a0a239d5e8e045604578881110548d8742321b34829623ffc14ce0a6b0997234e90c880d171035076397a64100108e8852c429c233c919e686440645832b80d1c0d3a03348bd690870086f2b9305a14311213291334947945e302f1c09a405ac4625a306909743ffc16160b0603a229f447bd4361d1b1686a65cf50d4b435421a980d520de7037c1bd793c088e687ff815b03e7429691ffe2e9e03b003d9c1f1e071a076da1f391e9407cc073783e7c0bb404e11793214100a801480050f01d1926fc0f16577ca40b82962baf836c42ef542c106d901ee6a2730961a1a981aee0dee0be08bbe40b408d1743462191019160669178003c594290851a021b0bc0d0d520d8a0262280e4127c0eff44cd2a5ed0bc27ca61acc06ee14bda2329102276b81b1490a7035483bfd1acca5ee0a588a6b504505a048db947982d12bba90dcc86a606bf0361c1b6c0dda026222f9d0b7cb58a0b449b620961a1a981aee2ec1176e288113b5c06c645f3a2f991aae0dbb38650f16576b81d1942401ffc481711e102d1258f02d18aecd05f3213110b9406c64b4105598200a16892c7821484b4622f9910740b5a05cb0256d130e94ef1aff137e4e6182c187bf414b114b48c7a05430403d1bdc86f8435301aa41b0e06a806e78764c1e2c84c444c3a80e40a341d91077fa3ca914140a470a77014e10cf48c8e06550ba7d0b0417f726fd1b8b3d0b0a5a47ff8524c5c060f9b071581cd00eb807a007af03e1c0f920ed742890b9f118f40542054307c251bdc86f8435301aa41b0e06a806e78ba010b04058c170f074487ff85fdc0e888b0b5c3d0a5a42702e7989c7a7ef8200a16891ffe0f6f572d81d110b181e4b0df48b8490d4c0d7716a3847840c4286204df6a36dd1b748dbb46a781aa81aae0d7f035d01b1811ce84c4420f02dfc4adc2c2c0a58ae5542980299c14d670ae080285a247ff8b9301ef48589110a06d905614b84a0a5885a247ff86d905c8004c444c3ab7a90a10050603c42b810793414b114b48fff06c3a36290d4c06a906bb835981b4e0ad70be088474420a05a042232223941fe1db3468ba1a3110f404360793214200c880c8b0a3c81e21196e0efb511b814a043d22a1e0a588fff02622261d440820390ec8ae16821512b683c423c99433e21061df7040146c3836d837a684c444c3a15690ab286e8441f8215c98646fb431041311130e895643e10401452d21689190c2dd9424e024e8093c0eb605af83a3d09c20512026121b111b148d8b46a781aa40d540d9b037501bb81bd62de917cf15e43167052c462323a9d179c8c6a06338188509e0058202c4816300e988eaa4739214204232b56a08028a5a42d12b5fd1c2e072a079783d581eb607b2040f0104016bc05b103b3213840a24b6f6188c855646db21b711b7486a6035481aa81bdc06ee06f59c428fdea36d91b6e86dc46dd236ed0d4c0d4f035481aa81aae0d6e06bb81b080d9c06f206f7035ac1afe0d9b06d381bb80d740deb036302f99255484c444adab66d0b1811e10473a2778aff431195b1c0c5f431d031dc29a08620430f2162413b409db0280a543c234423a914b48c46431301480180c1f414310a1624162e0c2e427f027f83e9c9d95150f0a5a42d1231195aae8bbe05df81c501ccc0b5b076b22f7d09c2051206ed2376d0ddc86a606a781aa41a960d7f06c501b7009888f6e56b1216301d0ead585abd040142aca156938a07cda0b040589109c01ef13b7415e4551d21fc0a590a5a42d1231195a8c8bef02fc018b018b40718039b016b8189c0eda42708144849487d0623c298fa11d4ad0016860b5050900b41e14b484e21684829695a1cad35472f81d090b18092f0a4c06fa8e444712d36c4058202c4816301c6e0740473fa2c9c3b1c8ad7068ba1a31420a21d803220322c36c80d3a065b84b0d265c06a606bb85f04588208ea4296239dd4290a178428d010d809102a370241285f81cec8442088d07690fed0e73852d228980a2439ce1cf6858c547f08ea452d223fc0df8870042c601384e25c23a90a588a5a42350afb10a080a6b0297014c40a100506160c0b34c596888ff0380213841c348ad70e25a16080b12210502d021c391a2e868c4593880210c880c8b10ec01ac50d688ccb065b819800cd206a606ab8b1c40dcc0ddf04c58b1e47034100511d48a5a42260226808fc0e3f43922138444420e57452d22b5c420a05a0468ba1a310c880c8b0e25a32b8196e0589072d2b1c40e42852804b50261d2ac027fe2ac0140a14b484e205858b1c01d940ec74ae2a712d0b12181b452d23b39164e0ad70ec7287602f8a1623468ba1a31191c064406458198419960cb703348b1c41316076242940b22017ce8be6563ca17842b3c8dcf426621a980d5204360358835e8fcb429691bb48dde46efa1a980d540d5706bb81b500d6817c1044722a1d086c223743d30be74853a17842bf284cc44cb216d810de129a587c11d258dcb16e36c4b10611d48c464517028bc0a30078243c62168936c416440ed704b0d17ce86a603670539c16d68b7a02df17e995efa162436c42c2d423a223a95882078455c086d90164e1d8e4961a852942f0a1d8034621a98086c04880645835dc09048cb70244888dc47bc76b817ceac3b17cd2a37421c0aa6047bc311936c822044961a362d0d4c06aa06eb837b81bd621de062fa87b018ce7d061e3c8f0a43da259103b5c131a456b84b0d3e428be646c5216810d4c159e03548345d1aee0ef646b3019102f82a5ee14b48c46462f01c441cbe0c4f031501da50f0c879042708b01d0b120c2a0e5b8188128f637ae36c4131a4b22076b81b0e86c4436327c8517cc86a606a78355c0db00dd70375036ec179c8401452d2168916b40b7b0557a2aa917b688570214a11b95be0296957b02bd915ed0138814b4abde15ef89f351d9c851011a90ec695eb8a5a82c485790316618880f69058257ad0b0b57790b0b57a7051238970a5a53e6a1448af14aef452d423a90a588a5a47ff825d8551a2bba424081d401e5e0f3e03d023d1c1e948e7b4643014281764056c05858aef109c4a08a2bc818880f33052c47ff8aeb118f42bb103a2214281ffe24301edf0a5a464301d192b3e227340e9052c47ff8ae540ec00f6707c781f390e8c87cc07cf8567c572c8530053384cb90d3c8c8e0d87a2e68248a056c09bf221089bf2278852d2ae010a0805100287014b15718237555c4873c95c202c2c570286860a34093f11150ad804ba639fe0a58851a15b024f9856b878482962ade50e84850a0585884e048603dae0a58ab71471ba1428444221380af20622072bc3ffc55bc2b5f55b602c2c3a24ada456ca8b0b1d0f0b0b1d17052c428d0ad81271c2ec856c20b0b073f27cd85858e72849fa5ff87ff8ad5c0e888e72073f03a2c1d0e0bb24f9b052c42850ad490a600a672bdb05a2462323ffc49c22ae01597a2d98177c0bbf03e4a2d6c1e1e8bb202b60100517be8dda46eda1bb91bbe86a606a781aa41aae0d7706d581b701bd406b411ed8a5502f82088e42ad220ec54f429691ffe2b0207cd81d701ebc07885589a2e684eee9b0f43732373d191c06a60354819e00cf40d1a06d3035e80df017c10c3586c601df689ba3d890ad62a172b11456b20748200a168955baa2140aea0816d1bce86a606a5815650ab48aa70553020a90a9c2dae0b448c46557aa16d016d40bef02fc016b8189c294e061f215b0176492920ad82a9305d90abbc0e980f073c892aeb0f22281d115ae3a9e08028a5a42d122a3c0a900f4f42ab2138847f68dba46031fea8af20622070d4160956dc3ffc55263dea0a58aad34285016244274a138154982b5c3da414b10b42862242c481d011cfe8b270ec722b5c43b00d174346234693cc2213110828191019160c8e0327032ec19960d060345034e80d480c9b0328032dc0cd20cff068781a580d420d26099708bb50a5c05311550a83550870144c151b8312d131604ca4250816b10c1859ea08008474447baaa6013162a9a152008178250021bc26541001546ea1ef44378118440bc77ccc59c2969150e85004aaf8da69192859e8200a16891ffe046a13b28a58854d8849c049d012781bfc071e03a803abc1d6c075c475f0207c0e98876054b0814b10b180bb2149d2282c1d368a5a449781388511628ed14852924852d21689188c8fff14deaa9750b68062c062d01c600e6c0f9b46430163017649f821ffe2a42071581cd00f400f5e07c381f240f10aa5242c627af829623ffc0b18278113e62282c1e4ca77413bb89fa011ce88e6422b022bc08cc08ca3f7f0a5a46432a38843da7f3847523119145c0a2f0384039381e7c9bc20ad8a8c6080084744a3ca21f8087c136c11ef2a030200a14b114b485a2492287b9854208a8f02a40385c0e540f2f07ab03c1d1de68bb202c6024bc52748556450581b711e3686a90294035981b4e28ed022322a1d08840a3f529708ea4296231191764058c149d2282c53b826364517028bc0e100e4e4ddf08ea46232134053ee8a2e051781c201c9c0f2f079f02ec80b189bbe3dcc0bb253d90446442790c48200a23a914b4886a04358a544125e222e08028a5a42d12163053c08a8f02a40385c0820092f027107f502ab414b152748a0b13e7229690e220e5f03c321e41125e040142d121630538886a6035c0379c0c408621430a0181016d686e846ab8355811cc88e7423318b482d121b984c7c06204310a1851035c838847bc14b11ffe0f6707c781c681e2c87ce47a501f301cde0f9f149d229ac0a5c0a0b079522969125e04e202b6058f0450c11b407b9a89cc533c05a042c109dd0205c1cc327d90474468ba1a310c880c8b0657032dc52ee102e085382f991dfea97b4358a35991ace86a6035481aa81aee0d97036701b481bae0d73036a0a5fc11be889b088ba8355091423a9116e08ca097aa1ef844721119086c087a28f30401447521b991b9e86e8435301aa41aae06b1035c035e81aac088e4223241a0086c087a0415251e4087421a21dff148314b50a5a47ff81d71190c1d8211967efe15ac16821b348d9b43530353c1a960d7706b91529852d23ffc09c41f2614b48fff02710e2b852d23ffc09c43e6e080288ea4241235dd1af48d7b435301aa41aae0de706e7837c80c429bd742760276c0820a49208028a5a42d129f315100849c049d024ec093c0dfe038f01d401d5e0eb6075f010380e988760450f832181764058c51cf0a5a46232a4391aee86bc46bda1a981a9e0d57035c036981bce0d6f06f902a1d0c4086214aa60317d09dc0c260234847184752296909048a3f52010a5a44650a4050d9c86a6035c036981bce28e908e308ca13ff08ea46232120908ac09df46cd2366d0d4c0d4f06b7037b81ae406f40aa6011c50c4086214234a3018a6ac29690a400c06103315fe8543a13b8310c2969125e04e202b60a29051b028d9546aa23a9123e091e022322399292a359a519ca35614b48456051f9fb68475212091aee86a606ad01ac40878223a0a588489145a03a6d51888a47074b21108088c9790135f052c54592147035b805384d73233c919e6864406458332c19bc0cea0347019a4138ca2161194156a11cd047442962311911ee8cae4322033c80a70851909c6281983ee20c6b0f7386218296214c014ce132e4d6e034e91a76869e469f2191019160c8e0324019a01a2e0ceb066f8347c361e8ccf04e30a2141d36a88b14438ea7852d229c83dea84563f6d27f4106f8eaa8f0d86ccc305c898b3bb10b061d5508ea452d2a1891c2e072a079783d581ece8f07451302ec80b18092f0271015b03f7a8db6436e236e90d4c06a90355035dc1acc06ba02232239d11cc848e20c904fc1e370a5a540f83e3c0e340f1647a501f301cde0f9f050f82969125e04e202b608a185090858202c503df950948b9a0d87a32381a34770e4c3228414c3127740817098644c309cc307bf24fb0164e210510988798443b02822059fa588d1a2e868c464701910191606510344034581a4c0d2e03270341819360cb7067fa2ed8296218890a709a62451d021f82812943a1897052c42980299d10842969144c0c861401a1c441cbe07c203e301e191764058c1402024bc09c4056c0df50188539108604037321a980d620daa06db022390ab49070153d04593fe108ea53fea23fc0e28071805d927ce8475231194fda8a2e0517839381e7c0f4705d926f1861526778230891a866f033a8138c13ea0dcc0dee37af0bb202c609f844f9c87364fc106b846bb21a981aae06e606f701bd8debc15b12bac100511d485a2462322fbc0f1495fe46f3a1bd90d4c0d5706a5835dc1aec11e14ed30a5a516521505102c15b131b415b0f22429691ffe0f9b071581cd00eb807a007af03e1c0f92078843e7214400b1827af13c089e85265c8d3a434f21910191c0d170d87a2e68440a0f7a4583076387b7c100511d48a5a454307c251bdc86f846f921a980d520d57035c01aa01af69da64f02279e53ba277787ff8792d440a0ad607bd22c182f8a162342d0232381a2e868c4328819900d100d16068f834981a5c0644064581938195c0d06064d832dc19fe0f6f4593a2ed852d229d814f6054108f0a587c40cc0d7b53bb85620debc1689174c0bae16d70401447521b991b9e86e8435301aa41aae06b806bd0355811cc88e7422b022bc963414b114b485a2431123ffc141e051a049f89c8117341b0f426023238198e9adc434f0322c0a600ce6139383e6c1c56073403ae01e801ebc0f8703e481f39144c058c05d302eb816d686e646e7a1ba10d4c06a906ab81ae01af40d5608f08239d4a38089b07932275d14940bfe189706b146b321a980d520d4b41bb0401447522969112e044c039b26549392a2ec83b042ec81ece0f8f038d03d292af429691ffe270243888397c1d5e0f5607c3a3e3d190c0a261115097fc0b18056c049786fa84c62862146632331d35b88bf303220322c4cfa8cae0665834e80cd2808e11d48a5a462323ffc4dd08a2e051781c201c9c0750079783cf80f408f4707a523218144c058c02b602969125e04e20df502a1d391095121b4d0a5a47ff89ad41f360e2b039a01d701ebc07c903e722898445425ff02c609b244da2092f0bfb86fa837d2242607932974c7b7c2b5814b48fff0497888144c628f7a45832131852d23ffc150c1f0946f721be11be497f7435301aa41aae0ad6035c01aa01af6152907bd22c184c6294d42c4705a25356a2d9816ce071403e6215b00b1895d608028a5a42d1299d84caa881f02d901d81190c0a261115097fc0b18056c049789a341d36a67d45f9857f91bce8deb437b21a980d540d57036c036e81aec055944732233c555411d10a5886225318a3319198e9adc43220322c0a480a4a0657034e819cc08f74f578c4b901625380191c17a002602989cc1749389024c100514b485a24547815200f640f674643028980ad80a5a4623288a84bfe058c02ab236d90db88dba435301aa40d540dee0377037ac0c42a6560779a26ec17ce8be64633952a8a62263282b62651872d224bc46f811c614b485a24623298f517de05f802d7031381f3e8c860f3c21bd11bd48d4f035481ba80ddc04e205e70be782c61bea852d298e94c6e39be14b4a634438d2321814b484e23fb526224c2925ec14b526210200225ed2f4004c04c1722ffc4c4e8c8e067386ed5016414b1199c066a033d08ca429c4491530cc14b10c448cc64d6e253810c88052605ff151d856b82969125e22860fed0f73852d288a84bfe04e2052d21685125e22860fed097ad1ee6858212e9884c40b4097a0026023469305c8c8e05b7a02c8296214c0265c9adc069d21a791a7c97a0026021910191c06480c17219a00ce40cdf0667856ad3764271e190c7f6a0a58a5ae428d024fc44541245052d27f68125e0f7352e983ca91436163c08da06fa417ce8be6485381784210e8eff493427f01008c14b10c4494c412e223319198e9adc43220322c14940ccb069d019a4131621251897040042962168540f2897b4bd0012c4305c881745b7021bc133486684334a19a90c880c8b06470337819e60ce70ad78538829622969248a1fda0777224bc20920eff52bb2286c1e548a4704af0965840f2897b44a3060b94b1c8c8a4a772322c09cc0ceb3c37047442962331935b88644051b032b8226450220800847442962168540f2897b44a301288305c881742e102e1c087c10554a0424ff119b4864402cb0322c19e40caf029c228d847bc46d0bf7429690b448c4645df02efc1ccc07cc46430289817be8dda437721a980d520d7708f097f4852d21500150c17f7201f0a264595052c428d131085cd02ec84a88858205558955d46d63e7a46d60f9f073781f30205c86e646e7a1ba10d4c06a906ab81ac41af40d56127383bb944e6093f109884c092a128dac7cfc950146d639be4a7ca36b0f9905a14311240b90dcc8dcf437421a980d520d57035881ae01af40d56129122fa817d60e8a47cf230d923c2251c034ca34dd1e4e864403240321c19946dc246d60a5a43a3247844a3804e24a3108ea452d2286cb7f42b5c73fc11d10a5886224795215b049ce088e503ca3dcd1ddc843606632331d0a34093f101f253100c880c8b0525014902a8a0ccb069d019a4189688f744c59ae7852d22ec8144c47f60b428622527722fa80bec0b0b0229023790ca88c8b0687857692048938c161693961a74933a47dd0d7706b302969137c900e1ffe23521edf124549bf16060c41179d0db5a46f926ea910c3ccc29690b448c46525ca2d9816ce0bbe05df8316c0e280e6603e623218176405f046ed21bb91bbe86a603548355c1a960d77036e01ad00ad80f6e51a9210050b0417c10223222390ab2855a441d9b5d852d21689188ca49442da02da817de05f8031601c600e6c05ae062703e7d190c0bb202b6092950b0423521ee50c3b46f3a1bd11bd486a606a781aa41a960d770375035980ddc0be74be081119111ca400179d2491458588d487b5c2969491c8c8648170400423a2168548e68b9a058587a7c2f3a04c044bfa2518094405ac44b30205d190e8646432203238194e0658046f211b9113c09cf047ba2458ff4c902d489a8b0b11a90ea78296216850a34093f0bd007fa548cc04c05218982e823a214b1419ea09e0292023dd113c245104bda3319198e866446652191019160c8e03240337819cc067a065595b984f5813e009d095b211b5244a458588d4870d491151616911a0a588a36121723521caf244243d322c2d1a9490880a5885a1458587a7c2f3a1b6b11a901dc94858851a049f85e8409e81fe94260216b116de90be15ae81d24058a32946470cce823a214b10b42878e43b928d7503cc29690a1c06204de4062182b6081d114b48ad7058585790482885890e25a29fc0a1c104903c728da03bd44d202cf434e90d3c8d3f4322032380c940ca703231ff289bf089cd000c16191d3431190d940dee407f095e043f140c8be082239088c84014475221d810ee10971055040142d122a3c0a90054902b6015591b6c86dc435301aa4426e06ee17cd0400423a234ed0d3c8d3f4645832380c94065e03230196811ee88ba046d2502508a0087b102f211d10829b8b852d230280a2018860bc4319a182c1e1b0c3905a147ff8158526a82afe186e8b6f0c3904744311216589a1c16850c44a3a8061d22e180b588b6e11e18564c625c188918de06090ae38271c2aae217a365830ea0800889e046da5e580844217a0c622afa0b428622430401828189685fa0b5923724f142347d0d228c8e0325019600c928daa0b429f510c451e9f46d30caa46d5052c47ff81d11142e1f3a0b4485d402ec0b6b856b210582aca6d901b768d574723100f46f721be10d4c06a906c38373cec9c1b191024329d195686564bfea19100c90064a0347033280d381e2846790ad71edf040146bf81b24133e899e441d095a86bb2355c37b41ae140ae86a6037320478623237b82a267aae14b4851005130e77919da7d284694068e461d21910198c8d3e16146b660b0884323c508d2a0a588a4741070474434ca1a710c88064a0643832b80cac235108dd051a0bd0824fc3fd285ac44bda149013d6209e05b7879c847bc2b5d000c22e83fd023de0b4284c044bfa2ddc3f0e8b260b4286224bc607a7c0c388c3a45fd02fdc0b588b8e060785ddc625c191019bc271e459225fe0b4286224fa5030e90c38860a0304016b10bf40c4b469d21a791a7e8644064701928194e0646421b05a145b90776141bc25ee08e89db345950329d0ca886440645832b8196e08f7444fa0d58ac987a200ac484191155052c45fd88a4813ae8c37451b9f9586c3a362d0d4c06aa06bb81ae823c2239e080285a245bf8255c0b8015fe46f3a37ad0d4c06aa06a5836e8105488570ab10dcf497f149886c3a36291b1686a6035481aa80dcc0dee0377037ac23b815fc0be1047442d0a8a9145bc04c05156816b10aa00b8b05c7012c012cc0569457fa122843fc100108e8852c42d0a3ffc097805c405cf22dbc152c0b6e02bc21589120e0419040ba21c9115484b1028d202c907a0a5a82d0a30e941ac18720b428a9605b78aea8bb118da830401871080084744296216850c448fff0625a1820186e85fc05cfa15400b840aff42b4a607d0848048a0293087f854b011d10b42894604a382ddc16ec05784c6d85628200211d10b42897b44bfa2dc80b588b8702e102e180ad28aff421201228102e88f7454b87ad107142a5817fe15e209704aaa0c4485a0468ba191045088c4726170aeb457522fec455429690a8046d60c448d3a0c0ba1820625c13113b224aaa0c448c3a430e22fd8ab2c2fd8f6d44b5857dc89c81d7e0f660af20168115ae3dce080085a14d6ca2e6c0b9c2260424d05639198c8664466521910191c064806570346819561fd80b3d040042d0a60e515140a8b02a302a38446a225443220345c4492168208e88cae0683023dd0b2c224c02372892508ec11d109140ace456b8f4b82d0a1889190e86464324a1910191c064a034c81a780d221e28061d218710bf80bf63e7b05fc0b59052c444f9e96844f823793cde2bae214e3bfe107421ce130d040142d1220a929ca7cb60b7016b2190e8c8f4a77219100c900cc60339060550ce056be161638de16161bf20e0c88721d0c85841eef1e5b0ec90db646dd21a980d5406e606f584914e44436d92a244df216160b060e810ade0ee99d7f9105852c82962285906e41db11f3c8a162fb51e283ebd0ce64645869a858b20e3826226cf84c3c575040b68deb50e8a1aa8367c80b60a1005060787a4c683c9434e8a85c5f844efc3119161e476e0a588a6b4271045243b70bfb1875096f16d704744657044c8a7ac168917cc90a736850474447522969147e04824244823dd195c865a4322019290ed41689188c863a40db211d11bd0d17069f950b8657219690c88064a068b834fc265c2cfe1bd686aa06c584c485cb04ba8200a20a941e2261e080288ea452d231190dcc8dce46e7a1a981a9e06a903588361c0da00dda03780379c1abe06ec06bd0221d130e842810ce0404c435686260290831a8090485f042210bdb8475214894060047c02f8226b8443423a91aee17c442210482878703a5d09d414b10a1005060f0105a2462322d68172c05cc0f52a85e42f84100514b486e646e72373d0dd097e443530353c0d520d5703588361c1b4c0d5f06bd03558130e97c10443a2a1d085004d641d706b24f94a353c133606d13ffb0c670c3d040142d126d88258686a606af035dc1b2e06ce03690375c1bdc17c10272085750d5206c006c504d5c130e84c4441d0256d105485be021407ca42234100511d48a5a4623235981b4e06ee022322a1d17ce8be648538247c18ee124a444322f6d0850084f3d4112c34d9b86d88111c86b246b321ad13e528d4f03548355c1afe0d8a06ef84d5d00247f006c5457900b4095f00a590c464370837b82a56317e0a5884dc12f70cc64f3f066486c3898783112312d1656607e24b015a617f40bf73f2b0c4b431c125c821108db829622f1c1474265a091223de2a24361e0a5885082c19150913350ca74f3f0caa829417a3829409af8296214c014ce0a6b053704cb929dc0d3a469fa19100c940ca7032d011b941a6237a265c8d3a43220345cec741468fb9c321d0c8c864406470345c0d3c542e0a588506045f846e82d12361c1bce04c44310a188116fe475e136c3bfe40ae2050453da05f8200a23a9081804280443a122021e4100511d4882a441d0221d123e221a0860840210bf205740a1086e2a2905e202ff0c6685831d8e8268898b86b9952982d0a78a02b429fcf430e225fd16ee7bde0a5884383d2d0400423a26d04363223de0800852c5025a6b7029dc20b943220329c0ce40cf21052a14e108a0132e440ba34ed09620c8b04bda581119d609ce3c3704004296233a81a74132e0ff4a14e119e6867a46458323819cc0caa1052a114011ae08174258825ed139c13ea080088da422f0205d0944097b44f704e8820021685195c8caf432c2191019160c8e0653833180ce40ceb03230337c40f295af0c17260550b880b8602510205d08bc08da44e704fc846d25e58bd3425780a588b0b022907ff011bc9fe94653a28d80c887f960b4284c044bfa6dc1128c811a161657960a5894054585853b90a605f16162c54a617ae061e43020b6b82d0214b10a6057b6184c140214b48de746f521a980d520d7706d39618852d229d823c2961f274b05a24310a18810c08475e0d708d7643530355c0dcc0dee037b124089c082399119c1224091f12408d6e053b8db8430a8119e1406261c168a0c9284b2032501a442d6414b114160a0f0f011add18bf052c428d06b70d7342218443c28f8543c10050b4489874262212d812d64cca0c42862042e6135882d12361c0dd253c61b16261e19be0ce729b51d93400906b1435a21a981aae06e606ef903c823a214b10c4494c4029202928131608f74625a6b9c7b5c80491a968d5643530355c1bb406e8207910400803088e4223210d810f4104c4334219101a74132e28f304014475221a810d6222a0b4484c4497294e582d025f141a2e9f771a3512c4188d052c42980299c265c94ee069d234fd0c88064a065381968bc2c114040bc23a9188c859002c901e19181479a2271e18863ef614b2080088de4bd3846e823a232b819bc0cea047ba22e8280489c64bce87d4109cc25ee14b48a263c930474446f211b9113e4c3e0db88dba435481aa82188558a1a3e0d363f9717630b04878a061d41aa12be258d614b48a86053b029ec14fe17c14fb885fb06bd41aa46b34100523da23aa080285a2454781520557c14b114740bc718cd08e74d1409df8fd521a651a6e869c4322019200c940c87066501958f64429690b428c3a430e22fcc16ee0bfa0607013012ffa074c4f8b0237908dc8e9b444d822dc0a1817ff09e5155f1b3517c1111d05a1431121a381a747cf614b4853e0807a5fa84cf4347c3c506c3e14b48a770807a562826c41a390c8861ea2f6a14b23044195a11be89fb09e3040042d0a19181a3e081744a505ac829c253b819e4867a432203238195c0caa2f0b052c44db1f50852d237b91be486a606ab836981af617c1150f062246078312d1a74869e469fa1910191c064a065381918af3416850c448cae432c219690c880c8e032501a641a3e0d3f030e230e917ee7cfa0a588a473e630a5a429003018278c24bc46fc1a713e8e864a0cad1b41364b08ea452d22a1d0a028a3f21150a5a464302ecc30f42fe818968c0f0b59052c4507014240f28931a0f15083f12b71f214f9597e6899b89878305061c829c253b80cf49376371704014214098682d121748f8ec1ac50d6886a606ab8377c0dcc0dee0807816890be48be742e4017585b5c296914ee053e02a002a18c5bc7bf852d41889198c8cca4322019201a740d37061d218710c120c160625a17e8c43c29693d8c311a0b428622461d2187117f40bf7030483058d564323868fc29dc0a7c0540054305ef0445c3cac0f504982171c16b2180c13c211d48a5a4623229c80a52052a0241235dd1af686a606ab836681be404f046030c5f852d216891ffe0b66038a039980f9287cc464301388f49c534c2cf417844cd411d13da8188a08e88cae065d8246847bc165016544be6150e8a3f09050a5a454303218f4241b0812e462ea0a3414e2194e0cc604bfa7a1c2604190418fe317e0a588a5a462323ffc36301ae6077da3c990a500a87428c814800a708c5f4f56831ac527c11d10a588484051d828d8eea4229c17fc275e08e8848c0b3d08ea46bb8365c0d9c0482427217e786232317d0c0c06110c3d11e111bf06140a05068e468fa1a450c880c8e03250329c0cb006492f0b051c121706a60358888e852d21689188c8bbe05df8316c0c5c0e8742f9224bc144c58f2269814b23c901002171c25fe1f1e074647a501c681cde07cc07cf91b58322032381a740d1a2a17062243188600852d2289830f411d1195c068a0f3808f7844f072fc46f422ecd9fc491832a4227c2bb41885397018820e280e660b1e16408310a2bc90de88d4f0dc1093f2c0b052c45239b35868fa5825191c545608e8862242c70b3b823a21889144e05140515028ac1c1e0e4a039301d381e560f37079d03cec0f4207a23c87058c0df49be582c61c4b8237223791096041a102f12453897052c452d21e6109c41e24463d032180a800a860807a1e91142c05384679219e90c880c8e0347019901a6c15a14f140789d0b040586073d215b0bfbc4ffc2d0c168530c28b7718750a5a42b6077f90a081e054f0d01e91144c0b0b1cf51b8d0b43052c452d2168518fc0586029c239e919e48cf3433d2287c143606440645832380f028f17464381a3819cc06643c01052c4dd201e9118fc0ad73be315ab09c69b7082962779d0b041dee03d2216300b120e7a43cd214283b1c8d174eee0d1a8296214e12b2016820a588c7e050b014e119ec864a068d988882962712c0f488c7e050b014e119ec864a068d82b5c161416820c880c8e0643832a8ed9c1685094204c045b70996830005788ee103afc1f3c14ee0997234e91a7e864403250329c1a2e065a0aed81d190b140f7e4ec70f7382d0a16240b181da945ab83a291ef695e43b5f04744643a19190c880c8e065381960ece4100111bc846e422893398ec707b886ed21bb90d4c06a903731d94823a253b8265c8d3a469fa19100c940ca7068b819683b30873843aa2237908dc88bb044f88f78aed8763c3a0460104154121822d4362825549b3e098904014a4305a2873fa2b5c164e2cee209297c146bba35e91af686a603548355c1bb40dcf06f9102b82d0a2dbcddd4100108e88a5a4e6f229fc3ade1d614224011e00e600e6a073724cb9144c0d3a4bd28e36823a2296911e60712038b01c65265c8a260288034e91bee8e07432201148bd2411d114b486224eac228ac0e9c0f3a03d086e983d2429693aa88ebf42891cc2852d275110f3c0f4607a5253b8265c8a260287014401a748e7b43c621e090c880ca737170a5a42d0a73fc3a6c8b4702d303e5d1d0c850e0289014400f22876a4e948f0e852d216853a12850e028901440397c9d2442d202d381d14876c43c4a11482f3a08de4dbba535c653c6b7029dc132e469d234ed1a7c8d3f43220322c0c90064a0653819a019b40ccf032d06d702bb60e370739a39dd36e09bb204c501ce939c410491ced0f9e03a3253b8265c8d3a469fa19100c940ca7032d1b4e852d2289829008a1f050d81c681cde0f9e07cb83c591e549adc0a7704cb936e08d3a469da34f90c880c8b0324019a019b40ccf0dd9026281ddc9ce208248eff82d0a2578366a85c22c091cab038d01e900e320f4a0737839b81d7e0f9e07cb853b8265c8d3a469fa19100c940ca7068b819682bb607464df483dcd15ae0b3b459383df92a744e7e0eb00eba0d6e15998ad904ea83c023c9c0e788452099724d8446f472042d1416891a968d564c5921a981aae0dda06f381ba017cc86214e3f8620847521689188c9c4b4513828b8145e0518070701c201c960e4e074f01e781e8c0628062b04cb929dc0d3a469da1a791a7e86440645832380c940ca706758337c0cb415db073da71f8387005a24310a188137da86dc435481bb817cc8be742e495ce8200a16890dcc8dce437421a981a9e0d5706c3836681b6c06f006f3836781bcc0d5602ad215650c42862045bf02e5c181c060644e58271838a00eca4e2c81e3138b8082a442b821584ffc1005107e08af13bf04004200a13d013ec8c2e425882a9c102e882b105504014955213110954085710550c464e1ea1b991b9e86a60354837681bce06f805f322f9d0c428620463391cc82d126f4d0d4c0dee0e18237a91bd686a9035501bb81b744a7a0ab4929a0ab3062143102477037da94e417cd0a5a47ff83e681c540e2b073381cd01d6e0f3f03d001f200f9c932e4d6e053b81a748d3b434f234fd0c880c8b064701928194e067206758347c0cb415db03a2228980b181be90de9a6f940d4c078846bb837b823c2136907bd26fa80c42862045f986f20181c0f264de203b5d37da8dba46dda1aa81aae06ba03630239d0988889b049f14cc82d1215693798156637bc1006080286e646e7a4a98947c100537a686a606bb837b823c21bd746f5a1bd924e686aa06ab836e81aec49960b448c464310a6f28310416891b6c0de702ad215650c42862045bf02e5c5b5c1810180c47d20b448c464613018508ffc10010b429b704ddd016b1302a84b20251027e908c4205e080085a145a302dc82c0889d742588115040bc1685127e14c40c0aa262c16dc581614b48fff0513014480e8894051daf051203b2229690b428a260287014401cf48f1743c0a6e1c37168ca7432a232ad0c880c8b0324033a80d1c0ce60665056ac36e085ac45c3017104fb4100111bc846e422817a682d0a321d1914864943220322c0c940cc60339033ac0d2215ab02d6212c812fe8b8613ed0fff0db822e790d248d27432201920bcc4100112fe84c042588128840bc19a10cd2864406458321c195c06542f0b0dcf4d9d16b886a5a35590d4c0d57037412c38214882a852d228980a2006fc4bc2870486ed21a981a960dda437721a980d5206e6036e1b408200211d114b497850237223791e2c850c079521178117417bd102f05c917b708bb08dd133d08030b2a0afd040142d1212a812ac4c720d520d7a2f830b7b0ab506a606bb97c184af09a7897d048282d0a25782988097b44e302dc813ec8b860b590400423a210c810ce13320b4285fa30790400423a21a650d38864403250321c195c0656047ba237908dc844e267304c04250810010b4284c044bfa12800960095f35bd064603320347c098084a135b70c4646f706c1835e8317e11d485a24623235dc0d840d8e0365037b81be6048242630317d17b414e3026ca25cd092005cc0c790bda0c5b21a981bb40be64817237391b9e8d4f0354836581b1e04c635bb04382aa5040042d0a130112fe84a00250812c80962186e0b590bda09b114bd0a5905a14c3d85ac8311267d130fe19f80cba8100108e885a14d4d2102811dc1a9d0d5c06ae50c880cef0347034e80d4805ac4c67025fd171c04b205c5812c00c388d364647019e834068b2b18e7199d0b4305a1431126aa10c880cc6034c825fd0c388c3a45c7031bc17ec05ac4625a347d191c1a7a0b428622467781a380b5898ce04bfa12c809600a4f4639059e82d0a345d30b6346a080085a143112688d15140a8e038482028101c0b4f0d13a2fd817f61a590d39a6a040b3c8d17468d21910191c0d3a069b0312d18de18720c448c720625a34e91a7686440645833180d32069804bfa187113e40b270c21052c4311269880b3c9a69030e231b81896938c0a6c8d3a829621a651a6c86440647058a50cf44e1e08e8852c468ba346d0c88064a0657033d8270e23de08e8852c4311223ac345c1a344322019880cd80d3a0b148312d0b3c868c468d2346d19160c8e0325019401a1e0caa0332034d819ec0aeb4260225fd0c3885384455218d80c1204c80237212d1091426aa193e0d0e068b82bad0b3c93671155047442962188909180a4e0a67059e89ff0d9b861d21a6919160d0f15d5047442d0a62ad319c17a00260225fd319284a005c7012c809600966023b023bc0c388699469b21a710c880c8e03250194819de0d3a033d034680cac19fc0d01a16790b2867fa0a5886224625a293c147414e2118e046e301b062245fb0312d1656167a0b428b5605ab82d38c55c65dc33e08716073519688200211d133c08448044b0201c3346869a469ba322c0c900660068783328098099a40aed0400423a2668508100806023b023bc33468699434d234d91a6e869c43220322c191c06480325033bc0d08068e069d019400cc00d0f033d03468199406560260225fd334805a142cf266d40b58894602de015e115d488aa456d22bd8237414b10b42862245a3012c80960094e4cd4231c80b28053849a58273c2bb414b10c448c4b452794d682fe15d5861d217f0c9c41685329419984322033180d32097f430e22e38c6d41889190e0684069d06644187499792eaf0400434d234d91a6e8c8b0647019201a1e0d1a0665016790980897f4cc08205d12cc640e08008622420d020dc15d68578456d22fd88dc41871181e636a0c448eba0acca33190cc88cca4322032380c900d3a068d034dc0c388c3a45fb189a8200216853294192345a7063380980897f45c7025980c388699434d234d90c880c8b06470321c0d080d3a068783468102e841a041b8167915d68578456d22fd8c08410010b428a8a054703d7c10140b4a0c9c21a691a6e8c8b0324019801a1e0cca02602253917f62baa0c44861c461d22fd817f6192a04a701301198c86644322032381a740d1a31350622465fa19810c880c8b069d01a30c4d4100108e8852c42d0a188932068bea02fb016902fb49887034ca1a691a6c84c043220322c191c0cae03300343c0cf40d1a02cf215d915d4883604a72229c139e08f7424605388c6e863691a6e864806650130112fe840042d0a18891ffe0699434d2191019160c87067d834180d08068a0347034ac1a1e0ab602d6217f00b78094705752205d15b4884a04af8213810960b2702b5258a857fc636915ae5d8e120e22aa0b428622430e230e90bf80bf602d621a391a3e864406470345cc4dc3329318a864805fb034dc61d4168512fe987b45c71622831123319199486440324034e81a6e0c4b4607861c86a78376c2f9423a91aee108a2f9d17bc111d0d8e036515848457882a8593859e86a5a35590d4c0d5706ed01ba0205c2f9e0b4286224c43813010940189843220345c0d3217da030e230e90b588bf6068fa32380d3c0c4b4637059e82d0a18890d1c05ac45f5017d82fb4869a469b2322c191c0cf706878346815d4854c456b85a082d0a331919948644032401a381a6e17da0b5905fc0250830e92fe2130230ca1002080085a14653833182f009846023722379098085ac4425810680d228817432506498663233290c8806480643832b8bd44130112fe84a004b3081782d0a3ce80f4213864679219e90c880c8e0347019901a6c05ac4c21897f823a218890b1c059e42fe05fcc68d417f018748699434e219100c940c870657182082d0a1a642f008b8e0c39047442d0a18890b1c0f7f03e2016790b58978e1a2f05a14c1521910194e06990bed016b11a3e8691464701928c16416851ffe56f60cb006492bb705a14643832b80d1c15db42d6219592fb4864a0d3917d60b4506562bb70622469d01a9018e6312e0a588ecf4285074086458cb78200260502d0c3ffcae0c2a2c151c0f2b03d411bc82ca13158acf85e0c76dc1a650d348644064581a100ca00d0f0bef022a82bb410050838083a13cd14ef1b37089b11bd0d9a4aaf85028653a32ad0c880648034703328ad0c1be10d5212682509126825310c8e069b0c3a89278cca86efa355c35a4408d2c7806a906e7902b890506c88bf084f08bf18dee8465050189a684c28abb84c4837321a981b0e13121b368d4f036204c482d0a18890bec2b6a170c30de0b42862245f502fac61bc2dad0dcc8dcf435301aa41bb406f8080785f2852d2365c0d9c0a064503a1430272416851eb407b10b591608190f0d8e03650131826cc23a914b4892b04970482822708f7852d21ac51ace86a60355037b80da85e46136e04dc0edd04744296225fd0cc88cca4647019200cf40cab029c2121046f432acaedc113808bc205e0c880ca711bd0d8e0365151f8bce814b109b8093f2a3d0cc64665219100c900c870657032acbc2c14b1146c086e121704004bbd052c88078a87836521a98358c19103474271c27441a650d38864403250321c195c0656046f2569c237414b1142e0a161ce7040042962329c197e0cc6046f225fd12fc841a2ec904004296234e90d3c8d3f4322032380c940ca7065f833180c8c065a046f211b912fe897e420d0569c09b8253a2c4834da0c4485a0468ba34690c880c8e069d034d80c388c3a460782fd8625c2239088c90ac0415222bc846416890c448fff0b9903e6c1c56073403e483c990f10973c05b5a176012ac04c446c3a362d0d4c06aa06a581ae8b9a418891ffe06e6437421a981aae06b806ab05bf02cfe3dea0bb40c4647d9a5bc02e56172a431616f182b616e1862325c9d18b65bc611d485a24311231192de2859002c8818a80f0c879043ec215b02c88149003eb22dad0fdc895603f8a13111fce8d8743fb21a981a9606f20b7e018581eec860a030d23ed917ec0ffe0625a3fec0b280ffa07d921ff00ff41fe211cc93c2211504004200a2bcc119e134b046fa226c115e0aeb441522a5ca03415b0b69c100511d485a2444b811301ccc073607232237d0d7086ba435301aa80dcc0d8b28fb040144752168910d40714038c01c11111c86b146b321a980d5206e606c5147d862325ae02d9c8c570b3c9681847521689188c96bb4517014601e7c07824b3c82dad1e6c89560305013110c3486c445f98353c1b3613c22c7816400b3c96ac8200a1b990dd086a606ab81ac41b0e0d56044721119130e9334098905a245b5a5a39292016a204c3a131112dc05be085f948186c3a36290d8c86a603548355c1abc0d77036c037b81acc0da706dd8403c111c844645f322f9d2158105220c706224b3f8f1e82d12526027900b6b480782f9d0b7c0b7b0262255b02ad4355c6ddc18890f7c860a030d22fd81896859402f40c738623216282930166f462d01e290f2895770467854c898d459ad0f1888cf0a4808e68ac184f20201e4e7e0b44862247ff81bf01c6e0742073d83a1c0e888e8b073ba55a01ce6873c42b60591016d6895602622361d1b1486a603548375c1bdc06ee080782f9917ce85e1082902f6d18d657720c140b2702a80afa837321ba10d4c0d57281d05a2462322ef8177e17c621f243420802856c02ed04824111c907010550d4b4354235590d4c06a906ab837680df006e82057062247ff818d85eb411d10c448cae069d12628ab08d4b8647034682d041871190e86440d330a5a43732373d0d4c06a906d3035e823c22a1e0b448c4645bd0319c605c14b11e2c8f06073ba583018fc04942bcb052c478b2285c73bc1a390c880d170b4115ca0d9d15b00a590fff066301a4812f6897f44a30b9e852d22898310c2969188c8a26238d05a246f721be10d4c06a906ed0373c20702f9a2a10403e0a600a67053704cb929dc0d3a469fa19100c940ca7032d15db82d02345d2bc2346a161639ce0c880c8e0643832b81954576e266c312e08008474446f211b9113e04512b470bfb129d06e646e7a1a980d520de7037c154c85bd0b6b823a232b82b4453d60d4c379e102e88f7443d81170a7ac14b12b380e7342840ec6866301a482a3c0b9e098105ac45cf21a390c881a4a0a588a36044f014e111b484e8427b09c7832a2322c673414684cb425182b56897b44f589c782d0a251809d28b6f09810400423a21140113c0817422e08f782d0a55502604565829641b981bdc414a0a588a0f02850e778200216850934563a142c050a0e8d0c8e1a6d052c45fb828dc6334346d0c9433da080085a1424c825ec747436591a9e37be1aae37ca14b48472453f8470826304d8852d21444a9d433a84fbc3ffc1f0e85da0ed305e618bf1577201708e74473222b892bc12d85b5c29691b0e8d8b499521a980d54049606a5835dc0d7454a609888dbb46ab86c684ffa557c35c43ffc1ce685da0e890609189706a606a5882a835d08e683530d8786c3a1a98367414b10c4485240230014e112348a3724c304004417820b84eb454780b9c16b20a588bc7051d04cc87b32161839f42c287c7431190c428620460311d8852d2287c276454ce195c86594322019200cd00ccf2a3505a143112177017760abe0f6d0db646dd21a980d540d4b06bb81ae823c254a61a9686a8435301aa40d700d7a08f088e68a8b8c4685ed0c5f8200a23a911cc88e7446582338090488ab10550de748f81381826309af8a8c85a1869d0c4b858587418585873e84c584ca8260217104bdc18e818ec16060d3c4cba114c242e1856317e0d4c1b9a2414403e26ec346a11d48a5a448d82478543c4cb82d0419b10c8819a20d521be21bce8deb435301aa81a9606e629ed04744296218890c8c8c8e032c01a7811ee8c4b451b02928a774362c9abc11d1195c0cbb0a0488f785e7216f82624353c362414b1190e864643220323819e4069e296f096f030a050082df095b899c06ee8200a136508501362198c8cc743220322c19bc0ce604e384e9829c2191067941910643c28dc29c4309862fc3238332431990d188c8b0d430bda05eb84ba8625a494068bc14b113ae867246732191019160d3a067994b7829622578148e052c428d024fc12f68cc6433221910191c0d3a033d04cb829c43ffc1f360e2b03d001f24277614ad0a4a252748f0c100514b48c464543031fc0c820c5f46f721be11be486a603548355c0d7006a806bd937186bd235ed0d520d5706e79396837324b010d4c4abe0d5235ce25aa4dbe1ffe0bb605d90ed78200a16890d7086ba435301aa81a960d8b09552131112dc096f2665095716d70a26050f8f1688078be7852d228980a223b6e0988895616d706aa06c5931a8200211d10a5885a143112321c195c0cbb0331019b01a0c068e0697834e80d48143443462346d1916064a065b819a419fe06a1067b0512c11ee851c0485a513018968b2b0293017a818e6853842b4a26ad0b8c084e04f5016b112ce881745e3141b85e393308200214b10b42862242cb0292c2812943a0625a28e8178e099a42b1220dc0b780817421313fc82d0a17a818e6856944d5a15f0a084168108e88622459f21658165608f74625a4e30178e1420432401a040ac48ae602b90242d18cc8cba43250d47832e0351826fe242e14160a470a71040042500266919ac8cd74324019280cb806820485a20d82b1427cc171e307e1b0e0d562635052c42cb0292c9dec165848d4332c0cd84ea20840205e0800885a042d8817829622578148e13ea0b9c4e361a9e35ca0d52369e0b4293f4099702cf91a2e8644068301a389f6c16851a76869e4645832381a0e0d1f09b8056989cb84fa0160c0b0a1efd0b06072d13e58583079a852d22c180e1c0b0b03a0215b0125e13c809eda43e494c4100511d4902b05f3247710de88dea437b249cd1a9e06a906ab810301ab60d6606bb0223911ce890e087906f8485fa1aa493444cb90cbc8c8b1a7704014473a239911560466105513ae1235056c1115040146f3a1bd90d4c0d5706a5835dc1aec11e126e3040144752225c089811ca0cbc8cbe4645819200ccc066e04c509a6872d2161071bc35dd1af686a606ab8379c1be449020b44855a42aca2a9c154c129805b5a2dec5f3c2c1879b437c88fd416890ab48559454d13558353023388f2c1aa86f5c41ac47342e6c2d6411d10a588622428e028e897cc147029c411d10a588622428a028a829c41bd9240a48ce15ce319a16160b0a0e8d0db646dd21a980d540dee06f5924086470caa82d0a188917740bbb0ad112da25f905e90b591306097604da8200c242d114c205e25e84bf2245492092467047443112245c165c046e4625a4940653c168926a64d1e1bdc06ee20570fff0693034d8173e186a16fe2dae2554932009890aa616d705ba0bc906dc46dda1aa41aae06ee036312b5899b86ee851d8c66820021685151c2b6a164e1ed2161c055a4200a2c3899e423dd0cb48b2b0325034fc625c4bdc47bc156925bc0a9b10550644194f08be102f06a90db906a91b150bf618cd05c016d7083a0214082a85b5a255c415415890ae8319a0a588622463d818f8625c23a91b0e8d8b435301aa81aee06ba08f0812091196239a080285a24254812a016d684b81055040149552131112dc04aa105505a1431121698169c312e0bb43a3a127e13a6122e23de175405d016d7100010550622469d0312d17ec493a0d5020aa1a9686a8435301aa41bce06f823f50dcf496aa1aa41af4478611ce8458105506a61aef08f74625a19690c9434fe120c120a25d808e6496d211901aee91d603530379c8fd41ae11aec86a606ab837b80dec47ea118c27ea14b485a2427084aa909888be644ab92b082d1215650ab4855423f708ea44732239d08c8473e0c881a2a080288ea43732373d0dd086a603548355c0d700d7a06ab0239911ce88ae022c0120908c820aa18d4148a0b448d8706ed12b58200a1b990dd086a606ab81ae01b0e0d560473a1311083c20aa17ce8be64955213110b7c0b9616d70401435c0361c11cc842a052d213844c3c2c9c59d418c42f241a980d5206b806db035e80ab291e1042b08e682aca156917cc8be742e502dec5b5c10051bb486ee435301aa41a960d7706b981b7093cc10050dcc8dcf437421a980d520d57035c036d81af40d5624f3040146f721be11be486a603548355c0d700db60354035ec0ab4882a48f0926985938498d21122cfe08028de746f5a1bd90d4c06aa06ab8352c1b740d762103083e11cf040146b981b7011cc88560ab30b270acd08f745970c4b823a214b1124c092711ef06224683034e80acc8b2b189708cb09051251157f0a5a427111e482d022af9236c1a320c8834ea0c9034de15d485a04687a322c3464296917bc1052052b8a8786458d0f82710a5a8200a23a9115e045623db05a249018c468200a23a91bdc86f846f921a980d520d57035c01aa01af64866080288ea46f3a1bd90d4c0d5706a5835dc1aec48660b448621431021848184e121516d70401447521b991b9e86e8435301aa41aae06b806bd0355811cc88e744152232c8eec1689188c8b7e03008317d1bdc86a6035c036d811cc85800ab106a61bdd08ce05538239920d615661aae08ce20d30621431021848184e0c5f43008b6b852d213888f9c2a685b5c1689188c8621431021808180e11bf18bf0a5a48f2232188f741a981aee478616143d9a0904882a46bd21aa4354437b923ac86a6046581ae047342969125e056c236108ea452d224a8092c120a1156120a239c311a0c42862043010184862fc309c5b5c23a91bdc8df243530355c0d700d7b237d08ae0905062048e5818e862fc16890c4286204300817245b5c188523860c6718bf05a24310a188116f4061116d70482445708e7831121a281a740afa42ca0c4b83220d1786458cff8807a37b9217e9104435306b888d321b991b9e86a603548376817ce8be642f082f3c84b4100522be10bf0868040ac17ce8be642f082f3c20a40f4b477922b5c230686b14359235990d4c0d4f03548352c1b2e0d9b06b9820a922cc117f04732237d0b04089b0575a2af90d108c8e0d0104464447221e8086c423e11d48a5a42d1231190d6286b246b3a1a981a9e06aa06bb81b440dd406d4024122328123c09ca0543a31a80a448bce4256022bc16f413ca120c1106023a232b81a0c08f7443f0acf8200a11d111d490f905f3a2f990bc20bcf084b21aa40d580d7306c501b301b3e0dbf0882041481de48f4b456b844c5109e0466046701190088c8f1a47a721ac521e60b27035303efc0acc8d7707df0341d090487de0645824181f740caf03e8a21f847bc29690b4488df4884811190d628d67435301aa81aee06be03690375c0da81117488ea295817b685ca05cb042c852d23119150e84914635031d862fc23a914b485a2462321209121e04560543a139018ee0bdb452ba1724172c140a10f40acf46832191019fc2afa080288ea46f7237c90d4c0d570358835ec088c888e442790aa8200a377d214a8d57042781ad0223410050b32084f04670119008540856022323d390adc098707d521ac5164e0fae4765a1a9812bc06de06e583e990ab80b2f03f123ead1f648fca47f983f391fde07e847f503f591fcc07f01fb704014475237690ddc8ddf435301aa41aae0d4b06bb835cc0d6842ce11d486b006b301119091c221a080288ea46f721be11be486a603548355c0d6206b80354035ec088c888e441521070087408df42470482847521198088008df4487048285f3a41485f3423a91bb486ee46efa1a980d520d5706bb835cc0d6808df422322239121c044009050d6602232223910f4043607a5a2b5c0ac08acf48440cfe821d0237d1194120a1a2e86441a0d0401483f21aa40d500d73036e020a911ce883e0ab504014358035981b4e04464447241c010548d4b46a721a981a9e0db6036c90638200a1070107608e742ad21ae90d5436ea1aec239a11d4846602200237d08ac120a14b48c46482da2f5c18be88864635014a4543c168916d68b7b02ad22abd0b142aaa0a588a4704af09ab82d1231190bd80bda05b5a2f2862fc14b10a34093f13350401481ba1aa40d500dcf081e2377d1aae06b402232223908820876105505a245f3a2f99179605ec16d708ea46b3035e8088c888e4221021dc241414b1136e405a0b448bab02e88b6b82d12311917ce8be645e58179816d68bd718bf08ea452d235981af40da7037701119111c8be7443b8266c0904891f150f052c4523825784d3410050b4484a802549003852d231190c80064218bf040142d121311130e84a80254825ac096c0b6b441521ba11aae355a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20788 24883 == pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20788 24883 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 0 (by decide)), (sz.holeEC 2 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.holeEC 17 (by decide))⟩⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scStep1C 2 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 5 1 (by decide)), (sz.scPropC 6 0 (by decide))⟩, ⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 7 1 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 1 (by decide)), (sz.scPropC 10 0 (by decide))⟩, ⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 11 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 1 (by decide)), ⟨(sz.scIncC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩, ⟨(sz.scIncC 12 1 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 1 (by decide))⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scIncC 13 4 (by decide)), (sz.scPropC 14 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 2 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scCapC 14 (by decide))⟩⟩, ⟨(sz.scIncC 15 2 (by decide)), ⟨(sz.scIncC 15 3 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scCapC 16 (by decide))⟩⟩, ⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scPropC 20 4 (by decide))⟩⟩, ⟨(sz.scCapC 20 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103)) (b8 : f 8 = false) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b100 : f 100 = true) (b102 : f 102 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 72, 79, 85, 92, 97, 136, 145, 201, 204, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 46 ||| neg 48 ||| pos 68 ||| neg 72 ||| neg 100 ||| pos 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b46 b48 b68 b72 b100 b102 b103
