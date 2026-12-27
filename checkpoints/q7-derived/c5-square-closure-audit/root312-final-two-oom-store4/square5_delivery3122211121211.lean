import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719709601923))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 110512261111943) (leaf 110512261111941))) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 113810124955783) (.fork (leaf 120294539230241169366663302) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 84023517546408279781031942) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606352326811) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 123708011454623) (leaf 123708011454621)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 101716168335497))) (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 128152926073696271925018760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 33538124898317))))) (.fork (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 25841409253391))) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 1450033)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 64325524299827) (.fork (leaf 64325524299797) (leaf 64324987297813))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968418983) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362543153)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127008023060679)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))) (.fork (leaf 127007486173319) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 57730333810761) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107668906183) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 137826103698209809360273604)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 120410416455883) (leaf 113813212455051))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 121509793849541)))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 130306960629901)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 1695823) (leaf 61028331806791))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 44535523123217))) (.fork (leaf 101553901350691461298487368) (.fork (leaf 123709085573325) (leaf 132505178595533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 64327135158341) (.fork (leaf 64327403610181) (leaf 64327672045637))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 1761367))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511432038939215151126) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 135804250415303) (leaf 135804653068487)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930377))) (.fork (leaf 142662397308512430324252824) (.fork (leaf 1794139) (leaf 67626206978075))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538517150))) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123710025212065))))) (.fork (.fork (.fork (leaf 123710025179297) (leaf 123709890961569)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 61029942616163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 1941613)) (.fork (leaf 68726792429613) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 148707174039094307952623788)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291503)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 140203907735759))) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 132507192107185) (leaf 132507192074417)) (.fork (leaf 141303419347177) (.fork (leaf 132507057856689) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 65427854778423)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440295513)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)) (.fork (leaf 136905775554745) (.fork (leaf 136905775456473) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607277) (.fork (leaf 68727732084845) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 2089087)) (.fork (leaf 70927023825007) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4276487) (leaf 4243725))) (.fork (leaf 4292877) (.fork (leaf 4227345) (leaf 4260113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4292895) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4210999))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4227409))) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4325715)))))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4276583) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4456927)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 12214558774)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 15033172059))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f7186008bdc62f9a3771863689dc672e23b7186a08adc61a6a33718ef288dc613aa3d718650859d25ae30c011ab8c2c844ae308a104ea4e5c61802297185948c5c6182226c090b8c30047ce31d6117604b9c62bd6367185f5899c63f563a7185358a9c61136327186358a70244e30c011e38c2ec458e315451a38c228c48e309911c38cf14450e32e111838cc94440e320c11fd8cfd445f6320311bd8c7bf44f631ffb1dd8c301c57631fab19d8c29ac476308eb1ed8c57ac5b630c871ad8c561c4b630b6b1cd8c2a6c53630c3b18d8c92c443630acd1f58c57345d63160d1b58c28944d6308091d58c2864556309811958c5e04456317611e58c2b9459630c951a58c7e5419a924b186008e2c6176228b184518c2c6132220b190988fcc6139a2f318b068dcc6111a273184048ecc611c62b3184c08ccc62f0223318b488f4c66a6209d49698c5a0c127135318aa2894c610ea393195188a4c63d2631318f628286242630c011f18c55145c630a251b18c28644c6308191d18c270454630c011918c2ec4446309911e18c9344586315951a18c2024486317811c18c5a44506317611818c7c5413a9203191808ff4616f62fd18bbd8df4610d627d185358ef4619d62bd18ec38cf4617d623d18b438f7462d7a2dd19ce88d746159a25d194e88273273a3085512684a746180231d185d8887462a8a3ed184518bb46132236d18ae289b4649a23ad18aca8ab46101232d1847188b462f023cd18f498b3462d2234d1843a8275249a30c011c68c264451a30cd51868c7b5441a316a10b484fd4618022f5185d88dd462f9a275184518ed4660a22b5186868cd4619aa23518f6a8f5462d422d518f4e8d54652a22551972887bf272a31e6104af4a5462f9a31518ffd885463f563e518ebd8ae825ca309911b28c8c044ca30b7b1d28c21ac54a30ceb0b484c946117622519b90832ea78a30a7b1628c25ec68a31fab1228c59ac70a31d7b1428c281c6641305186008814617623f918aa28be4611463791910889e462b3a3b9185ee8ae463bba3391918088e4617d23d918af48b6463af6359185bd896462ef639918fd58a64610d6319185358864618b63e91853d8ba4619d636918b8d89a4612b63a91865d8aa463b0e329185f588a462d0e3c918b5e8b24611c634919708892461012389184a88a2463aa230918b0b882463cae3f119b088bc462b9a37118ae289c463f8a3b118f498ac462c7233118f3088c4619ea3d118fbc8b446130635118573894463da239118b818a4462b6231118be1884462e663e118569822aa5c2327c10aa24d8461802261185d88e8462aa22a118ea88c8462f022ae09108c300478230bb11608c228c68231efd1208c7fec70230c071408c281c60231fab1008c29ac7fc3166b17f0c23ac6fc30b1b13f0c796c77c308bb15f0c75ec67c30c8711f0c561c7bc3232116f0c2dac6bc30a9b12f0c7c1c73c3097b14f0c554463c31d5110f0c26047dc317811770cfe846dc316171370c838475c322211570c551465c317cd1170c264479c316911670c275469c31e9d1270c2da471c308751470c33e461c316450bdc483862a8a3f618be68bd861146376184c889d862b9a3b6185668ad862b8a3361851288d86111a3d618bb08b58611c635618f308958619ea39618b0c8a5863d2631618564885862d3a3e6186368b9863c5236618694899863bda3a618bb38a98615ce32618b91889863c0a3c618f688b1862af234618f2b891862b6238618b818a186126630618fec881863aa61df29fd0c5f345f4309911bd0c5a444f4309d51dd0c5b9457430cbd06364ce8613aa23a184d0829227b430875066a4b6862f9a35a1865e8968610aa39a186368a686153a0cd498d0c2ec4434308a31f50c29ec5d431ffb1b50c27344d431efd1d50c2234554308551950c8c0445430b7b1e50c5dec5943086b1a50c29ac49430cbb1c50c761c514316871850c7b5441430cd51f90c238c5e43084918604dc863f56272184358ec863ff62b2185bd8cc8646021efc9190c2ec47a4315451690c57ac6a431d7b1290c2024724323011490c792462430c8d1090c7bf47c4309cd1710c281c6c43166b04bd4988612a63a218be98764254430a7b04e64c8865f8208a29110c5af411c53c219be083352584308a31a10c77ac48431feb1c10c21ac5043096b1810c32ec404309871fe0c33545f8316bd1be0c313411c527c18f248ef06191a09cc95e0c30046783164111e0c8c047b830b7b16e0c21ac6b830cbb12e0c5e34418139c18ec98218a53830c0118e0c206443830a191f60c27045d83156106a04db0612a61ff29360c306475831ec10f444ab06180232c18be688b0613223cc18fa48b306119234c18ac0893063f0238c18bb08306251830cd51860c21d43d2520c186008fd0617622f418f708dd0613c21ed493a0c2ec476831fff15a0c289c66830917040448d0617623d4184b78b5063c4e3541858b820224a8308a31ca0c75f452830b8f04714c5066c8221418bbb8f9062aae2e41902087dda6c8317cd1320c2f7474830add1520c20dc64830c1f06364890610023c4185ff8b106136e34418acf82a024883087d1c20c55f450831e1f1820c77542ea920418be68fe0619ba2f818aae831b26f03154513c0c2ffc77031fff15c0c5d6467031f5911c0c303c7b03157716c0c7a646b030c9912c0c27242e7939818ebd8a6062ef631818fd58860614d63e81853d8ba0617d636818b438f8024d0308011d40c76c4550317ff1940c7cdc45030b6f1e40c227c59031f3f13804d2061a7a248184de8e2063d320c0e9440c200461031db11040c7ffc7e030c371780c29bc6e030a1f1380c75c476030a811580c32cc6603175305a948c062f9a3d018eae8f0025a031ffb1a80c281c4a031fab1c80c59ac520315eb1880c321c4203097b1f00c2ec45c0308a31b00c57344c031dcd1d00c223454030c8d1900c238c4403164d04044f00615ba0c6c9600c200468031db11200c794c70031f331400c2a0460031daf1000c347c3ae1) (ReplayFast.packedGroup 6 0x2e79848d8d9e6153626799f788e9e618022a798be68c9e672e2227986a08f1e65ae22c798af68306268f31545123cc567470f339a9143cc2dd460f33259103cc30247f731e4917dcc32346f732e1113dcc29ec7773167b15dcc79ec6773157b11dcc7eac7b73086b16dcc29ac6b73096b12dcc5eac737308eb14dcc5e6c63731e5b10dcc7d6c7d731d7b175cc321c6d731587135cc306c757315fb155cc2a6c65731edb115cccb64797327a9165cc300469731545125cc5f34717308a3145cc2ffc61730c6d105cc5fb47e731f5d179cc2c746e73171d139cc5d747673175f159ccc924667309d5119cc33547a7309ff169cc56146a7316c5129cc244472732ad9149cc350462731fc1109ccb5c47c730ca1171cc7fa46c730b4f131ccb92474730959151cc304c64730c63111cc591478731eaf161cc79e468731e61121ccb76470731e89141cc5d44607317bd101cc2c647fb327d917ecc254c6fb31e330ad849f6617fe3bd98ab98af6611e633d9861588f663c323dd98f3e829625bb31db11aecc2ffc4bb315e11cecc284453b31d9118ecc5a3c43b317d31f6ccbda45db309531b6cc26c44db31f331d6cc20c43ae12ad986088ab2265b31545116cc5f3479b308a3166cc2ffc69b30991126cc31e471b31ec5146cc2f1461b32a59106cc7a4c7eb308e317acc9ea46eb30c6d13acc7d7476b3171d15acc5d7c66b309d511acc33547ab31e6116acc24446ab3169112acc2ffc72b31fc114acc2d3c62b3095910acc31547cb30bbd172cc7a246cb3168f132cc5d4474b32f690ad84a9664d9217cc992cc2ec444b315451e2cc2ffc58b308091a2cc57ac48b31deb1c2cc2fac50b31feb182cc7eac40b3086b1fccc29ac5f33096b1bccc2bac4f331e1b1dccc226c57330c5b19ccc29ec47330ceb1eccc256c5b331dbb1accc761c4b330c6b1cccc7e6c53331ebb18ccc5dec433309871f4cca2645d330c791b4cc5be44d3309f91d4cc289455330a2f194cc27fc453309cd1e4cc2c3459331db51a4cc7bd4493338191c4cc79842ebd289986008c2662a8a20998be68fc6611462f1985ff8dc665ad2271984e68ec66161a2b1984468cc6611c62319869a8f4667bd22d1986a08d46667d2251986368e4662dda29198f6e8c46615da21198ff48f86613fe2e198ed08d8663d8226198fbc8e8663b6a2a199c0c8c866145e2219869c8f0662e722c198b6c8d0662d8a2419846187a4a70331703140cc7b44603315b1100cc78cc7fd3093317f4c254c6fd31d5313f4c5e2c77d30c4b15f4c24d42d6933e98be688fa613223b489ef4c30045bd317cd1af4cb5c44bd31fe91cf4c5bb453d30c6d18f4c2c7443d3171d1f74c27545dd30ca10eba4dba63e4626e98f298eba616a62ae984a98cba62ea622e986958f3a62d562ce98be18d3a63c0608629274c2e9471d30be11474c2b0461d31d911074c5b4c7ed31d530fe94bda63c663769869989da612a63b698ba98ada63ca63369841988da644823d6985f0876425ad30c011ab4c55144ad317cd1cb4c228c52d315c518b4c7f1442d32fa91f34c5a045cd32d711b34c7fa44cd316ed1d34c31b454d30b1d1934c5c7444d31e931e34c275458d308e31a34c328448d308791c34c5b6450d30bbd1834c578c40d30ca91fd4c574412712fa98be68dea61322374893d4c33b42f993ba985d88aea6117633a9865d88ea63f563da984358b6a614f635a98ef5896a65c2208089cd4c300453530bb118d4c5514435317cd1f54c228c5d530bff1b54ccd244d5316811d54cb324555338291954c2024455315eb1e54c77ac59530beb1a54c7fac49531fab1c54c21ac51530a6b1854c25ac4153089b1f94c316c5e530a7b1b94c761c4e53177b1d94c261c56530acd1994c57344653088d1e94c57145a531fc51a94c238c4a531e931c94c260c52530b1d1894c31b4425309dd1f14c5bb45c531edd1b14c2bb44c53175f1d14c7fa4545309ff1914c7984445316f51e14c7b0458531f791a14c5ce44853251105174e0a62a8a28298be68c0a63c92202986468ff265c222fc986088df26730227c9853d8ef262cf62bc98f3d8cf262af623c98fd58f72610d62dc985358d72612d625c986438e7262b0e29c9860d8c726153621c98f6d8fb2655922ec98b628db26649226c9858e8eb2619da0c6c9564c300465933cf11164c7a2479931ec10ff44b3262a8a34c98be689326132238c985128a3262b9a30c99cc08832614f63f498fd58bd2611d63749867689d2618da3b498b8e8ad262d2209d499a4c300446930bb11ea4c91245a9308091aa4cb8444a930a7b1ca4c7eac529317ab18a4c5aec429315bb1db84f926194215749724c25146c931fb91324c2b64749308391524c31543d1132498aa28892611463c4985928b1263d2634498f428238a48930c011c24c5514509317cd1824c228c409315eb1fc4c77ac5f130beb1bc4c7fac4f131fab1dc4c21ac57130a6b19c4c25ac4713089b1ec4c29ec5b131d871ac4c31ac4b13177b1cc4c261c53130acd18c4c573443130d411f44c22345d1315c51b44c28944d132d711d44c238c55131fe91944c7a4c451316ed1e44c2c7418d92c8986008d226176224899d048e2267a12288997088c226101220898af58fc263bd62f0985f58dc263f56270984358ec2614d62b09844d8cc261976230986358f8227a130c011684c29ec6a131e7b1284c7eac72130a6b1484c5eac621308bb1084c2a6c7c130a191704c20646c132d711304c27041a813a0986008a826176232098aa2888262f9a3c098b7c8b026144a340985e2890262b9a38099cc08a02614f630098b3d880263cf63ff18fd58bfc610d637f1853589fc62f563bf18af58afc6117633f18b5d88fc62b763df18b758b7c6183635f1848d897c6153639f184048a7c6191a31f19fb8887c6155a3ef195788bbc6183236f196b889bc61a823af186088eb0255e30c011978cf3c445e324f106a04f3c618022cf186088d3c63b821e889278c300471e316811478c32a461e30a111078c2f443d11)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x230117dac5fa46f6b1d7b13dac7eac776b156b15dac2bac676b0c5b11dac581c7b6b168316dac59546b6b1e5512dac78e4736b1dd10be04a6d62a8a31b584e6886d6159a3eb585128bad616ea36b591ea89ad62b3a3ab585ee8aad63bba32b5856e88ad646023cb586378b2d63fde34b58ebd892d63cc238b58fbc8a2d63f5630b58575882d63c363f35862d8bcd62c0e373584de89cd6141e3b35941a8acd6179a33358b4188cd63c723d3585678b4d63c0a35358b81894d63da239358ad88a4d63c6631358499884d62e663e3584a98b8d63aa636358569898d62de63a358fa58a8d63be632358455888d62fb23c358fec8b0d62f863435866c890d62f9238358fc1832b2506b0ac9181acbf54406b0ca91feac5a0c7f512fd584948df56159e27d58f028ef562e062bd58f688cf5650c215b091eac30047bab17cd16eac7bf46bab1ffb12eac301c73ab1fab14eac29ac63ab17ab10eac23ac7dab1d7b176ac2a6c6dab0cbd136ac31b475ab2cd5156ac350465ab3985116ac286479ab09c1040c4b3562ad234d596b88286249ab0c011c6ac551451ab17cd186ac2ffc41ab22711faac5bfc5eab09a71baac569c4eab0b971daac5e5c56ab09b719aac5bbc46ab159f1eaac26fc5aab15bf1aaac2dfc4aab3ba91caacd21452ab0aa918aacab1442ab2e651f2aca3945cab39e51b2ac35044cab2de51d2ace61454ab0c6d192ac29b444ab0b291e2ac815458ab0cf91a2ac289448ab09cd1c2ac29ec50ab1fab182ac2c6c16d1205586008fe5617622f958aa28de5643ca279593d48ee56592a2b9584048ce563c92239597088f65618222d95853d8d6562cf625958f3d8e6563f56299584358c65614d62195858d8fa562b0e2e95860d8da56153626958b0c8ea563d822a958f448ca562d8a22958f498f25611860b68964ac3004692b1545124ac2f34712b17cd144ac2ffc612b15eb104ac77ac7e2b1fab178ac21ac6e2b089b138ac316c762b0a7b158ac761c662b1619118ac27347a2b0acd168ac76846a2b1d61128ac7b04722b15c5148ac7f14622b0b75108ac5d7c7c2b1e93170ace3946c2b1dbd130ac7bb4742b09ff150ac5a3c642b1739110ac7de4782b0875160ac230c682b1559120ac28bc702b09d5140ac7abc602b1ed1100ac24447fcb15b117f2c78cc6fcb2f6913f2c254c77cb0a3115f2c274c67cb1f4b11f2c34847bcb08e506564b796176235e584758979647520cea9cf2c2ec453cb17ab18f2cfd9418d521e585d88fb9611462ee591728db96101226e597088eb9614f62ae58fd58cb96190e24e49172c228c79cb1feb1672c25ac69cb09871272c56f411c538e584fa8ed9251cb0bb11872c75ec41cb177b1fb2c7eac5ecb0a6b1bb2c29ec4ecb0beb12d44ed962f9a2b6585668cd9614f623658f3d8f5963f562d6585358d59611d625658ebd8e5963e0e29659cc28c59618da21658f6e8f9963dda17229732c30046ccb0bb11332c551474cb17cd1532c228c64cb0bff1132c2c3478cb0c8d1632c223468cb08091232c57ac70cb1deb1432c2fac60cb1feb1032c7eac7f4b086b17d2c29ac6f4b096b13d2c55ac774b0aeb15d2c226c674b0c5b11d2c336c7b4b0a7b16d2c33ac6b4b1d8712d2c31ac734b1f9b14d2c5dec634b098710d2ce6147d4b0d411752c238c6d4b0c6d1352c2d04754b0c131552c2ca4654b24251152c5734794b15c51652c7f14694b0a251252c7a4c714b39251452c9614614b1da11052c75847e4b1ec11792c5d7c6e4b0cf51392c790c764b0bff1592c27fc664b1f791192c76d47a4b08c31692ce0646a4b16d91292c58e4145d39258be68a49617fe312584ee8849615da3e258f6e8b8962ebe362584ff898962dea3a258f308a8963ef232258eda8889611863c259c0c8b0962db234258f1c828ba484b0bff1c12c2dd4504b0ccd1812cf314404b09dd1fe2c7b745f8b0be91be2c5d7c4f8b09ff1de2c7c8c578b1e6119e2c7de4478b3b451ee2c76d45b8b17511ae2c56c44b8b1e331ce2c24cc538b095318e2c754c438b178b1f62c32ac5d8b0c4b1b62c24d44d8b08631d62c780c2d692ac586008cb162b4222c5855082752798b0c011662c5f34698b16811262c2d04718b39851462c31b4618b0b291062c96147e8b1da117a2c77a46e8b1ec113a2c27d4768b1db115a2c5514668b0bff11a2c27fc7a8b1f7916a2c76d46a8b381912a2c28bc728b238514a2c2c94628b1e9310a2c7c147c8b09831722c230c6c8b08751322c5a3c748b1eaf1522c2754648b15591122c2444788b3f851622c56c4688b09b11222c3344708b0a311422c20c4608b22411022cac043ae13f858f198be165ed2378584a989e1614623b858b798ae163fe63385846c87ae2470b15451ec2c5b145b0b16451ac2c5b642c71258590c285862730b17cd14c2c2644630b1e9d15a4486162a8a3e858be68ba162df236858f6289a163dd23a858ee88aa163d2632858b4e88a1618da3c8585328b2163caa17c09a42c3004490b0bb11c42c228c510b34791842cb224410b0b751f82c9be45e0b0b0d1b82c32344e0b088d1d82c2024560b15eb1982c77ac460b0beb1e82c7fac5a0b1fab1a82c21ac4a0b0a6b1c82c25ac520b089b1882c27ec420b1d871f02c31ac5c0b09871b02c238c4c0b35f91d02c3504540b2bf91902cb014440b0c191e02c58a42f792c0586008d0162a8a240585ff8e0163b42280584e08c01610322005863c8ffe62df22ff984fc8dfe6145e27f984ff8efe63b6a381895fcc551467f30b2911fcc20647bf3085516fcc7b14518135f98aa2897e617fe39f996b88a7e6143231f9863c887e62df23ef984fc8bbe6145e36f9964c827fa4df30c011d7cc2ec455f31545197ccbde445f308091e7cc57ac59f30beb1a7cc7eac49f30a6b1c7cc226c51f30a7b187cc31ac41f309cd1fbcc28947c112f7986008dde62a8a27798f248ede65c222b79853d8cde62cf623798f3d8f5e67a122d798fd58d5e610d6257985358e5e62df2297985e28c5e62f5621798b758f9e61836) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36e9165ec254c697b1593125ec34ac3f8538bd8eea8a2f62aca30bd959e882f62e223f3d8fc88bcf61a2a373d841989cf62ea61f0a9d9ecdb0418e52b3d84008ccf63b62233d8eea8f4f62aca2d3d868a8d4f61616253d8f858e4f612a6293d8ba98c4f63ca6213d8f998f8f610662e3d85408d8f63ae2263d8ef082142747b3ddd151ec7e44647b1673111ec5d4c10653c3d84008b0f63baa343d852e890f67bba383d86398a0f62ce6303d84b9880f612a63fdd8ba98bf7615a637dd8f2989f7610663bdd86458af76150233dd8fc888f7614420d149eeec297415d12ddd95a68d7763c3225dd8fcc8e77618b229dd8422879f263bb154510eec228c7dbb0a45176ec79146dbb0b69136ec238c75bb171b156ec21ac150d32dd845188b76190e3cdd8ac38b13259bb15cd1a6ec7eac14f524dd85da8e37610c628dd85c68c376155620dd8ea985d2a7ebb0c0117aec76846ebb1d6113aec7b0476bb3a5d15aec551466bb08a311aecf1447abb1efd16aec27346abb1ffb12aec223472bb1fab14aec2c6c62bb0c8710aec561c7cbb08e3172ec79146cbb1e93132ec230c48993a5d8aa28a9762f9a325d84518897617fe3c5d8b7f8b176134e345d84db891762dde385d8acf8a176137e305d85bf881762ebe3f9d9e0e8be76139a379d853d89e762cf63b9d8abd8ae763f56339d843588e7612d63d9d858d8b6763af6359d8643896762b0e399d852d8a67616b6319d8f6d88676613a3e9d86368ba762b7a369d8f7689a763b7a3a9d84718aa763c8a329d867a88a76164a3c9d8f498b2765a3a349d84c2892762cf2389d869c8a2762b721eae984ec2ec4413b15451f8ec5f345e3b08a31b8ec7a744e3b169d1d8ec2754563b0849198ec2c94463b1e931e8ec7f8c11c52d1d8aa28d4762f9a251d84518e4766c5a291d86368c4762b7a211d8f768f8763b7a2e1d84718d8763c8a261d8f498e876489a2a1d85928c8762b72221d869c82612783b17cd160ec228c683b0bff120ec2c34703b088d140ec33d4603b2dcd100ecd8b47fdb3aad17f6c27fc6fdb26ed13f6c31b477db1d7b15f6c2dec67db177b11f6c7dec7bdb398116f6c7eac6bdb086b12f6c29ac73db166b14f6c316c63db0cdb10f6c761c7ddb16871776c216c6ddb3b45047149bb610023aed8ed88abb617fe32ed853688bb65ada3ced8f578b3b6715a34ed9c0c893b661da38ed84a98a3b63c66202c9876c200441db0bcd1fb6c794c5edb16f31bb6c7fcc4edb1f4b1db6c2a0456db08d919b6c32b446db0a311eb6c7e0c3d712d6d85ff8d5b63e72256d85a78e5b612b2296d9ad68c5b61622216d97368f9b63b7a168e9736c20046cdb1db11336c2f3474db1f231536cb53464db2b4d1136c26c478db15b11636c5d4c68db1e211236c334470db1f0b1436c332c60db172b1036c75c47f5b0cad17d6c2acc6f5b1d9d13d6c2b4c775b091515d6c7aac675b08b511d6c5f0c7b5b082316d6c560c738135ad8400896b6150239ad8f298a6b62aa631ad84a9886b63aa63ead8f198bab62c6636ad84d889ab66c9a17309d56c228c555b09f51956c5734455b3e2d1e56c29ec595b1e431a56c7eac495b0c8704714e2b6100228ad85e68c2b63e4620ad8bff8fcb66c9a2f2d8f188dcb63c66272d84a98ecb63ca62b2d8ff98ccb62c96232d85a58f4b63e962d2d85408d4b6195a252d8fb28e4b61886292d8fda8c4b61372212d868982e327c5b15cd1716c9d341645362d8400898b63b623a2d8be68a8b617fe322d8f4e888b612d23c2d85a78b0b613aa342d8f57890b612b2382d84888a0b63b0a302d93e6880b613623fcd8ad88bf36146237cd866889c024f9b1e331de6cb534579b095319e6c55cc479b08f31ee6c78643f312dcd8aa28d7362f9a25cd84518e73617fe29cd8fbc8c7362cf221cd8abc8fb3613fe2ecd8f578db36145e26cd84b48eb36148a2acd90668cb3618da22cd85bd8f3362ef62ccd84358d33614d624cd8ec38e3362d0e28cd84718c33612861e929066c2a0c7e9b09f517a6c57346e9b172313a6c79ec769b0a6b0f834ad363b62334d841988d3619663e4c9ea6c5f843ae12d4d8ed88d5363c66254d86998e53612a6294d8ba98c5363e66214d84198f9363ae22e4d8bf0876426c9b08011326c76c4749b15b11526c26c4649b0cd11126c5b44789b163113804b1363d2608e29a26c28c41361244d8be68e1362d3a0b689426c2ec4609b15451026c5f347f1b08a317c6c2ffc6f1b24d513c6c57e4771b080515c6c2814671b09c711c6c579c7b1b0be716c6c275c6b1b17af12c6c75bc731b0cef14c6c7bbc631b1def10c6c7dc47d1b1e631746cf1446d1b32511346ca6d4751b0b0d1546cefd4651b0c791146c33e4791b16f91646c27e4691b0d2f1246c2b3c711b1fef1446c7b44611b17031046c2bd47e1b3c0d1786ce8346e1b250d1386c7bf4761b310d1586c7fec661b2ac51186c7eac7a1b08eb1686c75ec6a1b398515d04943617ba390d86378a4363cc23bf89886c7bf4421b0c071f06c29ac5c1b0a9b1b06c30644c1b1da11dfc4e83615922a0d8fec8c8363c0a220d84de8283a781b15f31606c77cc681b17f31206c254c701b1d531406c2b4c601b178b1006c24cc7feb0a4b17fac7ac46feb16b513fac78c412693bf5947a8afd67dea33f590ba88fd618023df58f7e8b7d63ff635f58603897d63f5639f585358a7d62f5631f5854d887d66c120a189f7ac30045deb17cd1b7acab144deb15e91d7ac7bf455eb1ffb197ac7eac45eb17ab1e7ac23ac59eb1d7b1a7ac350449eb39851c7ac2ca418d928f586008c3d662ea20f595628fdd646ea2f758f7e8ddd63ff627758fd58edd62f562b7586a08cdd6197a227491bac30047aeb0add16bac8c046aeb207512bac23ec72eb0d4114bac25ac3cd53175933a885d646023e7585bd8b9d610d6367586758e7424ceb1efd1d3ac206454eb0c07193ac29ac153522758be68f1d640ea2c758f7e8d1d63ff624758fd58e1d611d628758ebd8c1d6730a0c6c903ac77747f6b) (ReplayFast.packedGroup 6 0x9e291e9c76c47ba71fff16e9c21f46ba736d312e9c241473a71d4514e9c781463a71d7110e9c78647da70c4f1769c7c4414b136d38be689b4e3e463ad384518ab4e3ffe32d3856288b4e46a63cd386878b34e3d7a34d3855e8934e76a638d384318a34e120630d384f18834e161a3f538ee68bd4e14f637538fd589d4e3af625a29da9c7ffc56a7084506274cd4e2ef60c6c91a9c76c47aa716c916a9c2a646aa7379304cc4954e2f9a39538eeb8a54e15de315385f78854e72863e53866d8b94e15b636538b6d8994e3db63a538fd58a94e14d632538b358894e12d63c538ebd8b14e1876345385038914e2af638538f7e8a14e3b9a3053865e8814e2caa3f9386368be4e113a0c949bc9cf64c1231279384048ee4e191a1dcc95c9c321c67271fab0ffd48e4e137a1d469ec9c7e147a992d938b7b8d64e14ba095e92c9c5ddc73270a5d060f4a64e3ffe3193847b8864e14ba165e9f49c2bdc5d270a5d0f2f4da4e2aee2693852e821ba75272b4d1549c5f8465270b990f4c48a4e10d6091a9e49c79ec592721130ae64d24e2f9a249384518e24e3b9a2893853d8c24e78a220938fd58fc4e3af62f1386438dc4e6c4608e29389c238c76271feb1589c25ac130d331385d888c4e2a8a3d1385f58b44e2eb63513856d8944e1012391386248a44e137a311384c282c92422708a31f09c301c5c2716871df14d84e114626138bd58e84e18d62a138fd58c84e14d62213853d8f04e3ff62c138b438df8a682708a31209c226c70270a9b1409c7eac60270a6b1009c321c7fc71e7b17f1c301c6fc715cd13f1c773477c725e30f7e4af8e14d63a2299f1c555c47c70b371ef1cd68c5bc73ae31af1ccef42d5525e38bf18a78a73c70a6b061d4a78e192608e298f1c5fd443c71d6f1f71cb48c5dc72ca3050c4db8e162216589371c5ea415013ae385e68ab8e173a32e3842e832b245c708011e71c76c459c71f231a71c7ffc49c71f4b1c71c332c51c709531871c5d4c41c7090b1fb1c212c5ec716ab1bb1cd68c4ec71ff51db1c303456c70af719b1c32d446c716b51eb1c29745ac7085d1ab1c23043f4925638f4682e2272c70bcd14b1c767462c71f9d06564858e10023e638ed88b98e3e4636638fc28998e3a8a3a6384228a98e569a32638eb88898e10c63c6385888b18e173234638b868918e2fc2386385408a18e193230638fa082c2240c71db11fd1c7c8c5f470ac51bd1c2c144f4717051dd1c75c45747086319d1c7c44474716131ed1c76445b471f19052c4d68e60061f2292d1c321c7347262304714a68e12d631a3847d831b2434708011f51c2f345d471d9d1b51c7e744d471fa11d51c298455470cad1951c2a04454716cb1e51c2b4c19a52ca39d9185f3269470a9b1251c7a6c71470a6b1451c25ac61471e7b1051c58ec6e453f238fed8bc8e14f637238f4a89c8e2caa1dcc9d91cb404564739811991c7bf446470cbd1e91c327418d92d238be68d48e11362523854d8e48e6b8629238fd58c48e14d621238ebd8f88e180e2e238f7e8d88e197a262384be831b274470c070f7e4a88e3dfa32238b5e8888e3afa08e29e11c238c58470c6d1a11c5a1c48470a6b0bbd4e08e2cca28238b088255260470c011011c5f347f8708a317e1c7d246f8708c913e1c775c77871eb715e1c7edc6787268311e1c99d47b870c931ae14b70e3e221d909ae1c228c4b87089b1ce1c7eac53870c8711104c70e2f9a21c384518fb0e2f562ec386358db0e3cd626c38fd58eb0e14d62ac384b58cb0e197a22c38b5e8a60a798708011661c76c469871dd51261cfff471871f911461c2144618708911061c2a047e871de10eb84bd0e58860c009ba1c30044e8717cd1da1c7d245687096719a1c8c0c4d05234384008f50e3b622d4384708d50e19c21d9092a1c304c11c5394385d88a50e2a8a314384518850e100a3e43860282c925c8715451b21c59144c871f431d21c25f43d252a438f888c90e150222438fb28f10e1a620d209621c586468870a191221c24a45905384386008a10e40863043849483502408708a31fc1c5eac5f073b831bc1c7eac4f0717e315104ee0e2f9a2b8384518ce0e2f56238386358f60e3cd62d838fd58d60e14d6258384b58e60e2bda29838ffd8c60e2d0e2183847d8fa0e18da2e838f7e8da0e12fa08e29341c3004750715451541c5f34650708c91141c555c79071f59040c4b20e3cd20d409a41c5514490715571c41c7d64558128838aa28c20e114620838af58fc0e3fd62f038fd58dc0e12d62703853d8ec0e130e2b0384e68cc0e10a608e29181c2ec47a07089b1681c2a6c6a071fab1281c29ac720715eb1481c79ec4b51310384e485ba2420708631f01c764c5c07170505624d80e2d56260384318e80e3b26387c9501c5c0c178532038f918880e3fe63c0384058b00e12a634038ea98900e1a56380385558a00e3f8630038ac98e70240070b1115fe4fff63baa2ffd8b8887e426ffb0bcd13fec332c77fb172b15de4aff617fe33fd8eb988ff615e63dfd8b158b7725bfb1db11afec2f344bfb1f231cfec2ffc53fb1fff18fec7f3443fb17651f7ec5e0c5dfb237d1b7ec5d4c4dfb08331d7ec32cc55fb1d73197ec2bcc45fb082b1e7ec5aac59fb1dab1a7ecad3449fb1d911c7ec75c451fb1e19187ec7cf441fb09091fbec78245efb0c591bbec7e644efb0c7d1dbec5d1456fb086319bec780c13c5237d8f918f5f62ffe2d7d8f858d5f61296257d84e58e5f62e56297d848a8c5f6123a217d8fe18f9f62f862e7d863e8d9f63b26267d859a8937274fb0801153ec2f3464fb0b53113ec59cc78fb0ccb163ec2a0468fb16e9123ec77241959387d8f018208a50fb171304714c1f6179a207d8f998fef619662fbd84a98def62ea627bd86958eef619962bbd995e85f0a677b1753066548ef610023dbd85a98b6f610e635bd8f85896f6199639bd975e8a6f614d231bd8540886f62eca3ebd85d2824525d7b0bcd1b5ec7d944d7b08691d5ec2454557b1da506564caf61a060cac915ec794c797b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x157d1cadc2b7c52b70c4f18adc324442b71dd50fc84f96e16462e5b8b918d96e2c86265b84518e96e2bc62a5b84718c96e3f7a225b86438f16e3f5609fa962dc5f3468b708a3122dc7ffc70b71779142dc25e460b70a79102dc20fc7f3715cf17cdc7cbc6f373cf313cdcaa6c77370aad15cdc750c67370b2311cdc2c1c7b37170716cdc7c1c6b371fab12cdc21ac73370a6b14cdc321c633715fb10cdc79ec7d371dcd174dc9a6c6d3717e3047149a6e11463a9b863187ef255370bb1194dc5514453717cd1e4dc228c59372e1b1a4dc2c1c493717071c4dc7c1c51371fab184dc21ac41370a6b1f8dc57ac5e371d7b1b8dc321c4e370a5b1d8dc79ec56373e73198dc31b4463715cd1e8dc77345a3717c51a8dc2a0c4a372c1b1c8dc238c5237164d188dc9d0442370c891f0dc57b42e712e1b8be68d86e1146261b85918e86e2e462a1b84a18c86e1906221b85418f08a78370a8306364b06e2fc608a29a0dc7a7418d9241b85e68e06e2dd2281b85748c06e1392201b84d4832b27fd7080117f5c2d4c6fd7167313f5c332c77d7356b15f5ceb8c67d716e911f5c2ba47bd71ec915754b7ae100235eb8f99897ae196639eb90b58a7ae54d631eb84a9887ae2ea63eeb85ce8bbae3d9236eb863989bae16a63aeb85748abae17520a809975cf3ac45d7175314754f3ae2ce62ceb86658d3ae6ad624eb9d718e3ae13520ae89475c20cc61d70cb31075c2e2c7ed7386b17b5c7c446ed7083313b5c2bcc76d7160b15b5c2e2c66d716ab11b5cad347ad735a316b5c7e145995356b85e6895ae2ce6396b86658a5ae75c6316b9881832b242d70bcd1f35c32cc5cd72a6b1b35c5d4c4cd709c91d35c332c19592a6b8f998c9ae1966226b84a98f1ae2ea62c6b86398d1ae1996246b9d7185ba270d71db11435c2ffc60d717ff1035c7ffc7f572b4d17d5c75c46f570c9113d5c5f846e153bab8f798aeae181631aa99d5c29e447571d851ed5c5aa45b570ae91ad5c31cc4b5709531cd5c5bcc53571ff318d5c2364157121ab84518faae3dfa2eab8b5e8daae509626ab84718eaae4c562aab9a6e8321a6557165b1155c241c795716830f1c4b2ae114634ab9f39892ae3dfa38ab85358a2ae2d7a30ab843e882ae2ab63f2b93158bcae14f6372b8fd589cae190e3b2b84718acae2e26332b8ebe88cae15263d2b85dc8b4ae3c6e352b8fab894ae2dae392b86488a4ae3b0a312b8b54884ae2cb23e2b85748b8ae11e6362b84a9831ca4c5708a31d15c573454570c931915c238c4457084d17994f0ae75c62c2b99f18d0ae3e96242b84658e0ae1996282b8b658c0ae12a6202b8ea98ff2e2ea62fcb85698df2e2fa627cb85058ef2e3b162bcb86798cf2e196623cb8b558f72e19a62dcb91258d72e3eae25cb9d65876c273973a8b04514a72e3afa31cb84718872e190e3ecb97998bb2e3f5636cb852689b2e14f615cc9d65cb32c55971f851965c75c445972b4d1e65c5f847c952ccb8ed88d32e3e4624cb85ff8e32e2ffe28cb8fff8c32e158a20cb8b828fd2e160a2f4b84318dd2e3ae2274b8f888ed2e3b222b4b8fc88cd2e3e32234b85ea8f52e2cfa0a5896a5c26245699354b8fff8952e5326083e9ca5c77fc52970a5d046f4c52e7d26087e90a5c76447c970c9114454b92e7a9a1e989b25c20044c971db11d25c5f8454970be11925ca90c3ae1224b84008f12e18c22d329625c2a4c1649344b9cc08912e197a3f8a9c25c293416f9284b84518c12e1926204b8b898f8b27f1717cd17c5c228c6f170c6d13c5ca62c77171fab15c5c57ac67170c8711c5cf8047b1708e316c5c79ec6b17164312c5c29ac73171f0705914a62e2c0e318b85838b6ca43170a6b1f45c59ac5d170a071b45c7bf44d170cbd1b394ea2e2b9a2a8b8ee68ca2e149a228b86268f22e111a2c8b97998238a69170919054c4922e17aa388b8f8887e4251170bff1845c5ffc41171fff1f85c5f4c5e171d8b1b85c2f5410a1270b85358ec2e17d62b0b8f3d8da0266171fd91185c23a47a171df31685c754c14e5350b84518942e3ff6390b86038a42e140e310b96808842e3f563e0b85358b82e2cd6360b86338982e190e3a0b8f838a82e12f6320b8b918882e16463c0b8ae68b02e3b9a340b8f898f6ca4817167b1c05c79ec5017086b1805c29ac401715fb1ff9c7c1c5fe732f30b914dfce100227f385e68efce2f3a2bf3862e8cfce12c223f386568f7ce3e962df38b658d7ce12a625f385698e7ce2fa629f386398c7ce16e621f386698fbce11d22ef38f548dbce150226f385f08ebce3b222af38ecc8326265e717cd1179c7bb43f793cf385d88b3ce2a8a34f38451893ce2eb238f39f398a3ce14d630f38f83883ce2e463f7398b98bdce3ff63773850389dce44e63b738fd58adce2cd63373854288dce17c63d738af58b5ce190e357384bd895ce1012397384718a5ce2c9a15cc98b9c7bf442e70abd1b394f9ce3cf62e739e49877326ce717cd1339c5dec74e71f071539c31b464e71f1d0591489ce2a8a3c7384518b1ce3ff634738603891ce140e38738fd58a1ce14d630738b35881ce190e3fb38f838bece2db637b384bd89ece2e463bb385928aece2b9a33b38ee688ece2d263db38ef18238a5b671e830b914d6ce17fe25b391c98569a73670bff14d9c56fc636709bd0f87486ce18ca0c949f59c5f345d6708a31b59c5ff44d6717230eff4eace2f9a2ab3849e8228a65671fab058348ace2a8a3cb384518b2ce14f634b38abd892ce3f5638b384b58a2ce190e30b38f6d882ce11c63f338b4282c925e670bb11b99c321c4e6709871d99c7eac5667096b1999c29ec46671feb13c94f4ce191a08089699c5e84150135338624894ce2d26393393a08a4ce151a08e29899c2ec4426708a31f19c204c5c6716891b19c238c4c67164d13a04e8ce3e462a3384518c8ce1a7a223391e98f0ce3dfa2c338ffd8d0ce140e24338fd58e0ce2cd6283386438c0ce12f620338ee68ff4e161a2fd38bf18df4e11c627d386098ef4e10c62bd384818cf4e1a0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x205796f38fe5e1a1e2f978b308de5e5e2e2797841f8ee5e652e3d9695cbcf9946ce533978bce88e5e18ba0cac9ecbc228c5b2f2e971acbc7eac4d2d25978fc88e65e2fa6299784a98c65e151621978f458fa5e132a0b54974bc27ec6d2f0b0717f949a5e190e3a9784718aa5e48162d5a994bcf25c452f2c1b0ee64f25e2f9a2c97853d8d25e3cf624978fd58e25e14d628978ebd8c25e3e0e209786368fc5e11061722978bc20046e2f1db1138bc7c8c762f1fff158bcb7ac662f3feb118bc5d4c7a2f0833168bc2bcc6a2f160b128bc5aac722f35a3148bc9f9c622f2ce7108bc313c7c2f0a5d170bc879c6c2f0ce3130bc218c742f0845150bc2b14642f0b05110bc75c4782f1f11160bc7644682f0be1120bc7c64702f0899140bc7e64602f16e9100bc7aa47fcf0c7317f3c2a046fcf09530f2949f9e2f9a3be79f398af9e14d633e78bbd88f9e18da3de7845e8879a5bcf15451af3c5f344bcf17591cf3cf9cc53cf0a6b18f3c2af466a521e78be68fb9e3ffe2ee798738db9e59ce26e79f398eb9e14d62ae78bbd8cb9e18da22e7855e8e39a79cf32eb06274b39e2a8a34e78fff8939e2eb238e786278a39e65d60d0e9873c551441cf1f231fb3c228c5ecf1fff1bb3cee9c4ecf17591db3c313c56cf0d0f19b3cb7ac46cf3feb1eb3c5d4c5acf08331ab3c582c4acf16ab1cb3c849c52cf35a318b3c2b7c42cf3fa71f33c238c5ccf0c131b33c75f44ccf0c4d1d33c218c54cf15cd1933c5c1444cf0a7b1e33c2b1458cf1fab1a33c7e1448cf1e3b1c33c22ec50cf2b4d1833c2e5440cf09110f6a4fe9e190e2fa78fd58de9e14f627a78bc685732774f0bb115d3c5f34674f08a311d3c7ffc7b4f3e7316d3c7bf46b4f0a6b12d3c596c734f177b14d3c31b4634f0abd10d3c57b47d4f1eed1753c343c6d4f2deb1353cffac754f17531553c20cc654f1d731153c7dcc794f0af31653c582c694f16ab1253c76ac714f35a31453ce8cc614f15cf1053c849c7e4f0adf1793c75f46e4f08e31393c321c764f09871593c7eac664f096b1193c29ec7a4f1feb1693c57346a4f1dcd1293c2934724f27411493c5a24624f0c890b9c4849e3b623e278eea8b89e3f22362784288989e11223d4c9d13c3004544f15451913c5f34444f1f591e13cd84c584f3e731a13cd04c484f1efd1c13c29ac504f17db1813c7aec404f0bbb1fe3c5dec5f8f0c6d1be3c57b44f8f08bd1de3c5864578f081919e3c85c4478f1f211ee3c228c5b8f26c71ae3c57344b8f0a7b1ce3c7eac538f0c8718e3c238c438f1d7d1f63c5c4c5d8f1fe51b63c34d414e926c784518eb1e19262ac78bc68cb1e11c622c785be8f31e150e2cc7843582fea698f08011263c7d2c718f0ccb1463c5b2c618f09531063c5d4c7e8f0ad317a3c78cc6e8f0cd313a3c26c4768f0a8115a3c2084668f1fd115a648d1e2a8a3d478fff8b51e58b63547847b8951e3eb239479f398a51e14d631478fbc8851e2cf23e478abc8b91e3e0e3647841f8991e3e5e3a47970d8573a548f15451923c5f34448f1fff1e23c5fb4588f0aad1a23cfdec488f0ce31c23ccbec508f1ebd1823c343c408f15591fc3c313c5f0f35871bc3cb16c4f0f08f71dc3c7d64570f3e7319c3c7bf4470f0a6b1ec3c7de45b0f3673041f4d61e1002258786008e61e2a8a29878be68c61e3ffe218793038fa1e11ee2e878fac8da1e6c2626879f398ea1e68262a878f7e8ca1e14d622878abe8f21e193a2c879b398d21e15be248794e08e21e14322887840c8c21e107e20878b2f8fc1e3b422f0784e08dc1e2dea27079aad8ec1e3baa2b0786a08cc1e2fa6230784198f41e3f822d0784a98d41e2ea625078f298e41e3e96290786998c41e3e16210785408f81e72c62e078ad88d81e11820b149303c7ffc740f28071503c20fc640f3e5b1103c2c1c780f1f071603c7eac680f0a6b1203c57ac700f1e7b1c7d4a01e2cc2300799758801e14ba3ffb8b7a8bfee3e4637fb8fff89fee6ad63bfb90b58afee2ea633fb841988fee15e63dfb8b058b7ee2d5635fb9ad1897ee10c639fb86278a7ee108a31fb9031887ee3f863efb86958bbee3e5636fb84a989bee11a63afb8fa58abee3ce6241a997dc7fec45f70a071e7dc7eac59f7166b1a7dc57ac49f7097b1c7dc573451f71dcd187dc2a3441f7084d13a04fdee3ffe2f7b95bd8ddee3ef2277b989d820fa76f73b4d06034adee2a8a337b845188dee3ffe3d7b9cdd8b5ee3ff6357b8603895ee140e397b8fd58a5ee14d6317b8b35885ee2bd63e7b86438b9ee3e0e367b8b6d899ee12f63a7b84718a9ee2b9a327b8ee6889ee2d263c7b8f898b1ee189a347b9899891ee1646387b856f8a1ee164a307b841f881ee3cb23fbb8fac8beee2eb237bb847b89eee189e3bbb86878aeee2cc233bb9ab588eee19223dbb99758b6ee2ea635bb8eea896ee10661f909cddc5514537717cd18ddc228c43771fff1f5dce4ec5d7708f71b5dc7d644d7736131d5dcd04c55771efd195dc21f44577157d1e5dc25f459770c9d1a5dc2b7c497708e31c5dc313c517729c1185dc286441770c911f9dc321c5e7709591b9dc597c4e771da11d9dc7eac5677355b199dc775446770a7b1e9dc5f4c5a7715cd1a9dc254c4a771e8d186d4e4ee3ab2293b8b308f0ea627708a3109dcf3cc7c773e5b171dc2c1c6c771707131dc7eac7477086b151dc321c647715fb111dc9a6c11c53c3b84518b0ee4876343b97ad8238a487715451c1dc7ffc50770c87181dc7eac407709db1fedc7f6c5fb70a7b1bedc27ec4fb715cd1dedc7a3457b73edb19edc597c47b735db1eedc7bf45bb717590fde4d76e180225db8be68e76e113a29db864a8c76e2d2a21db8ae0879927db71545176dc7ffc6db71fbd136dc5d6475b71efd156dc21f465b7157d116dcd56c79b70adf166dc313c69b717d3126dc775471b70c91146dc254c61b70a8b106dc7a2c7eb709950faa4bd6e2a8a375b84be89d6e3dfa3b5b8bac8ad6e3f7a335b8afd88d6e10d63d5b8b3d8b56e3f1a15cc9aadc7ffc4ab7) (ReplayFast.packedGroup 6 0x36d7164fc20cc693f1d65124fc2d94713f17531d3e4a27e2a8a309f8be68827e3ffe3f1f85128bc7e3d8a371f9e0f89c7e107e3b1f8eee8ac7e11ba331f84ae88c7e3df23d1f847b8b47e18da351f8ae78947e3ab2391f8ebd8a47e2ef6311f8fd58847e14d63e1f853d8b87e17d6361f8b438987e2b9a3a1f8ee68a87e48de321f856f8887e596e22b69e0fc5514583f1fff1a0fc2b0c483f3eef1c0fc23dc503f2301180fc33e4403f16f91ff7c75ec5fdf177b1bf7c7cbc4fdf15cf1df7c5bd457df1fab19f7c29ac47df0a7b1ef7c2fac5bdf16871af7c57344bdf1dcd1cf7c7a3453df0b0d18f7c91bc43df3837056f4fbbe2f9a2eef8fff8dbbe2ed226ef8eac8ebbe70de2aef868e8cbbe2e3a22ef858e8f3be76de2cef8ae68d3be14f624ef8fd58e3be3c7628ef845d8c3be65ba20ef85ca8fdbe3d7a2f6f866a8ddbe1a1e276f975b82b7a76df1fff15b7cf5bc66df178d056f48dbe3ca60a809eb7c228c5adf1fff1ab7cb2dc4adf2eb71cb7c343c52df1ebd18b7c7e3442df08e31f37c2a1c5cdf16871b37c21ac4cdf0a6b1d37c76ec54df1ebb1937c34d444df08f51e37c25d458df17d104d84d1be2d520c4e9237c803c1145386f8be68a1be19da23ae9837c76c440df2deb1fd7cffac5f5f1d711bd7c5d4c4f5f0cd11dd7c2c14575f17e119d7c7acc161123af8be68f6be3fba2daf86368d6be2df625af8fd5875ea735f08a314d7c7ffc635f165f10d7cbcbc7d5f20411757c75ec6d5f177b1357c7eac755f0a6b1557c29ec655f0beb1157c5a1c795f30af1657c5734695f1dcd1257cc3ec731d38af85d88a2be6a6608a29857c5514415f16491f97c79244e812f2f8aa28dcbe3ffe272f92178ecbe18f22b2f936b8ccbe2c92232f8f248f4be3c4a2d2f93a08d4be2bd6252f85f58e4be16f2292f8fbc8c4be2cf2212f8abc8f8be3f562e2f85358d8be11ee262f841f8e8be3e5e2a2f8ae78c8be1136222f8fed8f0be160e2c2f86358d0be531e2e1a9217cd53c705f15451417c5924605f1e491017c28947f9f1e2517e7c9d046f9f15eb13e7c2fac779f1feb15e7c7eac679f0a6b11e7c25ac7b9f089b16e7c7f6c6b9f1ffb12e7c2c1c739f0c6b14e7c5dec639f098710e7c7bf47d9f328f1767c5f346d9f1fff1367cc33c759f0c6d1567c27b4659f0abd1167c7bb4799f1e951667c343c699f17231267c85c4719f083f1467cf39c11ed30cf8be68833e11463f4f8fff8bd3e155a374f94c789d3e12fa3b4f9b398ad3e189e334f847b88d3e11c63d4f841f8b53e3d7a28e69aa7c55144a9f17cd1ca7c9b5c529f0c2518a7c2f14429f3e731f27c29ac5c9f0c6b1b27c7e6c4c9f165b1d27c576c549f0c3b1927c5dec449f1f071e27c93dc589f0aad1c274d13e3f56244f853d87732709f0c011427c5f34609f3f8f1027ce76c3df93f8f8ffd8be3e140e378f8fd589e3e2cd63b8f8af58ae3e190e338f84bd88e3e2b9a3d8f8ee68b63e61f6258e9ac7cd68c1045258f84518e63e3f1a08e294c7c3004631f17cd10c7c85c47d1f1e951747c5a546d1f1e9d1347c2794751f0c191547c2f041a81328f8fff8d23a451f09e506a04f23e3ffe2c8f92478d23e12b20c4e9247c5514711f1fff1447cb2dc611f290f1047c23dc7e1f0cf91787c5be46e1f09f91387c7cbc761f15cf1587c20fc661f16f51187c56c47a1f09b11687c2b446a1f08d11287c20c4721f0a3114404a43e2a8a310f8fff8843e5fee3e0f955b820fa5c1f09531b07c23cc2cb1260f84518e83e2afa2a0f8f7e8c83e3ff6220f85038f03e3f562c0f8b358d03e2bd6240f86438e03e12f6280f8ae68c03e3b9a200f85268ffde189a393297fbc228c6fef1fff13fbcbadc77ef0d0f15fbc7af467ef31f711fbc57347bef0a7b16fbc25ec6bef1fab12fbc59ac73ef0c8714fbc281c687531f78451887de3d1a3ef78fc68bbde11c636f7864389bde3f563af784fd8abde3ff63eda997bc559445ef17751e7bce2f459ef08911a7bc26346dad24f78be68e3de18da28f7845e8c3de180220f78be68fdde11462f778fff8ddde47ae277796f38edde3dfa2b7786878cdde1a7a23778af68f5de3dda2d7784f68d5de2ab225779deb8e5de7b6e29778b2f8c5de3d2a2177864a8f9de42e22e7784508d9de11ee267786a08e9de3d822a7795db8c9de2b9e22778f028f1de2d922c779fdb8d1de107e24778f118e1de3c862877863a8c1de11c620779555857327f6f3feb17dbccbac6f6f175313dbc75cc776f1f731a454aede2a8a33b7847c88ede2db20b389edbc7ffc5b6f2f371adbc23dc4b6f1fff1cdbcfcdc536f0adf18dbcb2dc436f26b71f5bc20fc5d6f2deb1b5bcd15c7fd526b78aa28eade3ffe2ab78f7c8cade2b9e22b7867a8f2de3da215b0965bc78cc696f0d33125bc254c716f1753145bc794c616f1f33105bc20cc79853f37949b8228a5e6f15451b9bc228c4e6f1fff1d9bc33e4566f16f9199bc27e4466f1f2f1e9bc573c5a6f083f1a9bc78144a6f21371c9bc2b7c526f1d7d189bcfe9c11c521378fff8f8de3baa2e3786278d8de192226378ec28e8de3f222a378be98c8de1866223784a98f0de11a62c3786558d0de3c1624379ad182b12706f3819141bc78c4606f0843101bc55947faf09b117ebc7ed46faf1e3313ebc254c2c953bd78fff8af5e3b4233d78f4a8875a47af08a31eebc7fec5baf0a071aebc7eac4baf166b1cebc321c53af097b18ebcb56c11c521d78f308597a7daf1fff176bc3244189d36d78fff8965a4daf15451d6bc228c55af1fff196bca91c45af23471e6bc915c59af1ffb1a6bc301c49af0a071c6bccbec51af1fab186bc29ac41af166b1fabc57ac5eaf0c871babc7c1c4eaf16db1dabc25ec56af08e319abc573446af1dcd1eabc5a4c5aaf0c4d1aabc7c4c4aaf31331cabc2b7c52af0b2318abc2c9442af083f1f2bc79645caf1f591b2bc5d644caf08f71d2bc313c54af0d0f192bc598444af2deb1e2bcffac58af32eb1a2bc88f4424d24578fff8e15e744e2857847b8c15e3ab2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8152110c8ebcf84317ed2e10d5084d8431fc32610c244ce8432063062755086179a64218695910863e56782184a99608611a668218fa5920863ce6316ab810c7ffcbf0150218fff98086bf024021840a9ff0693825fc185a69bf062f1a4fc184009df06179a57c1845199f063ffe47c1856f9ef06596e5bc18fc69af06109a4bc184719cf062b6253c184d898f06190e43c184c39f7062da25dc18fd59b70612d64dc19e1e9d706103655c18ff5997062c4245c193a09e706150259c1a8a09a7062c3a22bca4e0c2004e3831fff28e0d4b04c3830adf20e0c7754fd832cb72f60c56c4dd8309b12760c3344ed8316d12b60cf0f4cd8316212360c2a04f58328812d60c794cd58308912560c254ce58317d30fc854b062efa62c18be690b0611467cc1a4609730611c66cc18543933063d0e74c18435953062cd664c1865d91306167678c185ca9630619da68c19eaf88eba918317cd3860c304ca1837f41143758306164a40c1842489342fe8315452fa0c5f34de8317ed27a0c2c74ee8363412ba0cf774ce836b4123a0c2c94f68332dd2da0c7eac19b56b418aa292d063ffe73418b2294d0668de1f2eb1a0c2f3486831f233ea0c31ccba831e7336a0c254c9a8308d33aa0c7d2caa830cab32a0c7cac8a830cad3ca0cd68cb283086334a0c580c1045494184119c5062d5635a2a8a0c2004c2831fff20a0c2b7cfc831dd52f20cb2dcdc8315b12720c26c4ec8317512b20c5b44cc831e892320cf0f4f48315e12d20c5884d48308512520c88f474f972418aa294906114662418fff909062d0a7c418409971063d0a6c41868793106139a744193a095106149a276eb220c343c88832deb3c20cffacb0833efb3420c5d4c908308333820c2bcca083160b3020c5aac808335a33fc0c818c3f855f818f7a8597adf031fff27c0ce6bcef0308152bc0dc604cf030c7923c0dae04f7032cff2dc0c2de411ed6b818be692e063ffe738192ff94e064dae6381985790e062bd67d818fbc976062cf26d818abc936063f567581841f956063e5e65818ae7916063ff6798185839660616466981970d926063e3a1efcb8c0c5514a3031fff30c0cc7fc830325ff3f40da004bd030a253740cc2bc9d0315eb3b40c77acad030beb3340c7fac8d031fab3d40c21acb5030a6b3540c25ac9503089b3940c29eca5031ffb3140c2c1c85030bdb3e40c76ecb903177b3640c261c99031efd3a40c21f4a90356013240c20fc890316f53c40d3804b10308f73440cd23c910317cd3840d8204a1037d01063658206114640818fff9fc066ab65f018abe9bc0612fa4f018be99dc06189e5701856f99c0611c6470184a99ec063baa5b0186489ac062fc64b0185459cc063d165301856698c06132a43018f4687d52fa030c012e80c5f34da0308a32680c7ffcea030aad2a80c22f4ca0315ed2280c238cf20316192c80c2064d2030c932480c75f4e20317132880c7c84c2030adf2080c7f94fc032cb72f00c26c4dc0317d10aba538063ab27601852e99802ac032b970be6598062f9a460184519e8063ffe5a018b7a9a806d8024a0184719c8063afa520184be9880615be420186369f0065d6e5c01855e8343ad80317cd2600c7ffce8030ce32a00c7af4c80308bd2200c343cf0030c6d2c00c5fb45ff568018aa2920062f9a70018fff940064dae60019f3990006178a3fff85358bffe18d637ff8fcd89ffe2cb63bff861d8affe2ef633ff8f8388ffe49ee3dff85568b7fe4c1e35ff9e4782b7a4bff15451cffc789453ff0c25136b4c7fe3ffe21ff8ace8fbfe513e2eff967f8dbfe65fe08f6937fc5f3475ff08dd157fc257418d932ff8fff88bfe40be3cff96bf820fa59ff15451a7fc8c0449ff1f591c7fc75ec51ff177b187fc7eac41ff0a6b1fbfc336c5eff0a7b1bbfc2fac4eff16871dbfcc2bc56ff15cd19bfc773446ff31331ebfce2bc16492d7f8aa28d5fe1146257f8fff8e5fe2ed2297f8eac8c5fe4b7e217f8ae28f9fe615e2e7f8af58d9fe3bd6267f8ff58e9fe3f562a7f84358c9fe12d6227f853d8f1fe3b0e2c7f84c38d1fe4f7e247f856f8e1fe7f7e287f84718c1fe189a207f8ebe8a8fa7f7f08a317dfc5f8c6f7f178d056649efe11463bbf8fff8aefe5d6e33bf868788efe5b7e3dbf8f5e8238a5b7f1f8d1adfc5df4547d25bf8aa28e6fe114629bf8fff8c6fe4abe21bf946f8fafe15be2ebf8eea8dafe596e26bf975b8eafe65ee2abf86878cafe587e22bf8b628f2fe2d0a2cbf85428d2fe617e24bf84268e2fe3f1a28bf938989d02617f17ff105fc7ffc7e7f15cd179fc29ec6e7f22b3139fc7eac767f0c13159fc57ac667f1587119fc9d047a7f0989169fca8fc6a7f087d129fc313c727f0c91149fc7e44627f17d3109fc254c7c7f0a8b171fc7a2c6c7f0b4b131fc2654747f1d8d0faa4a8fe2f9a323f8f49888fe19da3c3f858e88eba587f15451a1fc228c487f1fff1c1fce77c507f15cd181fc29ec407f157b1fefc7eac5fbf096b1befc321c4fbf1edb1defc2c9457bf1ebd19efc238c47bf16451eefc313c5bbf1f2f1aefc32444bbf16a91d1e4e77e3f1a29df8f5e8c77e2f9a21df84518fb7e11c62edf85438db7e2d0e26df84358eb7e14d62adf8edd8cb7e3d7622df869a8f37e11ea2cdf86768d37e475e24df8b8e8e37e163a3c6e946fc5e3441bd30df8fd5857aa41bf17cd1fafc57345ebf0a7b1bafc7eac4ebf1e3b1dafc22ec56bf1d7b19afc2e5446bf3ac91eafc5f345abf0d1d1aafc5c7419a9255f8aa28e57e3ffe295f8bac8c57e19fa215f86878f97e5d6e2e5f9ff58d97e15be265f8ba98e97e2f1a2a5f8ae68c97e14f6225f8fd58f17e11d62c5f8f1d8d17e1176245f85ca8e17e3daa285f92688c17e12222d4a902fc5f347f3f1fff17cfc77746f3f08dd13cfc2574773f08f715cfc31b4673f1d5911cfc75ec7b3f177b16cfc7eac6b3f0a6b12cfc29ec733f0beb14cfc5a1c633f30af10cfc57347d3f1dcd174fc7a346d3f246f134fc2b7c753f1dd5154fc313c653f0c91114fc7e44793f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fd18ba99df46106657d1865999f462d5647d1a4e89ef4610a25bd18fc89af4679864bd19ad19cf46112253d18f2998f46104643d18eb89f74612a65dd18b019b74612064dd18ef09d7463b6655d1863999746185216e8a2e8c7c2cf3a30d152ce8c7594d3a30b651d3e527463b6271d18f9194746106661d18659907462c167ed18b5597b4610a26ed18fc893b466b4676d1843195b46112266d18fe191b4612267ad18eb896b463c120ac4b568c34ac95a324b70b955cb46df0252d1a2a892542c5a31db12168c5514f9a31f232e68c7ffcd9a317592668d2d44e9a30c4f2a68c343cc9a317b12268c2c14f1a317e12c68cb7acd1a33feb2468cfbece1a317532868c20ccc1a31f732068c2bccfea3160b2fa8c5aacdea32b4d27a8cd68ceea31fc32ba8c208ccea3206323a8c2114f6a30b992da8c218cd6a316e30f4c52d463b6273518aa294d463ffe63518bac90d46189e7d518687975467df66d5196f5935467fd675518eb8955462ea665518fc2921028aa31fff3ca8c5e34b2a30adf34a8d4c44bf0149518fff9c546bf0251518aa2985462f9a415184519f9463ffe5e51840a9b94686224e51a9889d94615be5651ad2899946d22246518f629e946c6c25cc0ad28c5514d4a308a32528dfa44e4a330af2928daa44c4a31ec52128de144f8a31fab2e28c78ecd8a308bb2628c321ce8a315872a28c2e54c8a308e32228c75f4518178518be696146114668518fff9214618b670518ffd941463dfa60518abe901463afa7f91869e97e46189e6f91847193e462d0e7791853595e463f3667918bbd91e4618da7b918af696e463dda6b91855e92e461a1e739196f594e467fd663919f7d90e46a0227d918ba9976462b626d918419936463ae675918fb99564615e665918b05916462d5679918ba8966466b46699195db926463f8671918411946462b9e61919031906462bb22352bf48c57acbd230beb3748c7fac9d231fab3b48c29acad23096b3348c7fec8d23177b3d48c261cb5234e010f7e5aa462a8a4a918be69ca46114652918fff98a46c12242918fd59f24619b65c918ffd9b246164a4c918f7e9d2462b0a54918abe992461526449184719e246189e58918b439a24614d648918bbd9c24618da5091855e99102c1230bb12048c5514fe2308a32f88c23acde231e3b2788c22ecee230c872b88c2e54ce2308e32388c75f4f6231efd2d88c7b54d6230a072588c59ace62316db306054c4683820800b188d2b043ca54311a2889f446da225d11985795442da230beb2688c29acea23177b360055446114665118bf1827328a230a7b3c88c7eacb2231d7b36005a4462a8a49118be69c4463ffe5111bc08984462b8a411184669f846615e5e118ef59b84617d64e118bf59d8463fd6561184359984614d646118b359e84612d65a11865d9a8463b0e4a118bbd9c8461676521184c3988464082421191809f0464dfe5c1185ca9b0462cbe4c11847b9d046107e54118eac990464f7e441191af82b7af0231fff2c08d7f84d02309f5041f520466c9a70118618826c2a0231e333008cdbec1665401184699ff863ce60ae8aff0c76c4dfc3154527f0c7c8cefc308a32bf0c7ffccfc30ac323f0d9684f7c316052df0c5b14d7c37fa125f0dd184e7c37a6129f0c23dcc7c348e121f0db384fbc3165f2ef0db984dbc30adf26f0c3134ebc30a4d2af0c238ccbc3098722f0c25acf3c31feb2cf0c9d04d3c30c0924f0c2a14e3c3088528f0c343cc3c315cf20f0cb7acfdc33feb2f70c5b24ddc31d712770c5d4cedc316e92b70c75cccdc31f732370c582cf5c316ab2d70c79ccd5c335a32570c234ce5c30ac52970c7cacc5c30c452170c8d4cf9c308232e70c5b8c10c56ce1866e93386408274e18ebd953862ef664e18fd59138614d678e184fd9638617d668e18b439518291c30bb13870c7ffca1c35f613070c597c81c320413fb0dad843af55f6185d89bd8611464f618fff9dd86102a5761b73099d8615be4761b1b09ed8611c65b6186439ad863f564b618fdd9cd8614f65361a03082732c6c317cd21b0c75f4fac34561143757586100e6d6185039358610d675618b359558610f6656184bd921828ac317cd3cb0c5c74b2c30b1d34b0c7a4c92c31d8738b0c2e1ca2c3086b30b0c59ac82c3093b3f30c2aecbcc30b95066a5b9862a8a4e618fff9d9865d6e5661965b999861a1e46618f828cadaf4c323012d30c2b74d4c31d7b2530c5dece4c31fab2930c29acc4c31fbb2130c29ecf8c309fb2e30c2facd8c316872630d518490c174618ff18228aa8c315453230c228c88c308e33c30c5934b0c327413430c2a143f79486185d89c1861146506184e698186102640618b4485a32ff4315452fd0c228cdf431fff27d0c5564ef431d592bd0c343ccf4308f723d0c5a14f7430a852dd0c8c04d7431d7b25d0c5dece7431fab29d0c29acc7431fbb21d0c29ecfb430beb2ed0c5a1cdb43274126d0c238ceb43164d2ad0c5a34139965a18fff91686691e79a185d8966862a8a69a18451926863ffe71a1a4909468611ee61a191809068617ba7ea1856e97a863af66ea185bd93a862ef676a18b2f95a863f5666a1843591a8614d67aa18fb596a8610366aa18ecd92a8618b672a1866d94a8614f662a184fd90a8619d67ca1865d9728617d66ca18acd932861a7674a18b4395286164a64a185ca91286ce4278a18471962862d2668a18f2292286152670a184e69428649a260a1868c902864e827f21854497c8615be6f218fde93c862b327721965b95c86145232b6b390c2ec48e4308a33d90c7ffcb64309913590c7af4964315e33990c5f8ca64309cd3190c3124864327413e90c5e34ba430adf3690cb2dc9a4315b13a90c8adcaa4317513290c573c8a431e893c90c5ce4b24309290f085a4866b461fc2a490c5f34e2431f232890c7ffcc24317692090d4084fc430ce32f10c7af4dc430ced2710c343cec432deb2b10cffaccc4317532310c20ccf4430af32d10c582cd44316ab2510cd68ce44308632910dc084c443) (ReplayFast.packedGroup 6 0x69c98f429272641f61eccb8e4cb2dcce9151c98aa2987263ffe41c9a3849fb26ed925ec9863c9bb2613f24ec9bdf8823daed9317cd2b64c7ffccd932cb72364d0424f59377092d64c23dcd59367492564c2c1ce59308872964c7eacc593166b2164c5eacf99315eb2e64c75ecd993169b2664cc2bce99359492a64c5864c9930a192264c57b4f19308012c64c3004d19317cd2464c7ffce1930c6d2864c25a4c19315692064c7cbcfe930d412fa4c59e4de930b4127a4de824ee930cf52ba4cd134150167498be691d2611467b498fff96d262e466b49859192d262a86734985a194d263c8663498f9790d262cf27d49a2a49752618da6d498bbd9352614d675498b439552611c6654986418cada8a931fff3ca4c2a0c656d59498be69a5262bd64949858d9c526133651498bcd985263af64149867d9f926190e5e49bc249b92618da4e49ad249d9263c865649a52499926164646498b4d9e9262cd60886ad24c228cd49308bd047152926180272498aa2949262f9a62498f219092616467c498f839712614d66c49856d93126164a74498b22951262bda6449840c911263e420b68bc24c2ec4b09315453424c5f34909308a33824c7ffca09317ed3024c2ab4809315433fc4da024bf130b2337c4c5c1c9f131f073bc4c21acaf130a6b33c4c2e6c8f130a5b3dc4c57ecb7130adb35c4c79ec97130b2539c4c5614a713688931c4dba24871316d93ec4da624bb130c6336c4c7e349b131e453ac4c7b34ab130d1932c4c9d048b130a893cc4c7ef4b31357210acc5a626114649898fff9c62611c65189995b9862619064189849c9fa262ea25e89867a856c2dd130c012744c5514ed131f232b44c228ccd131fff2344c7ce4f51309692d44c5914d51308192544c313ce51308e32944c2704c5130ce32144de824f9130d412e44c218cd91342092644c7f04e91317e52a44c59f4c91317532244c2674f11308732c44c29a4d21168898600922263ffe70898b3c942263e5e608984b49022610327f0984e097c261a826f098bf293c263efa099cbb84c2de4f7e15709859199c263a862e1aa384c7ffcf613083f2d84d3424d6130bcd2584c5bd4e6136d712984c32b4c6131d652184c3454fa130b0b2e84c92dc3e156d098ac18218a9a136ad13a84d0424aa1335a33284c7de48a130d033c84c23d4104559098bd282a02d2131fff2484cd56ce2130c4f2884c5f4cc2130c9117075042619567e098b55978263d566e0984a9938262ea676098569958262fa6660985a99182615663cc2bd04c7ffcb4131e533504c254c941317d33904cbb5c3f2152098b218238ac4130b050eb85082610667c0986598f30ab8131e533604c554c981309533a04c754ca81317d33204c7ecc88131f913c04cfff4b0130c9106345a0262f9a480984519c026113650098b4d980263f5640098b359ffc63af65ff186439bfc6110e4ff186369dfc6164657f18b9199fc62c8647f18af18238af7e31db12df8c7ffcd7e3176925f8d25c4e7e30b7529f8dbe04c7e315d521f8c78d4fbe308352ef8c597cdbe30adf26f8db5c4ebe35d712af8d43c4cbe3175322f8c20ccf3e30cb32cf8c2144d3e31f9124f8cf30ce3e3212728f8c2244c3e31e5320f8c7d4cfde31d712f78c254cdde308d32778c7824ede30a092b78c7784cde309092378c76ccf5e30c732d78c57ccd5e30b0b2578c212ce5e309f32978c7e2cc5e30ae92178c5ba4f9e364f12e78c2f34d9e31fcd2678c7594e9e31da92a78d8dc4185164f185e6913c6195a78f18bb6963c63eda68f18f0a923c62aca70f1849a826d2a1e308013078c2f3481e30b533fb8c59ccbee31f0b37b8c2ba49ee316e93bb8d6dc4aee30cad33b8ce9f48ee31f6d3db8c24843c295b7184009adc63aca4b7185d49cdc63c2a5371866082a02c6e31e1521b8c3364fae317350bec575c6672e0bccb6b8c7d2c9ae30ccb3ab8c5b2caae3095332b8c5d4c8ae30ad33cb8c5f4cb2e30cb334b8c334c798549718aa29c5c63ffe5171b258985c6107e4171be189f9c62c0a5e7185e29b9c62f8a4e718fe29d9c68ce256718ace999c6e862354aa338c5514f4e31fff2d38dd2c4d4e3165f2538da1c4e4e315d52938c20d4c4e30adf2138dab44f8e345d12e38cbadcd8e317532638c343ce8e316ab2a38d2744c8e31f052238cd68cf0e315cf2c38c240c104568718be6921c6114670718fff941c6df026071aff0901c6a6227fb1856f97ec6eb626fb18f7e93ec62afa77b18ebe95ec63fc667b1847191ec62d0e7bb1853596ec62ef66bb1863692ec6157a73b1868794ec65bd663b19ff590ec62ea67db18fb9976c62c166db18b55936c683622436bad8c228cab631ffb32d8c281c8b635d613cd8c7eacb363166b34d8c3134936315eb38d8c321ca363097b30d8dc90411c541b18ed89fac62f9a5eb18f919bac611464eb18fff9dac62afa56b18ebe99ac6189e46b184229eac63f0a5ab184319aac63ae24ab186719cac611c652b18b4398ac614d642b18bbd9f2c618da5cb1869e9b2c6157a4cb19d498343ae9631e352a58c7bd4df0164b18fff912c6f26278b1a458962c62cbe68b18aee9c8c291630bcd3858c7ffca1634a313058c5754816308353f98c2b7cbe6345d13798c5d4c9e6308333b98c32ccae633cc33398c794c8e630cd33d98c254cb6630ad33598c31cc96630b0b3998c5b2ca66316e93198c345486630b153e98c7594ba631f6d06565b4c610024d3185e69d4c6135255318f54994c6195a45318ee482a02f2630bcd2c98c7ffcd263159d2498dc8c4e2630c5d2898c5e74c2630cad2098c7d2cfc630ccb2f18c5b2cdc6309532718c5d4cec630ad32b18c5f4ccc630cb32318c334cf4633cc32d18c2b7cd46308352518c27d4df0172318fff948c62cbe62318f1a908c63bea2f2ebe18c2b0cb86344313618c5674986329933a18c2974a8631e353218c7bd45e5d44318ed89e0c63ffe5831b1689a0c6e5a248318aea9c0c63c6a5031841a980c62cbe4031856f9ff465d6e5fd1b5689bf468ba2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcab3e6cc582cb9b30a81366ccd68c99b30b113a6cc2b14a9b31f8516a6593662f1a3e2ca26cc2ec4f1b315552c6cc7754d1b37d09246cdb5c4e1b31795286cdd064c1b31dff206ccfaccfeb33e2d2facc5c1cdeb31f0727acc21aceeb30a6b2bacc296cceb31f3b23acc34e4f6b309552dacc5a2466256b59860092d6617627359864d94d6615366359843590d6614d67d598b759756614b66d5985ad935663cf675598ee695566137a65598b4491566130a7959869c965663d8215d0b4acc2ec492b3161938acc226ca2b30a9b30acc5a6c82b31fab3f2cc29acbcb3166b372cc57ac9cb31e7b3b2cc221cacb315cd332cc77348cb309bd3d2ccfaccb4b31689352cc263c94b30809392cc5564a4b30a4d312cc2cfc84b31dd53e2cdf424b8b36d713a0c5b1663b424c598b0c9d166153654598f4d9916614d6445984b59e1663cf658598b1d9a1663b9a48598b2a9c1663d2a50598f308237ac0b317ff202cc7ffcff336c692fccd1064df330a7f27ccc25fcef331f272bccc229ccf330a9723ccc5a5cf7331f372dccc2dbcd733089f25ccc7cfce73309df29ccc223cc733155921ccdd664fb33155f2eccd4864db3316bd26ccc32f4cb317599851a9566663865418b2ccc5f348b3308a33cccc5ffcb3337c9934ccc58fc93331fd538cccb48ca333081930ccdea64833308e33f4cc75f4bd331efd374cc7fec9d331fab3b4cc75ecad330c6d334cc5a748d331e4d196e5ea662f9a5a9986439aa662d0e4a998fd59ca6614d652998ffd98a662ef642999e9187bf2f93317cd2e4cc228cd93317ff264cc7754e9337d092a4cdb5c4c9335a19224cd5c64f13308e32c4cc321cd1331687244cc7eace1330a6b284cc226cc1330b07204cc5decfe3374192f8cc2064de330c6d278cc75fcee33169d059155c662f9a6719845191c662ffe7b19ae8c96c6612fa6b198b8992c6618da73198ebd94c66e83263198fd590c663afe7d19858382c8aba330801368cc30049a3317ff3a8cdd064aa331d7f328cda0248a3308193c8cc7c84b2331e43348cc2c8c92330b07388cc7eaca23317ab308cccb7482330d413f0cc7a34bc330b41370cc253c9c330c913b0cc7e44ac3336d7330cc5f4c8c330b6517f35e8663b4a0b14ad0cc5ffcd4331619250cd05a4e43374190ebf548662ffe62198ed0908662c327c19969197066146a6c198f308557a9833171305915d06672c66628aa0ccb48cc83321710b0c510663ffe7819a1f496066144e68198b1a92066682670199f39940662d7a6019840c9006614d67fe98bbd9dfa2bfd37d0937f4c77549fd315650b0a5dfa62f9a57e9845199fa6197a47e986369efa6193a5be98f7e9afa678a24be98ffd9cfa62b9a53e98fd598fa6190e398ea1f4c3004fbd30bb12ef4c5f34dbd34ce926f4c58d4ebd334132af4cf9cccbd3081922f4c29acf3d32ca32cf4c596cd3d3177b24f4c241ce3d31f0728f4c2544c3d31d5120f4c5dc4fdd316bd2f74ccc8cddd308a32774c7fecedd308072b74c281ccdd31fab2374c21acf5d3166b2d74c321cd5d30b5b2574c25ece5d308e32974c2614c5d315cd2174c7c4cf9d30d392e74c2c8cd9d30cbd0b41533a63ffe74e98b6f953a62bbe64e98bef913a6184e78e98f0b963a6122e68e9861b923a614de70e9850f943a64dae60e98687903a62baa7f698f1a97da6106a6f698aac93da62cbe7769a3b482b7aaed32cb733b4c55e4456d476984519eda63ffe5b698ff19ada63cc24b69b6b89cda6a25253699cb198da6107e4369974b9f5a63f565d698bd59b5a6190e4d6984719d5a67dae55698609995a63f2245698be99e5a612a659698f299a5a613a6496985a59c5a682d25169840c985a6acd21618a0b4c5f34fcd3169b2f34da024dcd3166b2734c7bb4ecd308870b91559a6100266698600919a62ffe7a698554969a63e426a6986a0929a6168272698540949a616ca62698690909a66dae7c698b18971a63fa21d8cb634c551498d317cd3a34c7ffca8d316853234c2a1488d355a93c34c2ab4b0d36da93434c26f490d316df3834c577ca0d317df3034c309c80d30a273fd4c785cbf53091737d4c30dc9f530a6f3bd4c287caf5326d733d4c313c8f5315d53dd4c78d4b753083535d4c25649753165f39d4c2b7ca7531e6131d4db5c4875351293ed4ce58cbb537c29041f5b6a62ffe4da98fff9e6a2eb531743196e556a62ffe65a98fff916a6d35279a984de8277ab3536d711cb15a6a63ffe49a9b7549c6a6ed520a26a8d4c3244c3531f9120d4c3164fd5317d32f54c254c11e56ea98eda93aa6ad5276a98b1a8b79aad5317cd3354c228c8d531fff3d54c5b7cb55315df3554c5f7c95530c273954c785ca55309173154c30dc85530a6f3e54c287cb95326d73654c575499531e353a54c20d4a953165f3254c2b7c89535d293c54c7eacb15315eb3454c75ec91530c873854c9d04a1530c6d3054c238c815309893f94c29b4be530c133794c2f349e5317ff3b94c7ffcae530c4f3394c25648e530c913d94c7984b6536d713594c7e4496530cad3994c5f4ca6531d653194c254c865336d73e94c2d2c3b195d29844d9b4a6160e4d298b0c9d4a63b4255298fff994a6189e452984ac9e4a6a2525929965b9a4a6dae24929b3a49c4a672c6083ea894c5514c2531fff2094d4724fc530bc52f14c7f14dc5316c52714df424ec535bc92b14c20fccc530bcd2314c7de4f45316f52d14dac24d4536ad12514d0424e4530b152914c2db46b1d62298b43908a614d60c6abe14c5f34b85308a33614de0a4985317233a14c2c8ca8530be33214c550c88531e431e115e0a62f9a582984519a0a6160e48298f839c0a63f5650298535980a62bd640298ebd9ff26190e5fc98ac39bf263cf64fc9a2e49df2618da57c9847199f262a8647c984be9ef263f1a1e92ade4c228cd79371c925e4c2c1ce7931f0729e4c7eacc7930a6b21e4c57acfb930c872ee4c79ecdb9345c926e4c238ceb931f8d2ae4c790ccb931f7d196e517262a8a79c98451967261026) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47458f218238af68b17cd2da2d0fe4d68b5d4525a2c31b4e68b1d7b29a2c5decc68b1fab21a2c29acfa8b16873722575162f9a6d45845193516b28a75458b91955161646654585f1915163e3a79458b2194fe2b28b08a334a2c2c1c928b1f0738a2c7eaca28b0a6b30a2c321c828b0c073f22c7bf4bc8b1fe31b415b91611464e458ffd9d916160e56458f7e99916164646458ff18a1f2f48b21712d22d09e453816a458ed0929162ffe7245ae0c949162f9a62458bff9091663867c4596919711614326c458f30931162abe7445a13c951163fb66445861d911163f5678458535961163af6684586038cc8a908b17ff3822c25a4a08b0aaf3022c253c808b1e793fc2c761415895f8586009be1617624f858be69de16114657858fff99e168a0a4785bcfc9ee163ec25b858f709ae1613c24b858fc39ce16148e53858f6398e16178e438585139f616164e5d858b539b6162f4e4d858fd39d6163d02558585c0996162c6a458596919e6162d7a59859f399a61687f2498585359c61616d651858f5d98616177641858bbd9fa163e0e5e85869a9ba1618da4e85b0429da16d10a56858ed099a1614324685bd4c9ea16193a5a8584719aa1678a22d5aa542c23d4e909728584ac85d1aa50b08a33142c55f4850b1efd3e42cc944b90b1ed53642c7fec990b0c4d1a565d216179a5485b6b899216fa1244858eea9e216195a58859cb19e862d10b7b052442c209ce10b17472842c2564fe0960858633902166a16368abf82c7de4be0b0af53782d5c149e0b09b13b82c5f448ff15705869999c162ea6470594758d6caf60b17cd2d82c2644d60b08152582c5d84e60b0a192982dea64c60b0c9d2182c7a74fa0b6af92e82cc944da0b16d52682c5d1cea0b0c672a82c789cca0b0959212c514161802790585d8964162f9a69058451924163ffe710584c89441618a261058aa89041616a27e058bc3978163cce6e058ef393816102e7605848b95816112e66058acb9181618ae7a05852b9681613026a058bc0928162c6a72059691948162d7a62059f399081614d67c0585b59701618766c0585dd930162ef674058f8395016fbf26405a1fc9101618da7805a3fc960162c2e68058bb09201614327005bd4c94016193a6005847190016d5f27ff99e2897fe611ce6ff98f2b93fe62b9a77f984ac95fe6189a67f9a12c82c5a8ff317cd3dfcc228cb7f31ee535fcc25d497f3174339fcc7c74a7f308e331fccae4c3df943f98af685f32fbf317cd2efcc7684dbf31e6126fcc2864ebf316172afcc7a54cbf3169522fcc2fb4683579f98fff967e6b1f269f98b6f927e62bbe71f98bef947e63fbe61f98613907e63c2e7ef9861b97be614de6ef9850f93be64dae76f98f1a95be6106a66f98b2f91be615be7af9994796be63cc26cf8b57cc5f3495f308a3397cc5c8ca5f30b23317cc2f8c85f31ded3e7cc238cb9f3164306365b3e62f9a4cf98fff9d3e684b254f9841f993e62bda7c28a27cc31b4f1f325af0583563e62f9a68f98451923e62c6a70f98b5e943e6e6f260f99680903e673027f79865e97de63dfa6f79863693de612fa7779847195de6190e6779979991de63f567b79853d96de6109a15ccb5bcc256496f3155904075cde62f9a5379845198de613fa43798ffe9f5e610065d7986019b5e6174e4d79842b9d5e6176e55798af7995e62f3e457985df9e5e63efe59798ed69a5e612c64979b0bc9c5e63b425179b73c94162c2f34ab920bcd72e4fcf358792f3cc237cdcf33f23273cc7eacecf317ab2b3cc57acccf31dfb233ccd28cf4f30a192d3cd09e4d4f30c3b253cc29ace4f31e7b293cc301cc4f374790f7e509e618027c798b4a971e63d2a6c798ad0931e618ca0d40ba3cc2ec4a8f315cd323cc773488f316893c3cce12c1011587985d89a1e6137a4879b85c9c1e63f5650798bd5981e62bd64079858d9fee63cb65fb98add9bee6a7724fb9850c9dee6153657b98b4d99ee614d647b98b359eee63cf65bb984439aee62b9a4bb98ee69cee6b5723eb2a9dcc3004c7730bb121dcd9ae4fb730d412edcc2d04db73092926dcc58bceb7315792adcd46e4cb73168922dcc7734f3731e7b2cdcc29acd3731f0724dccfacce37316f5276c546e6176261b984c2906e610127eb985ad97ae610d66eb98b3d93ae62e0e76b98ae695ae6a4b23eb2b35cc30048d731ea13d5cc568412e95ab98b449aae6a4b20808a55cc3004e57309e9295cc2704c5734739215cc237cf9736cb92e5cc25643e9d6cb98600932e6e17274b98fd5952e62f5664b98add912e61a8278b98b90962e611420974b45cc2a0491730be104cc5c2e614f650b98583982e62b9a40b99f599fce684b25f398bc682cfade730cab279cc5accee7317732b9cc582cce732163121b51ce617627b3990b896ce65ce26b398bd592ce63f567339853d94ce62b9a63398ee690ce62d127d39842682022ba730bb1369cc5f349a7308a33a9cc5ffcaa731fff329cd81648a7309fd3c9cc5ff4b2731ffd349cc300c92730ba7389cc7e9ca2730857309cc295c82730bb73f1cc57bcbc73179f371cc2efc9c731f7f3b1cc76b4ac730a63331cc55fc8c731fdf3d1cc58d4b4736c59351cd20e4947308df391cda0e4a4732171311cc7584847317ab3e1cc7eacb8730aeb361cc316c98731d5b3a1cc29eca8731dcd321cc26f4887316893c1cc2614b07315d1069c5a0e669461618a41cc3004e0730bb1281cc2644c0730815201cda564ffb36b592fecc2064dfb31f2127ecd0f64efb31fab2becc75accfb30c5b23ecc756cf7b30a7b2decc7734d7b309bd25ecc5a24e7b3098529ecc34e4c7b31ec10bb050f6618027dd98bd59776616366dd98f2d937663c7675d986a095766168265d98b60917663d8279d98ae096766e3b269d98aac92766137a098eb8ecd1364a3b30b3f30ecd936483b31dff3f6cc7de4bdb316f5376cc26f49db3098f3b6cc2004adb30b69336cc7d3c8db317b93d6cc5f44b5b309b1356cc78cc95b30d33396cc254ca5b31753316cc794c85b3) (ReplayFast.packedGroup 6 0x16bd3f2ad6e54bcab087d372ac5fbc9cab1e6f3b2ac26f4acab1d8f332ac5de48cab0c0f3d2ac3244b4ab3ceb352ac296494ab175305795c95611465255a74a97a52c4ab08a3212ac7ffcf8ab08172e2ad3a54143d6c55860093156176274558fff95156a52a6455baca9115618a278558aa89615616a268558bc392156122e70558b1a94156ba8a60558b5e901567ce67f958f2b97e5614d66f9585dd93e56b72a7795858b95e568ff267958b0b91e5684b27b9584ac8239ab72b08a335cac55f4972b1efd39cac7feca72b0a0731cac7eac872b166b3ecac321cbb2b097b36cac238c9b2b0c4d0ae65d6563ffe5595b74a99656184e45958f0b9e6564dae5995a64a9a6562baa4995841a9c65615be5195af4a986563ab24195b6b89fa56bae25128af4ac7ffcc6296e95845193a562c6a7695be8a95a562d7a4f78b34ac5cbc8d2b084f3d4ac7f1cb52b0a17354ac337c952b090f394ac29e465d552958be698a563b424295a78a9f256ce2a5c95864e9b2562cc27894a64ac7ffce92b0c272a4ac785cc92b26d7224ac78d42cbd78958fff96256c62a68958b1a922567616709596919425614d66095850c9025618d67f15861d97c56894a6f158f3087dda9e2b16613b8ac759cae2b45052e9c59c563ffe4715be8a9ec56184e5b158f0b9ac564dae4b158f1a9cc562cbe531584b098c5611ee4315bcfc974e2fa2b16352e8acb4043df96d158bff934563ffe7515853f9545612fe65158f9391456114e7915854b964562d2e69158f9b9245616de7115844f944563e7e611584ef904569aca7e15ae9c978562ffe6e158f7b938563ab27615ad72958563ff666158603918563f567a158535968562f566a15864392856187672158f8394856adca62158ebf908562ef27c15ba0a970563b426c1584b093056894a155eba0ad6054a82b09bd320ac5ffc882b088f3c0accbac129d581585e69a0562ffe4815852e9c0569fca50158abe980562c7e40158eea9ff96dae25fe5a5d29bf96b1ca0caca7f2c5ffcefcb67e52bf2c26f4111d67e58aa291f96179a7be58f9196f9617fe6be58bff92f963ffe73e59ff594f965bd663e5aa1090f962ea67de58eb9977963ee66de58b0593796105675e58b55957965d6e65e59ad1917962c7e79e5856296796ddca69e5867192796190a71e58431947963f9e61e584899079646a67ee58ee197b963ada173cb772c228c9dcb08e33b72c5d0c8d3156e5845199b962e4646e585919eb9617c65208ad72c5ffcd5cb16612572d6d94e5cb40e52972c5754c5cb1fd52172c58fcf9cb6d712e72d75c4d9cb09bd2672c223ce9cb0b792a72d43c4c9cb17532272c20ccf1cb0cb31093563962a8a68e58bff92396139270e58ae494396111e60e58f8287f3a81cb0bcd3fb2c5ffcbecb5da537b2c26f49ecb1efd3bb2c223caecb157d33b2c27248ecb163f3db2db5c419595b658bff9ad962abe4b65851a9cd96ba8a536584de98d963afe436584479f596129e5d658bbc8cbaadacb16870471535962ffe7565856495596814a65658f7b915963ab279658b30965962ffe6965b8d292596bb4a71658aea94596146a61658fea905962abe7e658b1f97996dae26e65aeb893996974a76658ebf95996ef4a6665b632919962a8a7a658be69699611466a6584be929963e3a7265847194996164662658b4290996190a7c658b839719645261728b632c2ec498cb15453a32c228ca8cb09bd3232c7f8c88cb08e33c32c590cb0cb0b233432c2c1c90cb17073832c7eaca0cb086b3032c57ac80cb32dd3fd2c246cbf4b172937d2c22149f4b094d04045de96190e57a58fd599e963c3647a585839ee962e465ba5851c9ae96137a1728a5d2c5de4e74b50f129d2c5ba4c74b175321d2c31ccfb4b37e72104576962ffe6da5aea293696137a75a58f7e956963afe65a5869e91696111e79a58abe966962ef269a59fdb926965d6e163eb8d2c3004a34b08a330d2c5ffc834b1ffb3f52c201cbd4b0c073752c7eac9d4b086b3b52c29acad4b17ab3352c75ec8d4b0c873d52c246cb54b0c3b3552c7c1c954b6af93952c75fca54b17793152de294854b09c13e52d1294b94b155f3652c2974994b16f53a52c5ba4a94b63413252c304c444144a5851a92292f14b15452c52c22a4d14b1f050f9452296180270a58f4a942962d2a60a5863288a3a814b17cd3f92c5ffcbe4b6dc53792da9149e4b48253b92c75fcae4b43253392c557c8e4b0a353d92cc70cb64b2d233592de914964b21713992c2864a64b0c3b3192c327457c54325840a9f4962ffe5d25bc929b496ea4a4d258fea91492ea4b17ff2a92c7bf4ca4b157d2292d09642c7d79258ffd96496100e69258603924963f56712584359449614d66125845d9049619f67e2586439789612366e2585b593896153676258be695896114666258bff9189684b27a258b1f968963faa6a258abe92896f84a72258b4e948962d7a6225996e908963c9a08e2be12c3004b84b15453612c228c984b09913a12c2864a84b23f53212c2704884b17613c12c2284b04b099d3412c7c4cc38948258be69c0962ffe5025bda2980962baa4025851a9ff163faa5fc58aaf9bf162c7e4fc5ac629df16155a57c5b40499f16db8a47c58aa19ef1616465bc585839af163f564bc58bd59cf163af653c5867d98f16190e43c5b57c9f716eb8a5dc5914985c1adb8b17ff26e2c2564129d75c58600957162a8a65c5845191716ed8a79c5850c96716138269c586a092716114271c5af629471612fa61c58471907162d0a7ec58642832a2bd8b08a33762c26749d8b1fe323a25db16100256c5860099b162f9a46c584519eb162ffe5ac58ab49ab16193a4ac58b4e9cb161a8252c584a798b16168242c586489f3163fc65cc58fc89b31665ba4cc58be99d3163d1a54c584a9993166dae44c58f299e31616ca0a80ac62c5f34d18b5f452462c2c1ce18b1fab2862c75ecc18b15ed0636503162cb27f45bf5487e42be8b17cd37a2c228c9e8b17233ba2c2c8cae8b0be333a2c77b48851))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x744d84719513612fa6174b226c26f4889b084f3c26d7594121d584da9469a136e09a484d8b5e94132e09b1ef50fbb541361146604d98e1901369dea7f8d860097e3617626f8d8aa293e362f9a778d845195e3612fa678d8f8e91e36113a7b8d864e96e3611c66b8d840c92e361432738d864394e36150e638d8b4390e36130e7d8d84e0976363f566d8d84359363614d6758d84b5956361a82658d8f0d916363b76798d8f5d966363fd6698d8b9092636137a718d869a946361952618d8eba90636110a7d38bf46c3004bd1b17cd3746dd6649d1b29c13b46c85c4ad1b15693346c32748d1b1e9d3d46c3504b51b1efd3546c2f04951b0c073946ce78c1529528d840098a36179a428da4469f2363e4a5c8d84529b23616ee4c8da2869d2362f1e548d8f0f992363baa448d86489e2362c2a588d8f859a236447a1f90a446c2004e11b1db12846c2f34c11b790d2046c7524fe1b0b492f86c211cde1b0a672786c7b5cee1b09572b86c5d5cce1b450d2386c58dcf61b1dd52d86c3244d61b1f912586c5f4ce61b08332986c254cc61b17532186c7cccfa1b08f32e86c34ccda1b1f992686c2d14ea1b1f852a86c56c4ca1b0cd10eb851436a5ea08a2bc86c228cb21b600d3486c2b1c921b09e73886c27bca21b15773086c763c821b5e0d3f06d4bd43cdd5e0d84009b836179a4e0d8eea9d8361922560d8fc8998362fa6460d84199e836a81a5a0d84a99a8362ea64a0d85b29c8363ca6520d8fa5988363e16420d85409f036195a5c0d84fa9b0362f4a4c0d8bf79d03672c60b14aa06c2f34c81b17d32206c20ccf01b09532c06c5d4cd01b1f4b2406c7c2ce01b0cad2806dcbd42c29600db67a900363baa7ff5a4fa97fd663866ff58b5e93fd6180277f585d895fd62a8a67f58be691fd611467bf5b77a96fd612fa6bf5864e92fd611c673f5840c94fd6143263f5864390fd6150e7df584c3977d613826df58fd5937d610d675f584b5957d61a8265f58f0d917d62c3679f58ff5967d6164269f58b909b5d293eb0bf738fac559ca3eb1e4730fadb5c483eb7d093f7ac27d4bdeb74190ffb5bbd611464ef58f7e9dbd63ff656f58fd599bd6190e5174a37adb5c4f5eb7d092d7ad7fa4d5eb1565257ac32b4e5eb096d068a54bd62afa62f58f7e90bd678a27cf58ffd973d63f564cf4b67ad13d48ae94cf58af59d3d6190e54f5b09a993d682ea08e2a27ac3004f1eb0bb12c7ac5514d1eb17cd247ac228ce1eb157d287ac25f4c1eb0c9d207ac33dcfeeb08192fbac2864deeb31c327bac2704eeeb0d412bbac2c84ceeb172123bac5af4f6eb08e32dbac321cd6eb0a8725bac261ce6eb1fab29bac21acc6eb096b21bac786cfaeb161b2ebac7facdaeb09bd26bac32a4eaeb08852abac2024caeb084d0524515d63dfa79758ffd965d63f5669758643925d62d7a71758451945d611c661758fc69d6a282eb0c4d3ad45f9d6179a5e758f919b9d611464e7585969d9d62e5a56758f96999d6187a4675851e9e9d62c7a5a758f1e9a9d62f464a7586539c9d63d2e52758b51989d6d96a427584fb9f1d663865c75bf5a9b1d63b424c7590b89d1d63abe54758aa7991d612b24475b6da9e1d63c7e58758abe9a1d63dfa48759e289c1d664a250758ffd981d6100e407586039fed63f565fb584359bed614d64fb58af59ded6163657b5867d99ed6190e47b58ac39eed612365bb585b59aed6c26a4bb584719ced6189a53b5972198ed665ba43b5966a9f6d6489a5db5be1282062db6b1dd526dac5ffceb6b0c912adac7e44cb6b17d322dac254cf36b08f32cdac7a2cd36b0b4b24dac2964e36b175528dac7d54c36b1f8520dac55943b197eb5860097ad614326eb58b0c93ad6155276b58ab495ad612d266b5856491ad61a827ab58aa796ad62d5e6ab58b1492ad612b272b58ec294ad6191e62b5842c90ad615327cb58479972d612a60b72b65ac7564996b16613a5ad82d4a96b1ef50eaf592d6100244b58ed89e2d6192258b5862c9a2d63b2248b5852c9c2d63d5250b58fc28830ac16b17cd205ac228cfe6b5a352f9ac78fcde6b157d279ac7bf4ee6b1ffb2b9ac281cce6b1fab239ac59acf66b15eb2d9ac22ecd66b0c87259ac561ce66b097b299ad84d4c66b08e3219ad58d4fa6b0c4d2e9ac33fcda6b2e43269accb74ea6b17792a9ac2974ca6b16af229ac2a74f26b09d52c9ac2444d26b154f249ac5aa4e26b0ae9289acb8ac18b1613585d8904d62a8a7e358451978d610266e358f42938d6139a7635852682022ac6b08a3331ac238c8c6b0c4d3d1ac590c65b95a358eea9a8d6fa124a35a91a9c8d613ea0cfea91ac2004c46b1779211ac2974f86b0d152e1ac2c54d86b1565261ac2d94e86b0ba52a1ac2a04c86b6ad1221acb2dcf06b3c3d2c1ac554cd06b15b1241ac26c4e06b1d53281ac22d4c06b092b201ac5f0cffab0cb9052157f5611466fd58fff93f56da2a77d5adea95f56c7aa67d58b5391f562b2e7bd5a74a8577ab7ab08a335eac7ffc97ab0b2739eac225ca7ab4e950b6f58f56179a43d58fff9f756a5aa5dd58fb09b7563f0e4dd585239d7563d8e55d585e399756144e45d58bd39e7562c6a59d5aea29a7562d7a49d5adca9c75618ce51d58f139875695aa41d58eac9fb562ef25ed58b309bb56b5aa4ed58eea9db5614ba56d5b6b899b56974a46d586569eb56139235b2ad6ac8e4cd5ab32eb0ba352b56128e72d5afc2974e2a5ab6255316adb35485ab1e673e6ac779cb9ab0c57362a5b3562f9a4cd5ac6a9d3563b4254d58b3099356bd2a44d5be8a9e356193a7894ac6ac2004d1ab0bcd246ac7ffce1ab7255286ac7564c1ab7d55206ac5524feab1d492faac2d24deab0c3727aac58d4eeab7d152baad7514ceab16bd23aad6e54f6ab087d2daac21dcd6ab163725aac5d5ce6ab177929aac3244c6ab0c5921aacb8ac11d17d558451975563ffe6d55aaaa93556d8aa7555a74a85f7aaaab1db132aac7c8c8aab1fff3caac2fe4b2ab1ff934aac29bc92ab09ef38aac58d4a2ab7d1530aad751482ab) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x157d0f7e5d6762f9a559d8aa1996761246459da0ce9e6763f56599d8ffd9a6762c0e499d8f7e9c6763d06519d864e9867614720818a0cec2ec4fd3b15452f4ec228cdd3b15eb274ec321ced3b15872b4ec238ccd3b097d234ec7a4cf53b1efd2d4ec2534d53b0807254ec2024e53b086b294ec2214c53b1e070f4150a7611467c9d8bff972763afe6c9da44e9327684b2749d8b1f952762afa649d8fea912763dfa789d8ffd962763f56689d864393b92913b17ff384ec557ca13b0a35304ecb48c813b4dad3f8edfa34be3b1ef7378ec5ffc9e3b094f3b8ed7594afc9571d8bff99c76b8324b1ca38ece58cf63b35a32d8ec2c0cd63b1d79041152c765a46731d8bff94c762cc2631d8f3090c763dee7d1d8aaf9747663867e8cb68ec5f349a3b08a33a8ec7ffcaa3b641d328ec7d848a3b1f873c8ec291cb23b1ec7348ec2f1c923b0a27388ec2c9ca23b16a7308ec5e9c823b16353f0ecb48cbc3b16bd370ed88749c3b1e273b0edca14ac3b6a1d330ec76848c3b16613d0ec251cb43b53ad050c5a876e43a4a1d8f7a8209ae43b09f5290ed096418cd621d8451908762afa7c1d8f7e970763ff66c1d8fd5930761176741d8643950766f8220c0b20ec7ffc883b71ed3c0ec3144b03b1787340ec799c903b1de7380ec205ca03b0917300ec225c803b15973ff6c315cbfdb163537f6cb48c9fdb7b953bf6d37b4afdb16bd33f6db7b48fdb08a33df6c27d4b7db1e5735f6d096497db71ad058b5cfb613ea1e56a9f6c228cc7db0b1721f6c55f4fbdb1efd2ef6db21444e16ded8f7a8585a9bdb17cd3af6c228cabdb1da132f6c59848bdb1d673cf6c2864b3db7a9934f6c327493db16bd21d65c7b63ffe51eda4b6987b6124e41ed8b8b9fbb6126e5eed868f9bbb6197e4eed8edf9dbb62dbe56ed8b1a99bb65a4646ed8b5e9ebb69b5a5aeda5769abb612b2164ea576c7bd4e5db1e5f2976c7984c5db08012176c3004f9db0bcd2e76dedb4d9db0c3f2676c7754e9db636d2a76c5d4cc9db0b532276c7c2cf1db0ccb2c76c32b4d1db476d2476c2bdce1db4bad2876c2064c1db0a192076c2704fedb0d412fb6c7f04dedb0a8127b6c5e94eedb0b152bb6c27d4cedb3963043f51db616f25b6cbdb6dc6b411455b6d8eea9adb6c6da4b6d8ba99cdb61996536daeb891742c6db083321b6c7e44fadb0c910b27575b62c622c00b6b6c20049adb1f4b3ab6c5b2caadb095332b6c2b4c8adb1e333cb6c334cb2db09b134b6c58c41501496d8be69c5b61146516d8fff985b6ff5a416d8aef9f9b62fbe5e6d86139b9b63c2e4e6d861b9d9b614de566d850f999b6d0da466d856f9e9b62afa5a6d841a9a9b63dfa4a6d8ffd9c9b6140e526d8fd5989b62cd6426d8af59f1b63c765c6d845d9b1b6190e4c6d8ac39d1b612f6546d85ca991b6c26a446d84719e1b6189a586d94d087a4ad0db1fff2436cca3ce0db5f812836c7ffcc0db1e612036d0964d0217fad8b1a97eb65a466fadbf3a93eb62d7a77adb4d695eb62ed267ada5d691eb614327bad8ed096eb6b09a6bad84de9ade2975b17cd39d6c228ca75b7a9931d6c3274875b08e33ed6c7bf4bb5b1ffb36d6c7eacc2e94dad84519d6b62f5655ad8635996b63f5645ad85359e6b63ff659ad8b438ba0ad35b08a324d6d46b4e35b157d277a546b6835a4aacb0d6c598416ed41ad8b309fab63cc2704caf56c2f34dd5b1f232756ceb8ced5b35a32b56c32b4cd5b08232356c7f0cf55b0ac52d56c580cd55b0913043152ab6c99a72ada26694ab6b09a62adbf9690ab6158e7cad84f3972b63dae6cad8ed7932b613de74ad8f37952b63baa64adbc56912b613ea17eebc56c5de4b15b0a5d3456d1744915b17533856c20ccc15950ad8bb685ba2c15b1f912056c32443b1d7f2d840097cb63b626f2d85e693cb63ffe772da89695cb63e4a672d845291cb6154a7b2d8ae396cb62fce6b2d8f0092cb63c3e732d8eea94cb62c2a632d858590cb62e167d2d8f85974b612a66d2d8ea9934b62ea6752d8f99954b63ba6652d8625914b61066792d9093964b610a2692d8ff0924b61412712d848482ad2a25b7e2d3096d48b4825b09f525a65f8b610025e2d8f809b8b63f2e4e2d868b9d8b63baa562da316998b613ea1656a316c5de4f45b09bd2d16c2d9cd45b1f672516cd5ace45b0c913446548b6137a622db4e6908b62ef27c2d852e970b6a79a6c2dafe6930b61a7e742d8587950b6149e642d9ab5910b62ea6782d8b05960b62d56682d9ad1920b6158a702d8fc2940b6108a602d95a6900b6c6827fcd8bcc82ba2bf9b0bcd37e6c7c8c9f9b1dd53be6db5c4af9b7d0933e6c2c548f9b4bcd3de6c57f4b79b1dfd35e6dab442f854bcd85e69cf36ba624ba4a9e6c2004c79b0bcd21e6c5524fb9b1d492ee6c58dcdb9b1d5726e6c23a4eb9b0c732ae6c59cccb9b095322e6c5d4cf39b1f332ce6c20cc424d69cd840092736179a71cdbd66947362a9261cd8ea4907362c6e7ecd8bab97b363baa6ecd864893b3616f276cd8fc895b36647a08e8b366c2f348d9b1dd5237a5eb3613ea5acd8aff9ab36f99a173ea566c7db4122972cd8f1994b36a02262cd84a990b363e965d70be66c2f34b99b1dd53666db5c4999b7d093a66c32b4a99b5d713d0c59336b19a44cd84ac9e3363ab21676ac66d6134d19b1ef52d26523363d5270cd85f094336150260cd96009033619a67f4d84a997d3615a66f4d863993d362d96774d9d718906aae9b170333a6c7b448e9b1eb53da6c56c4b69b0c4b35a6c754c12654b4d84009cd36179a534d858098d363b4e434d84339f53616f25d4d91a19b5362fa64d4d84199d53612a6554d8ba9995363e96454d86559e5362e56594d86569a53675c6494d9ad19c5361a060822a8a6c7e94c29b1f0d065a505363d520a80bf26c78ccbc9b17333726c254c9c9b0ad33b26c7d2cac9b0cab3326c22ac8c9b3ae334905e9362d923fb6ad26c207cd49b1f5f2526c7f5ce49b086f2926c7f1cc49b0a172126c27d4f89b644d066f571363ff66c4d8fd593136190e) (ReplayFast.packedGroup 6 0x1f76a541d0fe42c317283840094a0e1802628385d890a0e3ffe7c838f209720e12826c838aa89320e16a274838ef39520e122e6483844b9120e2b2e78838ecb9620e18ae6883852b9220e130270838bc09420e5a466083bdca9020ee2067f038ed097c0e2cc26f038f3093c0e10c2770385d095c0e3ace67038b0b91c0e15027b038b0c96c0e3bea6b038f2992c0e16a67303856494c0e3cae630384a990c0e2ea67d038fbc9740e16e66d0385059340e196675038eb99540e2d5665039ad19140e158a79038ed89640e137a6903869e9240e5aa61766b881c5f34a20708a33081c7bd4820716173f01d700cbc071efd3701c7f8c9c070cbd3b01c31b4ac070b7b3301c5dec8c07086b3d01c29acb4070bdb3501c76ec940716873901c238ca4071d7d3101c324c840717133e01c7f943ae95c038be69b00e13224c038ffd9d00e180e540385039900e3f56440385359e00e2cd658038ebd9a00e190e48038ac39c00e16d6500384bd9800e18da4003a7fe9fff63ace5ffda1fc9bff62ec21618a7fec2de4effb73ed2bfec5514cffb08a323fed0964f7fb0b172dfec76d4d7fb178d25fec2734e7fb0b0d29fec204cc7fb381921fec238cfbfb0ae72efec75f4dbfb1f0526fec7a4cebfb17672afec260ccbfb08c322fecc1bcf3fb7e4d2cfec7b9cd3fb083104d8527f62cd60a3ab8fec7984183d51fd8fff987f62dbe41fd8bef9fbf6146e5efd85379bbf62c3e647ca77ec7754edfb6d712b7ed75c4e9c966fd90d591bf618ee7afd8bbc96bf678562caab57ec219419294afd9f399cbf614d652fd8bbd8ae82c5fb1fff217edddf4f9fb40fd2e7ede3f4d9fb68fd267ec58d4e9fb1e352a7ec5b7cc9fb17df227ed12f42cbd78fd84fe963f6177e6b7cb47ec7ffc91fb5f7d387ec5b7ca1fb1ddf307ec5f7c4dad40fd8b8f9fdf63f3e6b7cafbed68f4defb0abf27bec23fcacf9777d8fff95df6175e677d853791df611de7b7d8af796df62c6a5a3cb5bec300496fb17cd39bec7ffca6fb567d31bec7a9486fb15a53ebec587cbafb099f36bec217c9afb16353abec5af4aafb3e7332bedf4548afb0a6b3cbec2eecb2fb767d34bedb9f492fb08a338bec5734a2fb0a7b30bec7eac82fb0c873f3ec238cbcfb1713053a5b9f611464e7d86498cb1aecfb29cb0451559f63ffe667da7de919f6b4fa7a7d8b1a91252b4fb17cd353ec228c94fb1fff393ed51f4a4fb1ffd313ec758c84fb1fdf3e3edd4f4b8fb587d363ec26f498fb098f3a3ed75943e9d547dbc3e991f63ffe447d8eef89b5af0fb3ab32d1e561f61762687d8eff921f67d66707d9f16941f6160e607d8f83901f63f567fbd853597ef62bd66fbd8f3d98ce29f7b08153bded12f4af7b163533deceacc8f7b5a3d3ddedd4f4b77b7dbd35ded02f4977b79bd39dec2cfca77b1dd531dedb5c4877b5d7132de5f6f62f3a5dbdb4de9b6f6f37a4dbd859f9d6f63baa55bdb6b8996f6e9ca49d8a2dec5de45d6d79bdbe5e966f611ea3eb2b4ded92f4937b0b3f38dedf2f4a37b3eb330dec5de4837b09bd3f5ec263cbd7b1f4f375ecf3ac9d7b2deb3b5ec26a4ad7b1753335ec2ba48d7b1eb33d5ec7dccb57b160b355ec5aac957b0c73395ecd68ca57b0953315ec2b14857b1e5310b15f2f6160e5cbd8f839b2f63f564cbd85359d2f62bd654bd8f3d958f2c97b1dd53184512f63ffe78bd8eef962f63fbe68bd936b922f6bd2a70bd8aea942f6106a60bda0ca82b7a817b17cd3f9ec228cbe7b1635379eceacc9e7b5a3d3b9ec7ff4ae7b753d339edf4f48e7b0b233d9ec2c1cb67b1f07359ec7eac967b0a6b399ec57aca67b1e7b319ed58f4867b7ccd059f5f4f63bfe5d3d84de9b4f6131e4d3daa9e87d3aea7b43150bfb554f67296653d8bbc914f66ad6793daa10964f62ea6693d8b05924f62d56713daf56944f66b46613d8fa5904f6158a7e3d84a9978f63f0a6e3d8639938f6569a763d8bcc8f772ac7b0bb1331ec77348c7b15cd3d1ec5a24ec695a3d8be69a8f673022ba0a51ec2ec4e47b17cd291ec228cc47b17ff211ec7ffcf87b160d2e1ec7834d87b1737261ec7c7ce87b08bf2a1ec7afcc87b1fbf221ec7b7cf07b16352c1ec2734d07b2151053d520f61762703d8be6940f61146603d8bff900f63ffe7fdd8ad697f763b5a6fdd85d693f762f5a77dd8bf695f76155a67dda26e91f762fea7bdd8b0696f763c1a6bdd848692f761a4e73dd8b9394f763e2e63dd864b90f761a6e7ddd8ab797776163e6ddd845f937762d7e75dd8bdf957763dbe65dd8b1a91776139a79dd853d967763cf669dd84bd927763f5671dd8535947762cd661dd8bd5907762b767edd854d97b76140e6edd8f7e93b76137a76dd8abe95b763e3a66dd844e91b76193a7add8f2796b76d6f26add8f8792b76147e72dd853a94b76b9ba62dd8ed090b762cc27cdd850c85bdab9bb09f5366ec31fc99bb42593a6ec257ca9bb5d65326eca704e09944dd8bff9e3763ffe58ddafea9a37616ea48ddb68e9c37614fe50dd84bf983763e4e40dd84539fd76152e5f5d8b4b9bd763e6e4f5d85b79dd76113e575d8f9f99d7613be475db6e29ed762ffe5b5dab8e9ad762d7a4b5da14e9cd76c6ba535d8afa8557ac6bb081521aec2ec4fabb15452eaec2f34dabb08a326aec5ffceabb479d2aaec5754cabb1fd522aec58fcf2bb2cb72caedb5c4d2bb7d0924aec550ce2bb0cad28aedf334c2bb1da520aec7bdcfcbb16152f2ec2594dcbb0b65272edd174ecbb1fab2b2ec57acccbb0cfb232ec321cf4bb15872d2ec238cd4bb097d252ec7a4ce4bb094d292ec2674c4bb0809212ec25a4f8bb08852e2ec2abcd8bb1fcf262ec59e4456d745d8400951761802645d8bff911761322785d8eb5961761136685d8b0392176160e705d8491941763d06605d851c901762c327f9d840c97e763e426f9d8bb093e761682779d84a795e761502679d864898c428f3b17ff3dced6514b73b2d2335cedd674973b1ef739cec550ca73b092331ced0674873b7ccd3ecec7eacbb3b163f36cec7fec9b3b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f13b2899dc4e3bf2571385fc99c4e3ff2471384379ec4e92465b1385129844ad6270c012589c5f34e62716a52989c5f1cc6270c1f2189c7a54fa271fdb2e89c30ecda271fab2689c29acea2715eb2a89d850c761565138aa29144eec26791384a39644e2aae69138fbb9244ec22671138fe29444e144a7822b089c5af482273e733f09d68f4bc270a6b3709d36b49c270c3b24525d84e2a8a5613b6719984e2c9246138f249e84e2b8a5a138fe29a84e144a4a13b1099c84e2c8e521398118dd0ac4270bb12109cb48cf82716192e09c2864d8270ac92609d504ce827582304045504e100264138be69104e3e46781384519604e2f4e68139ad99204e2d7a7013865e9404e10c2601385d09004e2ab27fe3bd4c97f8e15026fe3847193f8e3ca677e38aa995f8e16a667e3860991f8e12a67be38ea996f8e2ea66be385b992f8e141673e38ae594f8e1a5663e3849590f8e3ae67de38b559778e10c66de38b829378ec3c675e386339578ed3c665e38fd59178e3af679e386369678e193a6174b4f1c228c93c71ffb38f1c2c1ca3c74c190f7e5878e6b4641e385629fb8e179a5ee385ff9bb8e3c064ee384119db8e178656e38eda99b8e103a46e38f2e9eb8e14865ae38b369ab8e3b0a348aa571c5f34e5c71e1b2971c246cc5c71fab2171c21acf9c71d7b2e71c201c85316ce386009338e2a8a74e38be69538e7ce664e39a099138e14d678e386359638e1a3668e3861d9238e2ef670e3beb19438eb6c660e38f409038e104e7f63865e97d8e2d2a6f63863693d8e3d3a7763850c95d8e183267638b7c91d8e6b667b63858c832a2b6c7080135b1c218496c70ba139b1c2a04a6c70cd331b1c2b4c86c716cb3ab15f58e18025d638be69b58e3e924d63846483062eac715452ab1c2f34cac75a3d22b1cb28cf2c717ed2cb1ca63cd2c70a1924b1c7d7ce2c709f928b1c5be4c2c70cad20b1c337cfcc709cf2f31c2c0ccb456e638aa29398e164e7663859b9598e2e3e6663857b9198e3cbe7a6396919698e63866a63be319298e144a72639f399498eb47a626385359098e1876298ebe31c5514b8c717cd3631cc78c98c77e8d3a31c32f4a8c71fc53231d490c18d9446390d19e18e6b465863915e9a18e1046486385e69c18e3e4650638f019818e1a064fa2a031c2f34ff471f232fd1d1c74df47090327d1db424195977a38aa295e8e16ea67a3a19191e8e18f27ba3a0d696e8e2ed26ba38b7c92e8e13f273a3b41194e8e3cc263a3bed190e8e3dea086ebed1db68cbb471ef504e75b68eeb464da38f7a87d7aeb4764a32ad1c5c0ccb47080122d1c76c4f3470bcd2cd1c7c8cd3470bff24d1c5ffce3471fff28d1c2184c3470ba120d1c7b44fd470a812f51c794cdd470b532751c254ced4717532b51c57cccd47084b2351c552cf54715cb2d51c34acd54716ab2551cd68ce5470bc32951c208cc547081d2151c7974f947096d2e51c55b4d94715b52651c7f64e9471ee32a51c34243e1964a38f7a8337a89470ac53c51c7c8cb14760a33451c780c914717033851c218ca147178506675828e3b6240a385e69fc8e3e465f2385ff9bc8e17864f2384119dc8e103a5723848999c8e3cba472384319ec8e2ada5b2384f19ac8ea2864b2385629cc8e170a5323866c98c8e17b20ccea191c76c4fa471f232e91d108cda471df92691c2fe4ea471ff92a91c7b1cca4715d72291c2ebcf2472d232c91d248cd24716610abb5248e2c327123850c9448e1592612385549048e2d7a7e23ab119788e3ff66e23be119388e3f5676238af59850aac471efd3311c26f48c47087d3d11c34f4b4470c0f3511c556494470a993911c2dcca4471d8f3111c254c844708f3042c5f08e2a8a5c238be69b08e3ff64c23bea19d08e3f5654238b629908e907a4f42a211da08ce0457823b0a19608ea4866e42b411c798490471ef50f2f5c08eff865023a0619808e3dea40238f30820daff870c012fe1c5f34df8716a527e1c7a94ef8717c72be1c7e7ccf8716bd23e1d230cf7871efd2de1c34f4d7875dc325e1d850ce78715eb29e1c7984c7871fab21e1c307cfb871fdb054a5770ea3866dc38b029370ec18675c38aa29570e114665c38fed9170e187679c38fd59670e14d669c386439270e15b671c396258238aa387080130e1c7c8c838708a33f61c7984bd8708613761c2e849d870c1f3b61c2a04ad871df53361c2a548d871e533d61c2d4cb5870a5f3561c7f6c95870c3b3961c254ca58717533161c7eac85870a6b3e61c26acb98716ab3661c321c99871e7b3a61cd68ca98708e33261c304c89870c933c61c218cb18709cd3461c780cde8548c386039c30e14d650c3861d9830e152a71fca061cb48cfe871e612ba157d0e4a860862b7a1c2c3413c54f438ebd9dd0e95060c6caba1d810cce8717cd23a1c7bd4f68708272da1d490cd6876e4325a1d850ce6876a8329a1c2864c68716bd21a1ccc8cfa8715452ea1c228cda871ffb26a1c281cea871fab2aa1c59acca870c8722a1c5b6cf28708e32ca1c2c94d2871e4524a1c2a4ce287169311905450e2e1a1d70b0a1c2ec4828715453f21c5924bc871e4904045b90e2f9a4e4384519d90e2bd656438ff59990e3f56464384b59e90e3ff65a4384c39a90e3dfa4a43865e9c90e2d7a39a2a921c5514c48708a32121c75ecf887177b2e21c7eacd8870a6b2621c336ce8871ffb2a21c5a1cc8871efd2221c5af4f08708e32c21c2a4cd0870c932421c2c94e087164914725410e73c60c06b021c5514808716053fc1c7f14bf0716c537c1d20f49f074a1d3bc1c5af4af070c0133c1c5f348f0708a33dc1d3a0cb7071efd35c1c26f497070cbd39c1c31b4a7071d7b31c1c2dec8707177b3ec1c7eacbb07086b36c1c29ac9b071d5b3ac1c29ecab07161b32c1c5a1c8b0708e33cc1c324cb30728e534c1cb8449307098538c1c7bd4a3076a8330c1c2864830716193f41ce10cbd070aa13741c7a8414914e838be69da0e3ff656838fd599a0e3af6468386369ea0e3dea5a83a5419aa0e2cc2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x790b8bd39642e18ce690b86639242e3e8e710b9a499442e161a610b857a9042e2e067e0b8f689782e70326e0b8ad89382e1086760b8f199582e2e66660b84a99182e15a67a0b86559682e11566a0b9ad182f0a94177d153905dd9f4a41709bd3105dbfcc84175ff33e05c228cb81715d73605c2cdc981717b73a05cab04a8170b573205c31dc881708153c05c98acb01715593405c29ec90171fab3805c321ca01708e33005c5c4c80170c933ff9dbacc3ead5ff3a5398228adfe70c0127f9c5f34efe717252bf9c5a94cfe71ea523f9c2ebcf7e7171f2df9c7e7cd7e70a5f25f9c247ce7e71e0f29f9c3254c7e7155921f9d0964183d7df38600977ce2f9a6df3b8b9937cebce675f38b92957ce2d4a65f38f52917ce2b4a79f38be3967ce175e69f38b8f927ce3f3e71f38ec0947ce108261f38f56907ce175a7ef38b5e97bcee4a66ef3b2b993bce192a76f3860f95bce2a8a66f3845191bce13227af3b3b996bcec2866af39f3992bcefa2a72f3853594bceecfa62f384de90bce16d67cf3868d973ce17766cf38f83933ce123e74f38f07953ce2ec264f38aac913ce2c3278f3850c963ce84b268f38654923ce92fa70f3852f943ce192660f38b91903ce11c67f73851c97dce190e6f73979993dce3f56777398ee95dce19b60b24b3b9c228c8ee715eb3db9c7facb6e71fab35b9c25ac96e71ffb39b9c261ca6e71efd31b9c26f486e708e33eb9c75f4bae71e0f36b9da78c9ae7091f3ab9c5564aae74259052f595ce3fb64573861d9e5ce3f56597385359a5ce2bd64973b0a18f9cae2e70c0128b9c5f34c2e71f4920b9c591cfce772531341579ce11466e739691939ce88e676738b5e959ce7ce666738535919ce3d767a7385dd969ce2ef66a73b9399e94a94e74f792d1e5c9ce2f9a52738f63989ce178e427385939f1ce2f4e5c73b0429b1ce1a6a4c73857a9d1ce197a54738636991cef8664884a239c3004f0e715452c39c5f34d0e708a32439c7924e0e715c52839c7f14c0e750932039cd6ccff671ec72fd9c2f1cdf670b2727d9c5e9cef671e812bd9c2e04cf670b1923d9c5564f76716bd2dd9d98ccd7676b3325d9c32f4e7677ab329d9c31b4c7671d7b21d9c2decfb67177b2ed9c7decdb671fab26d9c21aceb670a6b2ad9c59accb671ffb22d9c76ecf36716872cd9c26ecd3671efd24d9c238ce367171328d9c324cc36769e320d9c5d1cfd670c672f59c7de4dd6728eb2759c34d4ed6717532b59c2bd4cd670d332359cb1bc3ce97ab38be696ace11466ab3a5d692ace103272b3ad9994ace3dfa62b384be90ace3e3a7cb38ba3972ce11c66cb38643932ce150e74b38b43952ce3f5664b38435912ce14d678b38575962ce3c3668b3862d922ce2c0e70b384ad942ce3f3660b39b45902ce19527f33863397cce3ef26f33947593cce7faa77338ba995cce15ea67338b6c91cce1a667b339637821e2b6675c4d04515acce2f9a4b3384c89ccce102a53338bb098cce14324333bc999f4cec43a5d33864e9b4ce2d3a4d338f139d4ce3dfa5533a12c994ce180e453392c58319af26717cd2c99cc544d26717cd2499c228ce2671efd2899c32f4c2670c6d2099dea64fc671d7b2f19c238cdc671fab2719c75f4ec6769e32b19d48743c4d66338be6918ce11467a338eb5968ce16d66a338fd5928ce14d672338ebd948ce190e62338603908ce5c4608e2be19c5fb4b8675b953619c789c986774853a19c55646b6554338b62920f2c8671da12219dbf4cf06717252c19c2f1cd06708172419c5f5ce06750932819dff4cc06761132019c7984103d7fd38f3097f4e3dea081eb7e9c30049fa70bb13be9dc34cafa71e4133e9c25048fa709513de9c5544b7a71d5135e9c2d4497a7098139e9cb48ca7a77dd32ee958f4e2c0a43d38b629ca0afba71e6136f65774e2a8a6dd38be69374e114675d3be699574e3f8a65d385129174e2cc279d38f309674e3ace69d38b0b9274e2c3271d3850c9474e95a661d384de9074e197a7ed38b5e97b4e18da6ed3bd4c93b4e95c676d3847195b4e3af666d3865491b4e3f567ad3862d96b4e2c0e6ad3b4f18b4c295a717cd3969c7a74a5a70c9d3169c5a5485a750430f7e5f34e2f9a5cd38b5e9b34e7ce64cd385359d34e187654d385dd9934e2ef644d38f309e34e2c2e58d38f4a9a34e10ca48d3a3fc831b2e1a70c012869dde8cc1a741532069c31e4fea75d532fa9c2904dea7164127a9cb48ceea717cd2ba9c5984cea71f7923a9c59e4f6a715792da9c251cd6a70c6725a9c331ce6a71f4729a9c2864c6a70cbd21a9d5c24faa70969227c5754ee4a66d53af299354eaaa67553b5299424aaaa77d1532a9c79848aa716613ca9da54cb2a77d630aab5a54e2f9a4953ad1e9c54ec2265153864e9854e14321f76a0a9d8e4cfca76e532f29c7984d6256e5384519394ed8a67653b9299594ed4a66653a8499194e2d7a7a53ad1e9694e9ef27d14b529df58c94a716610aab5c94e11365253a7118d04ac4a71db12129c7c8cf8a71fff2e29c283413296c5386009314e148274538b5e9514e3cc264538aa29114e2f9a785384519614e104e6853865e9214eb726705385359414e180e60538b439014e7ce67f938f7e97e4e11c66f93851293e4e12fa7793863695e4e15ea67938ebd91e4e18ce7b938fd59a78ab72717cd35c9c30ec9727177b39c9c5a54a7271ee5063658e4e3cc24393b5899f64e9b265d938f639b64e164e6592a6c9d164ceb2715d72ac9c2cdccb27166132895164e3b62799385e69664e1146699396919264ec1267193a8499464e2d7a6193be8a9064eb47a7e93b08997a4e137a6e938bf693a4e12fa7693843795a4e3ebe66938f2f91a4e3eee7a93848796a4e1a7a6a93b5bc92a4e11c67293912594a4e5e6662938f2990a4e16a67c9386699724e13126c9384a99324e2ea6749385699524e16e6649386599124e2d9678938eb89624e195a689385829224e2fc2709384e482662a12771130aa25824e3b6240938aa29fc4e3e465f138bb49bc4edcc6) (ReplayFast.packedGroup 6 0x1ef9300d5086e11467c1ba20d9706e94e66c1b8aab9306e3c6e741b85ab9506e18ee641b8eac916f2883715453c0dc7be4b037601b340dd68f490371557380dc78dca03757eb05ab5806e2f9a401b8f8e9ffae3d061e22aff5c5ddcdfd70c1f27f5c247cefd71e0f2bf5c75649df967eb860091fae2f9a7beba8f596fae2e4a6beb8b5292fae3d4a73eb8be394fae182e63eb85d790fae2e3e7deb8fcf977ae2eee6debb2b9937ae3ab275eb864a957ae183e65ebbcf5917aecee66142bcf5df454b3d7767d34f5c26f493d7091f38f5d3bf43c1d51eb8600987ae2f9a41ebacb59fbae11925eeb86649bbae2c8e4eeb84b39dbae2bae56eb8beb99bae166e46eb8bdb9ebae2b025aeb8fc09abae2aae4aebb2b99cbae3ab252eba7b598bae106e42ebaa759f3aefa2a5cebbb3e9b3ae137a4ceb8f1b9d3ae9dfa0b56aa75c228cc9d761432275c57acf1d71feb2c75c7eacd1d7096b2475c7fece1d709872875c7bf4c1d708e32075c75f4fed769e32fb5c78dcded74259063b53dae1146776b84c895dae102a676bb2b591daec2867b6b8af596dae3fd66b6b8fd592dae12d6736b8eb594dae14f6636b8ffd90dae130e7d6b85b0975ae3dfa6d6b8471935ae3d2a756b8b2a955ae19260accb2b5cb4048ad766fd3cb5c26f416ad596b8be69a5ae1146496bb3199c5aea256516bbc25985aedf56416b840a9f9aec0d65e6bba359b9ae7ce64e6b85359d9ae1876566ba935999aefa2a466b844e9e9ae12fa5a6b864a9a9ae11c64a6b8b2a9c9ae689e0c86a935c7b1cc4d70bc72135c2c9cf8d717a72e35c251cd8d70c672635dc1ac4725746ba849951ae3d8e646b85e3911ae164e786b8bd3961ae128e686b8633921ae6b66706b8eac941ae2ef26ad4b035c300480d70bb13fd5c5544bf570b5137c55beae11464faba6559deae11c657ab864399eae130e47ab8fd59eeae12d65bab866d9aeae14f64bab8ffd9ceae3fd653ab8f7e98eae137a43ab8abe9f6aed6f25dabab559b6aee3564dab8ef39d6ae102e55ab844b996ae18ae45ab8eb39e6ae3cae59ab8b0b9a6ae2ece49aba2de82c5ae3570bb128d5c5514c35762ab20d5cbcccfd5715cd2f55c3124dd570b252755d6f54ed571605296a55aae3d8e66ab85e391aae164e7aab8bd396aae128e6aab863392aae104e72ab8ea394aae8b7a1e26b155c5514855716493e55c7924b95750933655dd72c46814cab8aa29d2ae12fa54ab8f7e992ae3ff644ab85039e2ae3f5658ab8b359a2ae2bd648ab8ac39c2ae12f650aba995982ae5ab640ab8b249fcae3c925f2ba8499bcae6b664f2b8f639dcae178e572b859399cae2f4e472b84a39ecae18ce5b2bb10e9acae104e4b2b8aac9ccae8b7a2340a995c2ec4c65715452195c779cfa5708172e95c225cda570c572695c5dc4ea570cf12a95c759cca571e572295c585cf2571d592c95d0964d2577e2b2495c8d04e25715c52dca544ae2f9a612bb4e5904aee5fa682abf15c2004bc571de73715c205c9c5708973b15c315cac571d673315c795c8c5716173d15c7564b45717793515c2974945716f53915d0964a4570b173115c313484571d7d3e15c7a4cb85709833615df934985722bd3a15c26c4a85715b13215c5b4488570a813c15c230cb0570a310f735a0ae2a8a482b8be69c0ae1146502b85f5980ae180e402b8b439ff2e7ce65fcb8f7e9bf2e137a4fcb84719df2e2c9257cb8f2499f2e3afa47cb865e9ef2e46825bcbb5bc9af2e18da4bcbaea59cf2eeb9653cbb0a198f2e3bce43cb840b9f72e112e5dcb862b9b72e3cae4dcba12c8585aeb971ec72ae5c2f1ccb970b2722e5c5e9cf3970c672ce5d0964104d69cb86009272e2f9a71cb84519472e132261cbb6659072e14d67ecb85f597b2e3cf66ecb860393b2e2d0e76cb9f3995b2e3dfa66cb847191b2e19267acb865e96b2e159a6acb863692b2e2caa72cb8ebd94b2e3f5662cb8fed90b2e192a7ccb8f4a9732e11424ccab665d4bf42f994ccb85b09d32e3d0254cb84c09850ac9970c012265c2ec4f19717692c65dbc2cd1971e412465c2504e19709512865c5544c1971d512065c2d44fe971de72fa5c205cde97089727a5c315cee9709812ba5c5e04ce970cf123a5cb48cf69717cd2da5d4e2cd697161725a5c5af4e6976f8b29a5d512cc697454b21a5d752c57417d4b8f2182c8aba9708a336a5c75ec9a97177b3aa5c7eacaa970a6b32a5da78cdac9454b8aa29e52e2f9a594b84519a52e197a494b86369c52e3af6514b85bd9852e2ef6414b8fd59f92e10d65e4b85359b92e3c364e4b862d9d92e3ff6564b8b039992e2e36464b84ad9e92e2d0e5a4b9f399a92e3dfa4a4b84de9c92e2d06524b84719892e2b8a424b8fe29f12e2e265c4b849c9b12e2f724c4b86549d12e16d20818aa25c5514c89717cd2225c289495f9784b84519612eff16684b84719212e190e704b8b439412e3f56604b85359012e3ff6368abfc5c25f4bf1716433b455be2e11464f8bb5c59de2e11c6578b84be99e2e3dfa478b8ffd9ee2e3f565b8b8add91fe2d7170a8725c5c21ace7171dbb23fc54e2e102a638baec590e2e3cae7d8bbdca99a2abb17154536c5c5f349b1708a33ac5c2644ab1709f932c5c5af48b1766333cc5c5d84b317161934c5c2864931743f938c5dea64a31708e330c5da78c83171fab3f45c75ecbd170c6d3745c25f49d17169d3b45c7bf4ad173b7b059159a2e84b2468b858b9ea2ed1165a8b8b5e94a2ad5170a072545c59ace517097b1bdf54a2e2a8a628b845190a2e13227c8ba9f69722ecc666c8baf859322e11c6748b8bb09522e144a648b86439122e1432788b8fd59622e3ff6708ab445c75f491170c4d11385c22e1146508b8f7e9822e3afa408b865e9fc2ef53208e2af85d2bf42f996f0b860093c2e2a8a770bbef995c2e18f2670b851291c2e13f27b0b867c96c2e2df26b0b9a0992c2e2d7a730b9f3994c2e14d6630b85b590c2e18767d0b8f5d9742e17766d0ba5059342e1482750b8b209542e3d8e650b85e39142e164e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bfbabdd9096297f72d2339fdd0feca7f717a731fddca14e43943fba8499f7eed75a5dfbb6b89b7eefa124dfbadbd9d7ee638655fbb27d997ee84b245fb965b9e7ee180259fb8aa29a7ee2f9a49fb84c89c7ee3f1a51fbb9dd987ee131241fb8f229fbeed9f65efb8ad89bbee2d624efb863c9dbee2cf256fb8abc99bee2fa246fb8ad79ebee3c5e5afb865e9abee5e864afb86369cbee16f652fb843598bee19d642fb8b0d9f3ee14925cfb859087a42d9f70801267dc76c4e9f716d12a7dc3344bef564fb8aff913ee3ef278fb965b963ee2b6268fb8400923ee3b6270fb8fc6943eee77660fb8b68903ee19a27f7b84c497dee3ae26f7b8f9993dee1966777b84a995dee2ea6677b8be991dee16a67b7b9ffe82a02b6f70bcd35bddf5ec96f71e2d39bdc57fca6f70bf731bdc5de486f70a5d2fe65f5eeeaf65d7b8ffb9b5eebae24d7bb25e9eb32eaf739632abdd92f4caf70b1522bdd2f3493e9797b99c987bf2b2f71db134bdc7c8c92f7080d38bdc2834a2f71dbf30bdc797c82f7087f3f3dc30fcbcf71dd5373ddf5b49cf7467b3b3dc7e44acf71559333dc26f42e1d467b85e69e9ee2fa65a7b84199a9ee12a64a7b8ba99c9ee3d16527b8fa5989ee3e16427b85aa9f1ee72c65c7b858a9b1ee3aca2abca63dc5514e8f70c4d2a3dd61ecc8f71e4539dd511eef99a787b8bce992f2b0f71d7d343dc3134ddb5487b8f199c1ee1666507b84a9981ee11a6407b8f299feee3e965fbb8f399beeebae24fbb8b749deeeda620ae8abddc25643ead67bbb90e8789a8f7708013dddc78ccb7772d4d35ddc254c97770b1111b75ceee2f9a53bb94728ae82c7770c0121ddc2ec4fb7708a32eddc7904db77094126ddc27c4eb771de72addc205ccb77089722ddc315cf37709812cddc5e04d377177124ddc33c4e377161728ddd98ccc3772d2320ddde0ecfd776abb2f5ddeaecdd7708e3275dc75f4ed770b172b5dc239ccd770959235dd0964e7d97abb8be696aeee5fa1686b55dc200495771545395dc228ca5771efd315dc7fec85770a073e5dc7eacb977166b365dc23ac997715eb3a5dc2c6ca97708bb325dc321c897715873c5dc5b6cb177097b345dc238c91770c13385dd54eca1770c79305dc289481771ec53f9dc27d4be771e57379dc7e349e771e933b9dc2734ae770983339dc2c348e771db53d9dc230cb6771ee7359dce06496770ae7399dc5be4a6771d67319dc297486777e4d3e9dcdba4ba7715b1369dc26c49a7716d13a9dc28c41501553ba09d994eea276453b84669e4eef72a593b84fa9a4ee3cae493ba12c9c4ee53a20b16a89dc5514c27766db0592504ee2a8a7e3b8451978ee2b8a6e3b8b49938ee2c8a763b84e6958ee11ce663b85b4918ee3dce7a3b8586968ee12b26a3b84c8928ee2ec2723b8b3c948ee1432623b8eb3908ee2d527c3b84fa970ee3cae6c3b852e930ee7bba743b8eda950eec682643b9c0c910ee3f0633aabc1dc5f34b07708a3341dc2644907717ed381dc2ab4a07779db301dd176c80771efd3fedc7fecbfb70c0737edc7eac9fb70a6b3bedc23acafb708bb33edc321c8fb71f073dedc238cb7b755db35edd85d497b7169339edc224ca7b7092331edc239c87b716913eedc795cbbb7095936eddd2149bb70b173aedc579413a955db8aa29976e3d8a6ef4a2edd276ce7d979db84fa9676e3cae69dbb0ed9276e2afa71db84739476eca0a0b16b0edc7bf483b708073f6dc21acbdb71e070b415bb6e3dfa4edb99c98cb72edb715c90b7455b6e12d20944b36dd8f4c2a8946dbb2659eb6e2d7a5adb8aa29ab6ecfd64adb863c9cb6e144a52db9f3998b6e14d642db85b59f36e18765cdb85dd9b36e2ef64cdb84839d36e3e0e54dbbfcd9936e102a44dba12d9e36ee6b658db8eac9a36ef6b648dbbfad9c36ed39650db8beb9836e166e40db8bdb9456afeb717cd2fadc5eb4deb7675b27add256ceeb70b272badc5e9cfab5675b85e391d6e102e715abdadc7b1cb6b71de735adc575c96b7715b3bbe5cd6e3ace535b84a398d6e2aae435bb8ad968f2fab70c012eadc5f34dab7099126adc7564eab7515b2aadc5eb4cab70aad22add256cf2b71e812cadc2e04d2b7485b29355256ea8b6715ba62d9f452a2b717cd30adc228c82b769cb3f2dc591cbcb70967372dc26b49cb77d153b2dc26f4acb7262b332dc2d5c8cb70a7b3d2dc7eacb4b70c87352dc238c94b71713392dc7d5ca4b75d65312dd816c18ed425b86009f16e2f9a5c5b8b529b16e3d4a0c94a62dc5f34e8b7466b04515516e1802645b85d89116e1282785b8aa89616e16a2685ba3fc9b32a90b7605b382dc2d84a0b70a9d0b4a5816e2a8a405b8f7c9ffaaff370c012fcdc2ec4df37154527cdde66cef37669b2bcdc7904cf37094123cdc779cf73708172dcdc225cd7370c5725cdc5dc4e7370cf129cdc759cc737161721cddb90cfb371d592ecddda6cdb37234126cdd0964eb372cb72acdc795ccb371ef922cdc8adc15cd799b86009666e1482699b8b209266e3d8e719b85e39466e164e619b8bd39066e128e7e9b841397a6e6b666e9b8eac93a6ead36769badca97c2aad374efd0f1359a6efa2a469bbb3e9ea6e10fa5a9b84de9aa6e197a4a9baf0d9ca6ef936529b840f98a6e10de429b8f2f9d86af9371db12e4dc7c8cd937409b264dc2034e9370a0d2a4dc347cc9370af7224dc30fcf1371d592c4dc7754d137164f244dc3244e1371f55284dc262cc137511b0ac55026e10027f1b85e697c6e86366f1b8b9293c6e114a771b865295c6e2fae671b8f0f91c6e16ee7b1bad1e96c6e3baa6b1b8eac92c6e2f1e731b864894c6e4882631ba56087a2a86371db13e8dc7c8cba37761b368dc2fe49a371ff93a8dc55dcaa371e6f328dc75648a371dd53c8dc763cb2370c91348dc296492370cf3388dc2bcca2371d53308dc5d4c823708cb3f0dd75c4a1e15e1b84519b86e2f6e4e1b8fcf929caec3715452b0dd7faccc37421b230dc20dcf437090f2d0dc7ddcd4375a3d250dc5564e437644d290dc337cc437) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80924f3c791482e971e784009479e176261e78aa29079e179a7ee7845197b9e3e4a6ee7845293b9e154a76e785e395b9e3b5e66e7868f91b9e3c027ae7840f96b9ea1266ae7a87392b9e2afa72e78f7e94b9e3ff662e7850390b9e3f567ce78b359739e2bd66ce7845d9339e3af674e786439539e12f664e784719139e189a78e784e69639e5c2268e784049239e3c8a70e796d0961eaa1cf1db13073c7ffc81cf1e1f3fb3c7754becf161537b3c2c2c9ecf170b3bb3c7c2caecf095333b3c754c8ecf17533db3c7cccb6cf1dd335b3c312c96cf083339b3d799cf2595367840098d9e179a436784519f59ec74e5d678b929b59e3e4a4d6784529d59e154a556785e39959e2fae45678ed79e59e1a3e596785cf9a59e3c024967840f9c59ef576516796919859ea126416784719f99eecce5e6784ac85e3adccf0c5f2733d5d342d9d76678ed89599e3ffe6667a5969199e2f9a7a678ebe9699e189a6a67a63d9299e3dfa7267b9dd9499e130662678ffd9099e140e7c678fd59719e2cd66c678bd59319e16367467845d9519e3af664678ac39119e12f6786786369619e139a6867b5d39219e13ea706786009419e18be6067843a9019e11867fa7aba697e9e13aa6fa7859793e9e152277a78bc795e9e16d267a786a091e9e57f27ba785bb96e9e14ba33aab5d3dce9c974f1f79062f5ce9e128653a78b3c82cbac74f0c0121d3c5f34fb4f08a32ed3dad1cdb4f16a526d3c7a94eb4f09a52ad3c5694cb4f17c722d3c2ebcf34f171f2cd3c7e7cd34f1d8124d3c2104e34f0c1f28d3d431cc34f35c320d3c238cfd4f0c872f53c2a1cdd4f09872753c7eaced4f086b2b53c25accd4f1d6b2353c5cecf54f0a7b2d53c7fecd54f0ceb2553c32ece54f1dbb2953c7facc54f1efd2153c26f4f94f61432e53c21f4d94f1e0f2653c5564e94f09f52a53c297cc94f55732253c247cf14f1f8f2c53c7de4914d68a796e1875c2914f08013853c76c4a14f0bb13053c5514814f09913f93d389cbe4f178d3793c5d849e4f09cd3b93cb844ae4f0ad53393c2c348e4f08093d93c2444b64f1f893593ce064964f09893993cb534a64f2b4d3193df81c864f1d753e93c7b3cba4f15b13693c26c49a4f17533a93c5ddcaa4f09833293c5be48a4f0cd13c93c5b44b24f0b533493c332c924f09cb3893c2864a24f1d713093c2a04824f39633f13c2aa4bc4f307d3713c788412394e2785e69d89e884e562784c49989e149a4627856a9e89e12225a2795a69a89efc0e4a278ba99c89e199652278b959889e72c64227ba139f09e5bfa5c27a9639b09e195a4c278ba29c532e84f23bd2a13c210cc84f1fa91bfe5109e3b62782785d89609e3e46682784c89209e2d22702784049409e15aa602786049009e191a7fc78f4697f1e12aa6fc78af093f1eeb8e77c78eb895f1e116667c7865991f1e15667bc7a76396f1e3aa66bc78ba992f1e15a673c78f0194f1e175663c7866590f1e3d567dc784319771e90c66dc79ad19371e108a0b12bae3c7e14ab8f1f1132e3c76448b8f17d33ce3c20ccb38f095334e3c5d4c938f09b338e3c23cca38f1f4b30e3cffac838f0b893f63c5964bd8f39633763c2cc447794ec78f999db1e196656c7855999b1e12a646c78ba99eb1e15a65ac786959ab1e19964ac78f559cb1e72c6358ea963c2624c58f0a4d2163c2b54f98f09112e63c5964d98f2b4d2663c23cce98f0cf32a63c5d4cc98f09532263c754cf18f0b532c63c574cd18f17d32463c22cce18f364b0ec85431eee8e60c7bfa38247a818f0c9120625fd1e13ea5f47852f9bd1e84b24f4784ac87e3aee8f1d7d2ba3c3134ce8f1efd23a3c3354f68f1ffb2da3c7eac11756b478ed892d1e3e467347845194d1ecc8e634785fc90d1e3ff27d478aeb9751e10de6d47bd5d9351eca8e08e2baa3c21f4aa8f76470ec75951ef28e454784ac8763af28f17cd2ca3c32f4d28f0c6d24a3c75ece28f1fab28a3c7fecc28f1efd20a3c21f4fc8f1d7d2f23c79bcdc8f1d8f2723c7754ec8f0c912b23dfd1414b1664786009191e2a8a7a478be69691e11466a4784fa9291ef30e72479ae19491e11c6624786439091e150e7c47bd5d9711e3f566c4784359311e1192744786649511e166e64478bdb9111e106e7847863b9611e3ad6684784ad9211e6906704784de9411e3ab260478bbc9011e14ba7f87869e97e1e16ae6f8796f593e1e7fd677878fab95e1e2ea667879f7d91e1e10667b878eb996e1e3ee66b87857992e1e2c1673878b5594e1e6b4663878fe190e1e13067d8790319761e2b0a6d878ea29361e3b0a758791a99561e2dae6587866b9161e11f20bb8bcc3c2ec4b30f154534c3d4a1c930f1d7d38c3c3134a30f1efd30c3c7fec830f0a073f43c7eacbd0f166b3743c57ac9d0f08bb3b43c25ecad0f20c13343cb8448d0f61433d43c2024b50f09cd3543c7914950f587b3943c21547b415287acbd98a1eb20e42878f139f21e3c6e5c878b9f9b21ea1264c87b5d69d21e3ef2548786009921e2a8a44878be69e21e1146588798e19a21e3f1a4887b9dd9c21e131250878f229821e137a4087865e9fc1e161e5f0786369bc1e3af64f0785bd9dc1e3ef657078fd599c1e10d647078b359ec1e3ff65b0786759ac1e2c364b078edd9cc1e137653078f7e98c1e1a6a43078b899f41e149e5d07a2839b41e2fa24d078f989d41e1362550786a09941e168247baa283c3004f20f099127fd5641ecff66907841b9241e104e7107866f9441ea1266107b5d69b81a820f40110f955f81e7fd65e078ba98ad32dc0f1f792703c3004ec0f15452b03c5f34cc0f08a32303c2644f40f1f8d2d03dceecd40f09892503c7914e40f09bd2903c32f4c40f090f2103c31b4f80f1d7b2e03c2decd80f1f7b2603c7eace80f086b2a03c59acc80f1ffb2203c33acf00f161b2c03c76ecd00f09bb2403c7bf4e00f0d352803c5c4cc00f084f2003c3244fff72d4d2ffdc26c4dff717d127fdc2924eff71d752bfdc5a843d2167fb8eea91fee97f67bfb8bdb96fee18ee) (ReplayFast.packedGroup 6 0x7777267bd89dce9ef16e92a7bc31ccc9ef0a73227bc79ccf1ef09532c7bc754cd1ef08d3247bc78ace1ef0c4b287bc2cccc1ef1f2b207bc5ad4feef09b12fbbddadcdeef16d127bbd75b41485777785e695ddea6ee677784a991dde2c967b77b6bb96dde2f066b7785da92ddeed6e73778f0e9041aa6ef0bcd31bbc31cc86ef0d2b3ebbc2ba4baef161d3b5b5b5de10024d7785e69d5de146655778479995deacee4577bb5b9e5de104659778b0e9a5de143a49778ba29c5de15d251778f39985de11a6417785999f9de13625e778b989b9de10424e778b2c8593aecef6737236d559de3e5666778455919de11a67a778569969de3ce66a778b99929de15d2727784d8949de17521730b13bc2f3484ef5fb73e3bda1dcb8ef0cad363bc7db498ef0cb53a3bc212ca8ef0c4b323bc254c88ef1d533c3bc78acb0ef0b2b3fdb5a1de3e96487784659c1de12a650778ea9981de1a56407784959fede148676b6afdbc2f34df6f7bb727dbc32b4ef6f1f4b2bdbdb5b4cf6f095323dbc5b446fb17bb785e696ede3eda6bb78ee492ede196a73b7842594ede189663b784a990ede3aa67db79600976de12666db78b18826c29b6f5eb704005d6de179a55b78f36942b2cb6f080122dbc2f34f36f0d2b2cdbc7cacd36f095324dbc234ce36f1e5328dbc7d2cc36f1e7320dbc32b4fd6f3ae32f5bc2ba4dd6f16e9275bc56a48a6176b785e195ade2f8666b791718eb8a8d6f17ff3d5bc7ffcb56f0cd1355bc5b44a2994ab78f199cade2e6652b7bf2698ade12a642b785699f2de3e965cb786559b2de11564cb79d719d2de6b466862aa5bc78ccc96f0b33225bc254cf16f08d32c5bc794cd16f1f4b245bc79cce16f3ae327dd542de2cd660b78b6d82c92816f0bcd3f9bc7f0cbe6f1e6d05e15bcde10024f3785e69dcde3e4a573785529b99ace6f17cd239bc5af4f66f63bb2d9bd4d9cd66f0bad259bc5eb4e66f17ed299bc2ab4c66f4dad219bcb48cfa6f71e72e9bdaf9cda6f73d7269bc209cea6f086f2a9bc797cca6f1f5f229bd64dcf26f09590427564de849a69378fbb924dedc6e713784be944de3dfa61379e28904de3ff67e378fd5978de2bd65fe6b71bc20049c6f17cd3b1bc228cac6f08e3331bc321c8c6f0a873d1bdea64b46f1fab351bc21ac946f1ffb391bc256ca46f1efd311bc26f4846f1f1d3e1bc243cb86f084f361bc27d4986f0cdf3a1bc7de4a86f28eb321bc5d4c886f0b533c1bc34ccb06f09b1341bc56c4906f17d1381bd7f5ca06f4037301bd34ec2e5d40378aa29ff5e19f20878afebc2004dfaf0c0127ebc5514efaf1ec52bebc2864cfaf081923ebc2704f7af0d412debc7f04d7af16d1054052f5e13ea0cdeb9ebc76c4a7af1f2331ebc228c87af6ed73eebc2fe4bbaf1ff936ebc7b1c9baf1e6f3aebc7754abaf454732ebd7b5c8baf1ffb3cebc281cb3af1fab34ebc59ac93af15eb38ebc321ca3af097b30ebc238c83af097d2ff35fb5e2d2657e6af6bdd51c3df96ed7b5d693b5ecdae76d7859395b5e2f4e67bab36bc76c48daf1f233d6bd424cb5af4cd7356bc203495af0a0d396bc76fca5af0c3f316bc775485af09f53e6bc21fcb9af7d6d366bd19ec3f214cd7a7ab9d35e1a7e54d78eea9935ef1ae44d784fa857faf1af1f792c6bcb2dcd1af09b1246bc56c4e1af0801286bc76c4c1af6cfb206bc5b44feaf15892fabc7f44deaf6311054053d5e180277578be695d5e11466757bfcb91d5e18f27b5785a296d5eb0ae6b57847192d5e190e7357854394d5ef53263578fd590d5e10d67d578ffd9755e2c0e6d5785839355e12b675578f7e9555e10fa65578f8e9155ed4ae79578eea9655e84b26957b4e69255e93ea7157850c9455e1032615784e09055e1a827e578fe09795e13ea6e5784679395e2cf2765786489595e818e66578fc89195e14d27a578be99695e12a617b2b52bc7de494af0c01392bc5cfca4af69cd312bc248c84af0cf73e2bc7a0cb8af0a19362bc206498af16793a2bc2704a8af0c39322bc22bc88af0d413c2bc5c843f71585784be9a15e3dfa4857afcb9c15ec0ae505785bc833dac0af1dd5202bc2de493e97f9784fa9ee5abf2f154537cbc5da49f2f7d433bcbc5b14f2195797854099e5e17c247978b6882b02f72f15452dcbc5f34d72f08a325cbd605ce72f08e329cbc321cc72f0a8721cbc5a1cfb2f1e872ecbdea64db2f1fab26cbc21aceb2f0a6b2acbc59accb2f0cdb22cbc276cf32f173b2ccbc7fecd32f08db24cbc76ece32f1ebb28cbc2cecc32f1efd20cbc26f4fd2f17952f4bc7c74dd2f089d274bd0a5ced2f173f2b4bc233ccd2f1dd5234bcb2dcf52f6d712d4bdf424d52f7d7b254bc34d4e52f4317294bc8adcc52f16f90f1750a5e179a7c97a44b9725e3baa6c97b5689325e82127497b6b89525efa1264979ad19125e195a78979cb19625e162a689785b68208a912f1545384bc2c3ca12f0a4f304bc34d4812f62173f8bc33dcbe2f4317378bc33e49e2f16f93b8bc22bcae2f1dcf338bc76148e2f1e053d8bc8adcb62f1e33358bc34cc962f0953398bc5d4ca62f0cab318bc582c486d431786009f45e17625d178aa29b45e14324d17840c9d45eff1a551785649945e1382451785929e45e1a8259178b329a45e3f8249178b909c45e3aea511785a69845e1892411784aa9f85e128a5e178af09b85e3e724e17ad0b9d85e174a56178b689985e158246178ad89e85ed69a16d2ad0bc2004d42f0a81250bcd6b4e42f1e53290bc7c444c416217852e9085e7fd67c17aa109705ea0226c178ba99305e2b6274178b559505e2da264179ad19105e698e7817b43187f0ab02f097d340bc7bf4902f1ffb380bc281ca02f1fab300bc59ac802f15eb3ff3c25ecbfcf0bb137f3c55149fcf61753bf3c7e34afcf1e4512d459f9e15d247e78b749ef9e3d525be78f6482a02d7cf0bb125f3c5514e7cf08a329f3d8874c7cf157d21f3c7bf4fbcf1ffb2ef3c281cdbcf1fab26f3c59acebcf15eb2af3c321ccbcf097b22f3c238cf3cf0c4d2cf3cb844d3cf)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x476f8ba89edbe2da25b6f86689adbe3da24b6f8be89cdbe159e536fb8b798dbe10d6436f84ad9f5be137a5d6f85079b5be5bd64d6f9a639d5be3ae2556f9d71995be1062456f8fe89e5be1a5e596f85409a5be2f72496f84c188af2e2df17cd28b7c296cc2df1e0720b7c58e4fcdf09392f37c77b42d056e6f8bd7939be163e5092bb37c75dcacdf16f72849599be137a466f85079e9be51d60b8ead37c5514d4df17cd2537c228ce4df0bff2937c7eb4c4df086d2137c5ff4f8df1ffd2e37c300cd8df0b632637c5d8ce8df1fa72a37c295cc8df15ef2237c2efcf0df16ad2c37c76b4d0df1eff2437c237ce0df6fcf2837d36bcc0df1fc52037c2894ff5f61432fd7c57acdf5f1fab27d7c786cef5f0c5b2bd7c2c1ccf5f09bd23d7c248cf75f1dff2dd7c7de4d75f73af25d7c7bd49c5d73af860094ebe2fee63afb4e790ebe2c5e7daf849c976be3c726daf8ee087ca29b5f0bb13ad7d34bcab5f0c7932d7d7abc8b5f1dff3cd7c77d4b35f1e2334d7c2c1c935f1f0738d7c7eaca35f0a6b30d7c57ac835f1e7b3f57d973c2b995eaf84009babe3b624eaf8aa29dabe15ea56afb65799abe2fee46afa55b9eabe2b625aaf84d89aabe2da24aaf86689cabe3da252af8b1798abe11f242af84d79f2be10625caf851889c02d95f15452657c5da4e95f16f92a57c33e4c95f162f2257c26f4f15f098f2c57c34f4d15f1e052457c2bd4e15f1ed12857c5c0cc15f15b12057c78ccfe5f09332f97c34ccde5f0b332797c5cccee5f09532b97c754cce5f17532397c234cf65f0ad32d97c7cccd65f16f32597c32ace65f1df32997c56acc65f160b2197c2f2cfa5f08ab2e97cd68cda5f60a30562534be3dea752f85d8954bed85e652f84de914be98fa792f8bfb964bed45e692f8ae6924be3b9a712f8646944be9c5e612f8404904be18927e2fae17978be19b66e2fb91782b6a9c5f15eb3b17c2facac5f1fab3317c29ac8c5f089b3d17c7f6cb45f0c6b3d225a8be14f64a2f8f3d9c8be3f56522f8535988be2f56422f854d9f0be18767a44ae17de73c2a896c2f85d8930be2a8a742f8eff950beb0fa642f9f59910be7c5a782f8583960be3e0e682f8fd5920be14d6702f8af5940be15b6602f8f3d900be164a7fcf8ee697f3e18923d32b7e7c2ec49f9f15453be7c7894af9f0c2533e7c7d648f9f17593de7c5fdcb79f1f4f35e7c263c979f5d6539e7c77fca79f1df531e7cf8b4879f09233ee7c2c1cbb9f1f0736e7c7eac9b9f0a6b3ae7c57acab9f1e7b32e7c77348b9f0c8d3e9c5e73e164a59cf8b0298bf2d39f0d3d24e7c26f4e39f098f28e7c7814f49961cf8f129424a839f15453f67c228cbd9f1693323d5bb3e10ca0c6ca767ccbac121d76cf85f085a62ad9f0bcd3367d333c8d9f424f3d67cd68cb59f15933567c32ac959f16ab3967d8d04a59f09533167c5d4c859f16e93e67c212cb99f0ccb3667d74c419694ccf84009d33e179a54cf8f919933e1a0644cf8b819e33e3c0658cf86569a33e3e9648cf86659c33e2d9650cf84a99833e2ea640cf85699fd3e2fa65f4f8ed99bd3e18e64f4f85059dd3e1096574f869599d3e2d56474f86699ed3e15d25b4f8b749ad3e6b464b4f84319cd3ea09e534f8fe198d3e1226434f85009f53e18425d4f85629b53e18524d4f844c87642ea9f1db12aa7c5514ca9f1f2322a7c2ffcf29f17ff2ca7c7ffcd29f17f524a7c7fd4e29f080d28a7c3034c29f0a0d20a7c249cfc9f0b272f27c225cdc9f1d6f2727c7cfcec9f0cbf2b27c2afccc9f09bf2327c76fcf49f0bbf2d27c21c4d49f0a712527c7a8ce49f16df2927c594cc49f16352dc75093e179a7c4f84119713e1a566c4f85959313e3e56744f84a99513e3aa6644f84699113e3e96784f86259613e3ce6684f86569213e196a704f8fb685ba2a09f08013027d7e3c809f0a813fc7c7d0415695f8f84009be3e179a4f8f86609de3e3eda2aa2abc7c2f34cf1f1e5323c7c7d2cf71f4db7065656e3e179a6b8fa3fb92e3e1406738f868194e3e2e06638f85e790e3eb41e7d8f86569763e75c66d8fb8c79363e3b52758f85749563e18e6658f8f399163e12a6798f84699663e61da698f85999263e2da215b0b8c7c2004a31f790f30c7c254c831f0a333f47c7a2cbd1f164b3747dcc3c9d1f528f3b47c2ba4ad1f16e93347c2ea48d1f2c013d47c5cc4b51f16d13547c3304951f09b13947d6d341569528f840098a3e17fe428f8bff9f23e3ffe5c8f8b399b23e3ce64c8f84b99d23e2ea6548f84699923e15a6448f84199e23e1716588f85999a23e1916488f84d89c23e2b62508f8b989823e116a408f84109fc3e3c425f0f8fc89bc3e122a4f0f85ea9dc3e11aa570f853e8593ace1f46db2387c8104f61f177b2d87ce604d61f0a6b2587c2facc285730f85e694c3e2f06630f8bda90c3e2c627d0f85da9743e58026d0f8f0e9343e2da2750f85749543e2b62650f8f399143e11a60b32bc87c2004b21f0bcd3487c78cc921f0c733887c26c4a21f15b13087c2ba4821f16d13f07c5874bc1f1e1d3707c2ea49c1f0a813b07c554cac1f1d533307c58cc8c1f1e4b3d07c2ed42e615a0f84009a83e2a8a4a0f8fa59c83e2d96520f84a99883e15a6420f8f199f03e18e65c0f86699b03e13624c0f8ad89d03e2ea2540f8b689903e1502440f8b109e03e1462580f85749a03e11d2480f86579c03e2b3a500f98a59803e1592400f847c9ffde3dea5ff7a36d9bfde3c4a4ff78be29dfde761657f78b9c99fde14d6165aa3fbc7ffcf7ef75f72dfbc2174d7ef3ae325fbc2974e7ef1f4b29fbc254cc7ef1e3321fbc242cfbef084b2efbc56c4dbef0cb526fbc5b443f4975f7ae7b957de195e65f7b4fb917de3f0679f78ed4967de820e76b6b4fbd96dc93ef76b738fbdbbdca3ef095330fbc78cc83ef0c733f7bc26c4bdef0cb905745bbde179a4ef78f299dbde3e9656f7865699bde9b6e46f785399ebde3ce65af78ea99abde11a64af786259cbde166652f78b5a98bde136242f78b689f3de14622c00ae7bc7ce4d9ef) (ReplayFast.packedGroup 6 0x1ffb233fc7eacf4ff0cfb2d3fc321cd4ff520904ce529fe1002727f8600949fe2ffe627fabdf909fe10327c7f850c971fea77e6c7f8564931fe1a82747f8fe0951feff7e647f8b1f911fe3baa787f84a7961fe1922687f8fc8921fe2fa6707f84a9941fe3ca6607f8540901fe2da224e8bfdfc2ec4bf7f157d37dfc7bf49f7f32513bdfd2efc5ae157bf85d899efe2f9a47bf864e9eefe2d3a5bbf8f7e9aefeddb64bbf8ffd9cefe2f1241bea9dfc8b54180163bf845190efe19b67dbf8b6d976fe3f566dbf8b35936fe190e75bf85038ba0aab7f0bb132dfc55148b7f17cd3cdfc228cb37f7a9934dfc3274937f08e338dfc7bf4a37f1e4530dfc7fec837f30df04045fafe11465ebf8bff9bafe2ad24ebf850c9dafe84b256bf8b1f99afe2afa46bf8f7e9eafe64a25abf96b89aafe3ff64abf8b498d2b2e57f17ff295fc55a4c57f0a19215fd0964f97f163f2e5fc55f45ae16cbf8600932fe2ad274bf84ce952fe11420a18b25fdeaec8e7d44bf869a875d2f17f0c012c5fdd4fc1a8168bf96b8922fe558a0a18b85fc2974a17f16a9305fcf774817f0c733f9fc79ccbe7f6341379fc254c9e7f08d33b9fc7e0cda7d573f8b9083502ce7f08f5325e51cfe2f9a7b3f845196cfe197a6b3f8b5e92cfe18da733f847194cfe3af6633f85499e5ea867f22b70fe75f4fe12a65d3f84699b4fe19564d3f8f959a482ea7f0b293a25554fed27e653f8afc914fe2ade793f8477984fab27f0c91052c5a4fe827e493f8ef79c4fe2f7e513f847f984fef9de7d1ea09fdcc7cfc7f08152f1fceaccdc7f0bb1271fc228cec7f775f2b1fc2014cc7f0c05231fc2814f47f1dd72d1fc5ebcd47f1faf251fc75bce47f1f71291fc5bc4c47f1e63211fdbf7cf87f4fdf2e1fc2dd4d87f643f261fda0fce87f1d772a1fc7de49bbd643f8bf6910fee90a783fa41f960fe3aee683f8bbc9bdba907f1545381fc25bca07f157d301fc7bf4807f284d3fefc281cbfbf08cd285b5bf7e12b20b8ea7efdd37cefbf1f792befc5bd4cfbf425923efc25bcf7bf63df2defdcf7cd7bf157d25efdaa2c3df973dfa6ef94f7edede1d76b1efc7d3487bf6f6f3eefc75dcbbbf284d36efc55f49bbf61df3aefc2b3cabbf170332efc8adc8bbf1e333cefc5cccb3bf095334efc2b4c93bf1f4b38efc32aca3bf08ab39635877e197a41df8be69fb7e18da5edf8ebd9bb7e3f564edf85759db7e18b656df8b0399b7e2d066cdea36fc7814f5bf17032d6fc8adcd5bf4ec7256fc78cce5bf0933296fc34ccc5bf0953216fc754cf9bf17532e6fc794cde716cdf9fea9337e12521e38ba6fc5514a9bf17cd326fc2c9489bf0cdb3c6fc5b6cb1bf1fab346fc59ac91bf1d7b386fc281ca1bf1efd306fc32f481bf0c6d3fafc5fb4bebf157d37afc23d49ebf748504b75dd7efa3e575f8f8f99d7ef6be475f84ac8793af6bf1f7935af56d7e2afa24d0b5afc200496bf1db139afc2ec4a6bf154531afc5f3486bf08a33eafc5bd4babf767736afc5fd49abf160d3aafc7834aabf0d0d32afc5cdc8abf0b1f3cafc23c4b2bf1ef134afc598c92bf425938afc28fca2bf09bd30afc7c3c82bf1e4f3f2fd327cbcbf16f7372fc89c49cbf157d3b2fd28f4acbf1fc5332fc32f48cbf0c6d3d2fc75ecb4bf0b7b352fc23ec94bf1fab392fc21aca4bf096b312fc7dac84bf089b3e2fc316cb8bf09db362fc5cec98bf16073a2fc33aca8bf0cbb322fc79ac88bf4b9f3c2fc5f3cb0bf1e05342fd567c90bf35a3382fc32aca0bf16ab302fc7aac80bf09533fcfc5d4cbf3f0ad337cfc78cc9f3f0b533bcfc2accaf3f15b133cfc26c48f3f0ad13dcfc2344b73f0a8135cfc7f443ae14b9f86009ce7e1322539fa1cf98e7e2d023822a1cfc3004fb3f0d412ecfc24a4db3f161926cfc5a0ceb3f1ec10b9c5567e1802659f8ed89167e1322799fb14f9667e2d02699f85a09267e2d22719f9a639467e15aa619f9cb19067e12ca7e9fbd4f97a7e2ea66e9f865993a7e2c16769f856295a7e3f0a669fa3dd954328d3f0cd10ad85ea7e1a665a9f8f859aa7e2e564a9f8ad89ca7e122a529f845a8208ac53f09911c1150a7e18027c9f8f349727e14326c9f8b90821e2993f0a5d3a4fcb7aca93f3feb324fc5d4c893f08333c4fc7dccb13f0af3344fc582c913f16ab384fcd68ca13f1db1304fc7c8c813f3efb3f8fc7f0cbe3f0823378fc818c9e3f1d453b8fc7e14ae3f0845338fc75c48e3f2b4d3d8fc218cb63f17e1358fc2e64d6a14b1f85f6831b2e63f6d1f298fc257cc63f0b5f218fc31bcfa3f76772e8fc2dd48db56d1fb28f9347e2fea751f8eb79547e157e7ceeb28fdc47c8a3f09593c8fc5564b23f1d4f348fc8834923f31b33e775c47e3ef2511faf0f9847e3bae411f8b9b9f87e3d6e7ceeaf0fd587cdc3f1faf270fc7c7cec3f099f3e775587ec3de661fa9779187e17627a1f84519687ecbde6a1f84029287e180a721f85029487e15de621f8f319087e3dea7c1fbaf79707e3dfa6c1f865e9a07a983f1d7b3a0fc23eca83f1fab320fc25ac883f089b3c0fc7f6cb03f1e6b3d225a07e1002481f8be69c07e15ea501fb3379807e2ea6401f85a99ffbe1a665fef8ad89bfbe13624fef8ba89dfbe3da257ef8b6899fbe2fa247ef85679efbe15025befb8b79afbe14624bef84359cfbe1a5e53ef864d98fbe12b643ef841d9f7be2f725defbd229b7be3e3a4def94d1879aaebdf1ffb2af7dc8bc180d65ef85d8917be114679ef9d59967bef9de69ef8b06927be3c1a71ef8f7a947bed45e0accb0f7d73bc83df52ef3f77ddbbcbddf4eef3777ceaccf9dd4eefac7785bdaeddf0bb12b77c228ccddf08052377c3014f5df0a052d77c798cd5df25532577c75dce5df0b7537b754bbe2f5e62ef858f90bbe2d3e7cef8f7a91b6ab9df15453677c571499df1fc53a77c7bd4a9df3ab33277dd9bc89df6e6f3c77dc3bcb1df09bd3477c7c3c91df32eb0f275c3be176250ef8451983be8db640ef85029fdbe3cc65f6f857a9bdbe10024f6f8ed89ddbe956e576f8ad899dbe1362)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8c1867da230616d6f0c1854dac3065382d0c1850ca4306a77ee0c18637a83062ec2c0c1b65fa03061642ff418450afd07de82df4191a0a7d062f1a09d4f7a0c77555e836d7167a0df4251e8374197ba0c550c3fddb7418400b5d06179a97418be6b9d0610faa7418abeb1d06113a87418f8ebed0612debb4185c7b6d0619229b41d0a0bad0618deab418eeab2d06dae28b418656bcd07da82b341844db4d063f5693418f2db8d061772a3418697b0d079a8283418ec2bf5063f92bd41a063b75062f529d41ae0482a03da83081956a0c2b259a83080146a0c76c5ea831f235aa0d0425aa831f914aa0c5f4dca831fd352a0c254d8a831d5342a0c794df2831f335ca0c2a2db2831e8b4ca0c5b4dd283177354a0d894d9283175544a0c7d55e2830b6558a0c2a05a2830be148a0c5e95c283b8810560685061322c141f920a05065382fe41850caf9061032de41a9dfa79062f56ee418635ab9063f56ce418535a39063ed6f6418575ad9063c36d641862da590619b6e6418b9da99062c0ec6418583a19061a76fa418b08ae9061952da419ca1a69062f2aea41e520aa90616463fd4e520c33351483089504aa7c9061136b2418f4db49063f56924184b5b89062f56a2418b1db090642e2b440c120c7685f8831e615e20c31bdb8838f814e20c55a5d88309e55620c286598831e9b4620c25ade883163b5a20c7bd42d29d44185d8a51061146e4418bffa91079102c4418bfaa11062c1af8418f06ae106121ad8418693a61063e2ee841869baa1062adec841858fa2106117ef0418b5fac1062f7ed0418f78a41063e1ee0418aaca81075b02c0418ed0a010672a2ff81c7c0afe062ad2df81850ca7e061536ef818535abe063cf6cf818f7a82b331f030c017bc0c5f356f03f3816bc0c28652f03089b73c0c2a6d4f031e9b63c0c7ead0f030a6b7dc0c25ad770317ab6dc0c301d3703163b75c0c350557031efd65c0c31951703089d054a7ce061802b3818be6b4e06193a93818f4eb8e063dfaa3818ffdb0e06180e83818fd5bf60614d6bd818bd5b760618769d8186a0bb60618ca0a94d6c0f56059b03095f46c0ed605eb031df528f76d606d27e0c7eeac0c5f352b03081572c0e26054b030a6b62c0c27ad0b030a9b7cc0c2eed7303e1816cc0c25a53303169d74c0c7a755303156964c0c32c43ae989818f3dbc606180eb1818566b46063dfa91818abebea03c3030c0150c0c26458303081940c0c2865fd0353bf5f40c2b25bd038e814f40c3505dd0317615740c5ead9d031fab0eb563a061802f6818fe0ada061142d6818590a5a073502e6819928a9a0678a2c68184eaa1a06159afa81851faea0684b2da8184fa831fb350308017540c76c555030bcd6540c7c8d1503087d7940c55f565030a3f6940c793d25031dd57140c324545036d716140d042505031f917e40c32b5790317d36e40c7f4d390309537640c754d59031e536640c7ccd19030a8b7a40c7a2d690316d36a40c5dcd29030a817240d894d49030be16240c5e9509030ac17c40c7d55710309996c40c7d45310317057440c75c55103158d043172206180288818aa2bc2062ffeb081a6d6b4206cc6690819691b8206fd1aa081b1dfb0206effe80818ac2bfc062b8abf01fc00b7c0610329f01850cbbc06a77eaf018564b3c063b428f0186a0bdc063f82b7018450b5c07bc029701fd80b9c070602a7018b8bb1c063e7e8701865f9f47bf60308015d80c2f35b60317ff4d80c7525d6031f375580c7f5d96031d574580df50de60315595980c7bf5a603087d4980c55f5c60317575180c58dd86031dd5206360c062ffefd01f680af406142edd018aafa74063abe7d1ef680c20055a031db16680c5ffd1a0381017a80c29456a0316516a80c2a5d2a030b677280df50d4a0315596280c7bf50a03087d7c80c55f572031f676c80c345d32031dd57480c3245520340c76480c7e45120317d37880c20cd620309536880c5d4d220317b37080c34cd42030a696080c59e4156181018bffbf807cc02be01c30082dbbbc0308014f00c76c5dc0308e15700c2b859c0315474700c5565ec0323435b00c5a65ac031fd34b00c754c2ee5e6018bffa98070c02c601844fb88030c030bcd7d00c7c8d74037d1f6d00df50d34030a3d7500c58f554031e3d6500c5a8d14031efd7900daeb56403157d6900c553d24036db50f1f788062a8aa2018bffb080614fe820184bfbf006111ebc018aacb7006fd7e9c01b07fbb0063afeac0184c4b3006148a8c01bc25bd006ecfeb4018557b500616ea94018abeb90062cf2a4018b1fb1006596e8401b67d856c3f0030bb15c00c5f35b00308a34c00dea65d00309695400c32759003169d4400c7a75e00315695800d56fda00308e34800c7bf5c0030b715000c5a4d80031ffb4000c7eacffff1eeb2fffc5aecdfff15bb27ffc32c4897d77ff8aa295ffe2ffe67ff859291ffea1267bff853f96ffe12fe6bff8f9392ffe152e73ff8f9b94ffe16de63ff844f90ffe3e7e7dff8447977fe2abe6dff8aac937fe3cc275ff8600957fe176265ff8be6917fe114679ff8bff967fe94fe69ff85b8927fe3e1271ff8b84947fe111261ffb07f907fef5327eff84b497bfe193a6eff8b4e93bfe2ad276ff847195bfe3dfa66ffb76d91bfe1a827aff8ffd96bfe100e6aff860392bfe3f5672ff843594bfe14d662ff8bcd90bfe3c767cff852d973fe3e766cff8f03933fe3e0e74ff8b6c953fe3c9a64ff8b1f913fe2f2a78ffa12c963fe12aa68ff8ebf923fe178270ff8491943fe2c721e82b07fc300481ff08a33fbfc5ffcbeff099137bfc28649eff53bf3bbfc5d84aeff08a133bfc5c848eff557f3dbfc75fcb6ff425935bfc58fc96ff157d39bfc7bf4a6ff325131bfc7fec86ff72bf3ebfc7eacbaff0cfb36bfc321c9aff099d3abfc7c4c11c5557f8be6995fe1146457fbb3f9e5fe12fa597f8abe9a5fe3e3a497f84719c5fe150e517f8b43985fe10d6417f85359f9fe3b765e7f863d9b9fe3d764e7f8ea6912faecff08a32b3fc7bf4ccff) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe155b0c2f5596c31d5545b0c2a05e6c31fd106906cd862a8ad3618bffa4d861552e3618b54a8d86155ec3618ea1a0d8615f2fd618591af586160edd618fd5a758619f6ed618f72826735ac3080166b0c2f351ac31f337ab0c32cd6ac309536ab0c5d4d2ac317d372b0c31cd4ac30b7362b0c2d4d0ac30ccb7cb0c5ba572c308e96cb0c32b532c3166d74b0c7aa552c30a8164b0c2f8512c376cf78b0c76643b21b1618bffb45862abe916184deb8586111ea161ef50b0586100281618aa2bf986179abe618bffb798737429e61f030bb986124aae618612b3986129e8e61ea50bd986993eb6618ebfb598744c2966184e4b99863d92a6618656b19863e9686618465be9861996ba618b65b6986dae29a6184a9ba9863aa6aa618ba9b298615a68a618be9bc9861416b2618679b4986145692618669b89871f420a80d130c5ffd84c3e4614130c5ba5f8c308e95e30cdfcdb8c30aa94e30c5aa5d8c31e055630c2abd98c31fcf4630c750de8c357095a30c2675a8c30b074a30c7eac19f5e46185e6a918618e6c4618539a11862ce6f86184a9ae1863aa6d8618ba9a61863ca6e8618479aa1863e96c8618615a21862da6f0618419ac1862c16d061a104a418740c20cacf030f6285ba41a0618400b01863b628061c7d0bfe861502bfa185f0b7e862f4a9fa18560bbe863b22afa18f88b3e8613a21d70c7d0c7c8def430bff5bd0c7aa5af4320034bd0c2c45cf431f8553d0c76458f43165943d0c7e65f7431f195dd0c79f5b7430a13056266e862a8aeba18be6aae861146cba18bffa2e86153af3a1d8d0ace863afed3a18629a4e872c42e3a18612a8e861646c3a184a7a0e86160efda18fd5af686190edda18b5ea768611c6eda18609ab687ad42cda185e6a36862ffef5a1d0d0ad6861392d5a18656a5686dae291a0f2d0c7e4d4b430b93047171686179a85a18f99be6861966b9a184a9b66862ea699a18639ba6861616a9a18665b2686195a89a1aeb8bc686959a16e8d8d0c5ffda34345bd48d0c57942c7de1a18ec18d3a343431f2360d0c5ba503435d717f50cdfcd7d43e3c1066577a862a8a9ea18bffbba877142aea18bacb3a86129e8ea18447bda86e59ab6a1ea50a4a83ad430bcd4b50c7c8dcd430c735350c29cd8d4309534350c754df5431f4b5d50c32adb5431ecb4d50c32b5d5435d715550c218d954309c94550c7695e5431f035950c2cf411d9d2a19b1585ba3254315b17150c26c5454308016150c76c505430bcd7e50c5b4579430cd16e50cd31d39431d717650c32b559435d716650c7f45194309c97a50cff9c2dd1b4a19e5182a03a9431f334a50c32cdc94309535250c5d4d89430c734250c332df1435d71120d6e287d442d8a18aa2a62862ffee8a18629aa2863afec8a184dea2287fc42088ef850c5f35614317ff6850c25f52143157d7050c7c754143163f6050f7c850143155f7f90e78857e436d712eb877c86102a9f21e190bbc862a8aaf21d190b3c8618a6cb20c790c2c8dee430b075b90c221dae431fab4b90c59adce4317ab5390c5aed8e4315bb4390c28edf64344a55d90c3255b6430d354d90c3195d6430d415590c5c8412e9cb218451a2c862d7af3218471acc86190ed3218fd5a4c862c0ee3218583bf483464317ff29b270c862ffe83218afa94d93fa43605b05916f48611f20aaeee90c5ffd3a43ea217690e18855a4396216690c75fd1a430a5d7a90e78856a431efd6a90c7fed2a431fab7290c321d4a4342596290c58fd0a4316bd7c90c228d724308e36c90c304d324309bd7490c7c8d524317ff6490c223d12433feb7890c5d4d6243160b6890c5aad224335a37090c218d424317056090c2b15024315855f107f886993e094edf10c7935bc431743376d678862ffeee218abeab8862c7ece2184a7a3886dae2f6218eeaad8861922d621b446943c32c4315457310c5ffd4c43a2214d10718862a860b22c310c5ffdf4430c795d10c5de5b4431d7f4d10c5af4f095ea2185baaa8862d7adc20e510c564d14430b830fe17c8862a8ab2218b02b4886178a92218fe2950cbc4435d710574688863df2c221857ca08863f9efc218557af087604222b6ee10c5ffd38430b797610fd0855843157d6610c58fd18434efd2bf27d0861146b4218f7eb50863ff694218fd5b90862d76a4218addb108619f684218643be08611c6b8218609b6087af82ffc0cc10c56c5d04309b15410c234590430ad14410c20c5e0430a3113406c0863c66d0218599a408612a6e0218469a80863e96c0218f39a0086bae2578effe0c5ffd7f831d7f6fe0d09653f830a5d77e0d8d055f83174367e0c58fd1f833ddd7be0c57956f830aa904ce75f062ffe97c18b21b9f07f782a7c1b76db1f063c9a87c1be66858fbf78308a35de0c5ffdb78316934de0c253dd78309bd55e0c223d978372cd45e0d3bf5e78309b159e0c58fda78317d149e0c5794897de3c18ba9a8f062e0ac3c18b558218b078308a37ee0c7f6d7b830c3b6ee0c7ead3b830a6b76e0c321d5b830c071741737062cc21e46c6e0c598413edf5c185baad7063bead5c18b2ba570616f2e5c1a55b85ac34b830bb162e0c55150b8308a37ce0d424d738308e36ce0dfb5c164999c1a77e828fbd383157d54e0c7bf593831ffb44e0c7eade38308eb58e0c22ec49a1d1c1b49f87fbb23830bb170e0c5f35438308a360e0c5ffd038317697f60f51057d831ff16f60c57e53d830c057760c28155d8316c76760c579d1d8309d77b60c5ebd6d831d6f6b60c5dbd2d830cef7360c77bd4d831f716360c5bc50d836fdf7d60c283d758382416d60e530535830c9d7560c5a75558315696560c7bf5158332517960c7fed65830c076960c7ead25830a6b7160c5ead458308eb6160c7c1d0583dcc17e60c31bd7983217179c077307a9829cc184b7bb3063baaacc1b6b8b3306fa128cc1ba0cbd3063fdeb4c184fa82c8ba983178d1cc2653061802e4c184c8a93076e82c4c18f7ea130664a2f8c18ffdae306180ed8c18fd5a630614d6e8c18bd5aa3062bd6) (ReplayFast.packedGroup 6 0xa55184d8b154619a28820c2a8c2c45f2a30a315ca8c26c5b2a31e334ca8c9f35d2a3095354a8c262592a309b344a8c958c7309f151869eac546137ad1518b5eb220322a3500d05e6785463baabe50d0a8c5ffd82a315d540a8c7f55fca3163f5f28cb2dd1ca1de518f29a794616a6ee5184a9ab9462ea6ce518be99e3931ca30cf5346b7d9461146b6518bffb59463af696518bbdb99463f56a6518535b1946160e86518b43be9461646ba518b91b69463c869a518471ba9461906433ed528c5f3594a331514628629462fa6f25184a9ac9461516d2518f45a4946c4a61754f128c76c544a31f236128c2ffd04a31fff7dc87f14618e6bc518b39b714612a69c518ba9bb1463ca6ac5184e9b314610669390c628ca88c1145f451d028ad147c8a2d451d488a51463d9216e8f228c2f3548a30c736228c29cd08a316737c28c254d70a31d536c28c5d4d30a31e537428c23cd50a31f4b6428c30ad10a316d37828c20cd60a3160b6828d082520a30cad7028c2725d7c1a0518400b0146bae28051850abfe463e96bf918465b7e4619969f918b65bbe46dae2af9184a9b3e463aa68f918ba9bde4615a6b7918be9b5e46141697918679b9e461456a7918669b1e4737c20850c3c8cae842f99fb918f64aee4617c2db918ec8a6e463e22eb918eb8aae46160acb9184cca2e461932f3918b9eace4615c6d39185cc82b132723080171c8ef64547230a8161c8c239507230b117ec8fcd845699bd918ed8b764617c29d918ec8bb6463e22ad918ad8b36463ea21d70c6c8c56243ae1f5918568856c36b2317ff6ac8c20552b23a5912bf2796461352094ed2c8c5ffd8b23094f42c8c5515f32317cd5cc8c228db32317ff4cc8d7595d32309a954c8c75fd93230c5344c8f0645e32308e958c8c5b25a3231fcf48c8c32f5c32316bd50c8c7be59921c19185ffa06462ffefe918fffafa4618e6de918b39a7a4612a6ee918ba9aba463e66ce918479a3a461066f69185c5ada4670d6d6918f88a5a463f0ae6918fc8a9a462cb2c691853e82f530d2315457d48c5ffd752381116d48c557d352384917548c249555230c256548c5d651523094f7948c223d65235d656948c75fd252315dd6e4878a4617fea2918639b0a462b9682918474bf24615d2bc9184e485973b92317cd4e48c228dd9230cbd5648c5af599230c6d4648c75ede923177b5a48c7eada9230a6b4a48c2c1dc92316875248c238d892315f53ea5612462f9af8918451ae2462ffed891869ea6246137ae891865eaa2462d7ac8918447a224618daf0918ebdac2462ef6d0918fd5a424614d6e0918ffda8246160ec0918b43a02474222ff118471afc461826df11e888a7c463dfaef11843eabc463afacf118b89a3c46129ef7118b1fadc46bacad7118648a5c463afee71185e6a9c463e46c711c988a1c463b22fb118be9aec463fa6db1184a9a6c463aa6eb118fa5aac461956cb118bb9a2c46195af3118431acc461392d3118b8282663262308017188c76c546230be16188c5f850623f5117e88c254d7a231e536e88c7ccd3a2308f37688c2a055a231d716688c7aa51a231f850b2c7d4462a8ab51185ffb54462ffe95118639b94462b96a511d488b14462cba851184e4be44611d2b9118b54b6446155e9911857cba4462bea0b22d488c20059223241b4488c2ba5e22316cb5888c7aa56941d1118bffa44462bbae111bc0a875fb422315456088f9684114581118bffbf847f42257e4df08c2005bc231f334f08c32cddc23c5a15708c254d9c2317534708c31cdec230ccb5b08d75c5ac233a7d4b08c248415d1e611b6b8a98463baac611aeb8a1846c9ca45d0fd08c200574230bcd6d08c5ffd34238c117508c272554231ec96508c32b514231f4b7908c232d64230ccb6908c5b2d24236d717108c254d44231d536108c5d4d04230ad37e08c5f4d78230a0b6e08c33cd38230a2b7608c334d58230a816608e3e84129d8c118bffbd047bfc2b4118b74b5046bae294118fa5b90461196a4118665b10462d968411b6b8be04612a6b8118ea9b60462ea698118569ba0462fa6a8118505b204619e688118515bc0461966b0118669b4046129e90118400b80463b62a011c7d0b00466fe680118540bff86160abfe185f09a29bbfc30bcd4ff0c31cddfc30a7357f0c59cd9fc3095347f0c754defc317535bf0c794dafc31f334bf0c23cdcfc31f4b53f0c30ad8fc316d343f0c20cdf7c3160b5df0c32b5b7c3212775f066f8617c2e260f5f0c200557c31db165f0c5ffd17c3806104a77cf861002b3e18ed8b4f86179a93e18be6b8f863e46a3e18bffb0f862fda83e18556bf78719c2bde18aceb778612ba9de18aaebb7863afeade18aafb378779c28de1fe70bd7867fd6b5e1aa10b5786993e95e18ba9b97862b66a5e18eb9b17863ee685e18b05be7862d56b9e1848cb67866b4699e18fe1ba7861046a9e1e370b27862dd289e18639bc78612e6b1e1b1a0b478612a691e18569b87863c26a1e18489b07863ca681e18fa5bfb861916bee18562b7b86195a9ee18582bbb863adaaee185b6b3b863ae28ee18b4cbdb86ed9eb6e1848ab5b86162a96e18ac8b9b861502a6e18f1082e238dc308014370c2f35f5c309c95d70c7b25b5c30cad4d70c7d2dd5c316cb5570c254d95c30ad34570c31cde5c30b0b5970c334da5c30ae94970c2a05c5c309215170c245585c30b354170c7cd4ad9dfce18bff95f9379c30bcd6e70c32cd39c32a6b7670d3b1d59c317536670c5db474d58ce18bffbd387e142b4e1d8b0b5386102a94e1abf2b93862ffea4e184a7b13862a8a84e18bffbe386bacab8e18ebfb638618a698e18afaba386179aa8e185ffb238766c288e1c070bc3861392b0e18656b43863e9690e184a9b838618e6a0e18ae5b03862cba0ae8c070c2005fec30bff5fb0c5ffdbec31fff4fb0eb585dec308e957b0c31cd9ec3167347b0c254deec317535bb0c794daec309d34bb0c23cdcec3083353b0c2e2d8ec3386b43b0c7e15f6c31f115db0c7645b6c31f914db0c5965d6c3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde718bffa79c61586ee718629ab9c7ff62ce718ed0a39c69b8af6718bffad9c6d832d6718bffa59c6146ae6718aeea99c754e2c6718b3087bdb0ce30b077d38c221d74e31fab6d38c59ad34e317ab7538c28ec9149aa718400b29c62a8a8a718be6bc9c61146b2718bffb49c63eb2927184fcb89c66386a2719691b09c6197a8271850cbf1c6fd1abc718554b71c6f5329c718636bb1c63af6ac718fd5b31c63ff68c718b03bd1c6160eb471c628b51c63dfa94718430b91c61742a4718b1fb11c62d7a8471843ebe1c61502b8718471b61c6129e98718aa9ba1c62e26a8718648b21c63aa688718491bc1c619e6b0718f41b41c62cb2907197a1b81c63b0a0aaed038c200580e30a614038c7e841501ffb18bffafec71d62dfb18acea7ec62bbaefb1937fabec63bbacfb18aafa3ec616f6f7b18bbdadec63deed7b18435a5ec614d6e7b18eaca9ec63b0ec7b18b43a1ec7c762fbb18bffaeec616f2dbb1fed8a6ec62c7eebb18aa2aaec61146cbb18b5ea2ec62efaf3b18471acec61286d3b18b22a4ec63c9a1e92f1d8c5ffd47630aaf61d8c29e50763f5b140887f6c62ffebdb18eeab76c6dae29db1a878bb6c62ea6adb18419b36c619668db1909395f93eb630bcd5ad8c7f35ab631da94ad8c2ba5cb630c7352d8c29cd8b63167342d8c254df3631d535cd8c5d4db3631e534cd8c7ccdd3631ff354d8c5dcd93631fcb44d8c20cde363160b58d8c5ffda363094f48d8c5ffdc3631d8550d8d5f958363080140d8c2f35fd63e2515f58fc0c5bd630a814f58c2875dd630b115758c26e59d63093115a663ac62a8af6b18bffadac7dfa2d6b1863ca5ac6198ae6b185a2a9ac70862c6b18bb4a1ac63eb2fab1e618aeac62abedab1f718a6ac62baaeab18feaaaac62c7ecab1b6b8a2ac6fa12f2b1c898acac76c62d2b18f9ca4ac6179ae2b18be6a8ac62ffec2b18abca0ac63f9efcb1dd98af2c618dadcb18bf6a72c63a86ecb184b4ab2c771620cace658c324519631f917a58c5f4d69631fd36a58c254d29631d537258c794d496317b36258c5dcd09630a697c58e5cc46799b8b18400b62c6179a98b18bffba2c6137aa8b18fbeb22c6111e88b1ef28bc2c68412b0b18ba9b42c63da690b1ef98b82c616eaa0b1f418b02c722a280b1860abfcc62adabf3185b295e5bbe630c014f98d5c25de6368095798c2c1d9e6353bf4798c7eadee6317ab5b98c33edae636cbf06a065cc61002e73185e6a9cc6a81ac731f418a1cc616cafb318ab69a2e376630c016d98c5515366308a37598c5ffd56631d7b6598c2ded1663177b7998c23ed66631fab6998c21ad26630a6b7198c25ad4663089b6198c256d066316877e98c79ad7a632f436e98c253d3a630c917698c7e455a6317d36698c254d1a631e537a98c274d6a6317b36a98c2a2d2a631e8b7298c2d2d4a6362536298e24c50a63167d7c98d59a5726316bd6c98d4efd326308e37498c2d0d52630d416498c5914853d8931a063bc4c62eaab1318eb2b44c616ca0a68c898c2f35c26317ff5098c29b582630cad4098c7595fc63094f5f18c3245bc630a7d4f18e29443f21ee3198e1ab8c65a46ce31865ea38c62ffef631eb18ad8c62cf20aaeeb18e98c52c6317ed7318fc885e2a1a6318600b18c62f9a86318bffbe8c618daba31bd5db68c63af69a3185bdba8c63f56aa318435b28c63ff68a3184adbc8c617f6b2318f7eb48c718a29231a39fb88c610faa2318b1fb08c616fa823184a7bf0c63baabc3184a1b70c6818e9c31a14fbb0c61552ac31a9df83503986317ff4618c28d5e86331c35a18cb48da86321714a18c59e5c86315795218c2abd88632f430fe7610c62ffef83185bc87bdb706315456c18fc8841649983184b2825d3d06308015418c345590630b154418c2d94b211f0318400ac0c63ca6d0318479a40c66dc60a80f018c200540631db16018cad3500631d717fe8c2c457fa317e16fe8c2a053fa31ec904cc7bf462a8aafd18bffb3f47ada28fd18aafbdf46146ab7d1cae8b5f46184a97d1857cb9f463df2a7d184fcb1f46155e87d18fe7bef463deebbd18eacb6f462ffe9bd184debaf46197aabd18447b2f462d928bd1c9e8bcf462fdab3d184a7b4f462d5280e0c9e8c5f35c7a317ff51e8deaed87a30c6d41e8c75edfba3094f5ee8c7eadbba31d854ee8c5aa5dba31ffb56e8c23a59ba31efd46e8e3145eba30c735ae8c21f5aba361090b1f657462a8ae5d18bffa97477da2c5d18f7ba17463ab2f9d1d0e8ae7462eb2d9d184a7a6746111ee9d1ff68aa7461802c9d18be6a27462fdaf1d1f9f0ac74616ead1d1f470a47463e3ae1d1844ea3c8343a3fed160e8fcf8503a30b754d107fb476b228690df68c5515bda317cd4f68c7d65dda331c35768cb48d9da30cbd4768dfa35eda30c6d5b68c57d4983dd6d18bffa5b469b8ae6d18bffa9b47fea2c6d18f7ba1b47f1a2fad1f168aeb4782a2dad1bd5dacb4335a322b77568c2ccd55a3b0216568c234d15a3179d7968c76a4ffc1b2d18bffb4b4754a292d1f0a8858fbc5a315455168c5ffd85a30c254168c5d65f9a3094f5e68c223db9a372cd4e68d3bf5d9a3d4a15668c58fd99a31fd54668e9345e9a30b755a68e1a45a9a3179d4a68c26a5c9a3fc516a28693462f9ac4d1fb288ae8309a3088304717e3462a8ab8d18be6b63462ffe98d18bf6ba346155aa8d1e068b23462eb288d184a7bc346111eb0d1a77eb4347a94290d18b1fb83463faaa0d1fa28a338381a317ff4068d4b95ba41ff518aa2afd462ffedf518faca7d4613f2ef51d0a8abd465a46cf5198e1a3d47c2a2f7518b1fadd4776a2d7518abea5d463dfae7518603a9d4614d6c7518f83a1d478c42fb5185bab6d4376a37abb552876d4610029b518600bad462ffeab518abeb2d463dfa8b519928bcd463ff6b3518fd5b4d4611d69351867db8d462bcaa3518aa1b0d46d97e835184cebf5461a82bd518554b754612d29d5185a0bb546129ead518557b35463b0a8d51c2a8bd5461502b5518f29b554612a695518f19b95462b62) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa4984a9b292615a68a498be9bc9263c66b2498695b492615669249dd04b89262b62a2498411b0927b31282498ba8bf12614061738de24c794db89309534e24c78cdd8930d2b5624c56c5989309b14624c208de8931fc35a24c5d45a89317d14a24c280dc89309835224c5ce5889309394224e2625f09340370b6c6e1261002d8498600a61270712e849c7c4aa1262c32c849840ca21263e42f04986a0ac1261682d0498f60a41261502e0498b9ca81261622c0498501a01261046ff898b95afe261156df898ba9a7e2615a6ef8995a6abe262e66cf898fe8826c31f130c017bc4c5f356f1309296bc4c34a52f13d98973c4c35054f130c6d63c4c2f950f13157d7dc4c2675771309836dc4c7f0d3713320375c4c34ad5713172b65c4c22ad1713095379c4c5d4d67130ad369c4c7ccd271308f371c4c5bcd4713083361c4c5ccd3c1183898505bf6262c16bd898f05b762612a69d898ba9bb62611a6ad898f99b36261a668d898b95bd6261866b5898ad8b562610469589dd04b96262ea2a5898501b16262e728589849cbe62613d2b98997a185b63b3130c014cc4c5f35d31317ff54c4ec8259313e1090636626262f9af1898bffac6263ca6d18985a9a462619a6e18984a9a86262ea6c1898569a06261416fe898695afa262d56de898b65a7a276412ee898411aba263f86ce898636a3a2680c6f689869487f3b6d1317ff2e0c75a262ffe9689c244b9a264346a6898aafb1a26146a8689cd44bea272012ba89d544b6a26c452a110cd44c5ffdd513c2892bf26aa272012ca89d088a2a26190ef2898b43aca263f56d2898535a4a261136e2898feda8a262ef6fc08e144c2005051315457e44c5ffd791316f96e44c33e539131fcf7644c2abd59131e056644c7615191308617a44c2e8569130a816a44c794d29130b537244c254d491317536244c282dde1184898bffbe2275112b889851ab62263faa98898aafba226b352163ed444c5515911317ff4444ecc25e113d9f15844c5be5a1130cf94844c7f3dc1130aaf5044c7615811309bd4044c223dfe131e055f84ebc25be1317534f84c582dde1316ab121b6bc261002cf0985a9a3c261a66f70985f9adc261816d709dd84a5c262b62e7098558a9c261386c7098518a1c263fb2fb0985e482a03761308016d84c234536130ad17584c2a05561388216584c5ea5161309b17984c7b0c1371b3098aa2b4c262ffe930984c9b8c262c4aa309d088b0c26190e83098b43bf4263f56bd098535b742611369d098fedbb42618d6ad098bbdb3427f8128d098aafbd42672c6b5098fa5b5426119695098665b94261596a5098b65b142612a685098ea9be4262ea6b9098469b642615a699098be9ba4263c66a9098505b242619e689098405bc4261966b1098b55b442613e691098669a7823c2130b295084c34a582130d414084c7f3dfc131e695f04c7815bc137f850557678262f9aee098bffab826137ace09865ea3826111ef6098636ad8277412d6098554a5826908ae60984b4a98263a8ac6098f02a1826155efa0990318c6ab741308016d04c300534131db17504d4efd54130d416504c7f05141316f57904f76441501b2098600b48262ffe9209a422b88262ad2a2098f02b08261a828209849487f3bf8130c015e04c5f35b81321714e04ca705d8130cbd5604c31b5981315694604c7a753b01f4098bffad027e012d4098536a5026afcae409ea28a90267fd6c40996f5a102618e6f8098ba9ae02612a6d8098419a60263ee6e8098b05aa0261056c8098b55a20263e96f5f0f804c5f3560130c6d6804c5bd5e7c190098400b80263b62a0098aa2b0026179a80098bffbffc7b3e2bff18f2cb7fc63eb29ff18bacbbfc63deeaff184a7b3fc6111e8ff18bbcbdfc62cc2b7f1aeb2b5fc68b7a97f19ff5b9fc65bd6a7f1852eb1fc62ea687f1ea28befc61066bbf18fb9b6fc615e69bf18b05bafc61056abf18b15b2fc62d568bf18639bcfc66b46b3f184a9b4fc63ca693f18fa5b8fc7ebe2a3f18fe6b0fc6139283f1c7d0bf7c61502bdf185f0b77c63b229df18f88bb7c63ae2adf18582b37c6158a8df185cc83263ebe30bcd5af8c7c8dabe3e2514af8c32b5cbe3c9f152f8c26a58be31d4542f8c5c15f3e3f0315cf8c31f410c5d9f18bffa67c6db8ae9f184a7aa7c6197a96f0e4f8c200513e3d45178f8cffad63e32deb68f8c31cd23e3175370f8c254d43e3083360f8c7dcd03e3160b7f78c20ad7de316ab6f78f89453de31e537778cd68d5de30a816778c2b151de30b117b78c7e14fc0db6f18bffb25c3ade31d655f1865bc61002e6f18be6a9bc61146c6f18bffa1bc61a7afaf184deaebc62d7adaf18447a6bc772e2eaf19691aabc7bae2caf18aafa2bc63ef2f2f1e078acbc665d6d2f18f7ba4bc66386e2f1bacca8bc65382c2f1bf46a0bc6f532fcf18636af3c6c97edcf18471a73c63af6ecf185bdab3c63ef6ccf1a60fa33c63f56f4f18435ad3c62cd6d4f185baa53c63ff6e4f18b8da93c612b6c4f1842da13c63dfaf8f18b89ae3c651d6d8f18ba9a63c616a6e8f18699aa3c61362c8f18ad8a23c62fa2f0f1adebac3c61802d0f186a0a43c616d2e0f18494a83c615b217b8e078dcc7501e317cd7fb8c5ffd7ee30c6d6fb8deaed3ee31d7b77b8c23ed5ee31fab67b8c25ad1ee31ffb7bb8c79ad6ee31efd6bb8e31452ee3087d73b8c58fd4ee30c9163b8f19c50ee308017db8dd66576e329c16db8c2b2536e30aa975b8c218556e30ba165b8c2a0516e31e5379b8c554d66e3095369b8c754d26e30b7371b8c33cd46e3165961b8c751506e31f857eb8c26657ae317e11340775c62f9a9d718bffbb5c72ae2ad718636b35c6f5768d718ebdbd5c63f56b5718ffdb55c718a28170cab8c5ffdcae317ed52b8fc8858ae391c142b8c7bddf2e309616e906e5c62ffed971851aa65c63faae971c0b88557b52e308f52231725c6146a89718feabc5c62abeb1718b1fb45c612c29171852eb85c6179aa171b6b8b05c6ce7e0cacc0b8c58fdfce31e61212c6f9c62a8a) (ReplayFast.packedGroup 6 0xa4698bffb11a70f528469f9f0be1a615d2b869f2c8a1a43b0d308014c34c2f35d0d317ff5434c2bd590d3ff294434c56c5e0d309b15834c3345a0d316d14834c7b45c0d31fcf5034e1ea580d3dfa94034fdca5ff531ef75fd4c75656f51dfa98bffa7ea69b8aefa98400abea6179acfa98bffa3ea79752f7a98f7badea7e7c2d7a9c348a5ea615d2e7a985d4a9ea62c3ac7a9915e82a030f530c737dd4c79cd775309536dd4c234d37531f4b75d4c32ad57531f2b769472ea62ffe8ba99180bcea617bab3a98ebdb4ea62abe93a98fd5b8ea618b6a3a984a7b0ea7fb5283a9c2d495f93fb5308015ed4c2ec5bb5315454ed4c2625db531fd156d4c20259b530a8146d4c2215eb531e535ad4c2d4dab5317394ad4c254dcb53175352d4c280d8b530d2b24a0616a63b62f9a98eb8ae6a64d02d9a9a763a66a61622e9a986818b9b3535317ff64d4c85c51353155f78d4c5bd56353a1a968d4e06a5235317d170d4ffca41361a1a98aceb06a759529008c0d4c3005fd538ca95f54c3505bd530b414f54c2705dd53aca95754e40259d5323014754c2b75ed5317e95b54c75edad530b7b4b54c5dedcd531fab5354c21ad8d530a6b4354c316df55316075d54c256db55316874d54c5515d55308a35554c5ffd9553ff294554c56c5e55322b75954c26c5a5530cd14954c7f3dc55388215154c2abd8553eca94154c5ce5f95316c55e54c3215b95340374e54c230c11c5eca98b5e85a0b595317ff7254732a62ab257e4c654c3005e95317ff5a54c7f05a95308a14a54e92a5c953eb295088692a61002c4a9c804a12a64602f8a98ebdae2a616f6d8a98fbda62a63f56e8a98435aa2a62cd6c8a98bdda22a63b76f0a984ddac2a617ead0a9869aa42a7fe52e0a98ad8a82a62da2c0a98540a02a692de0974ff94c78cd7e5317336f94c254d3e530ad37794c7d2d5e530cab6794c22adda518f298ba8beca3ee530beb5b94c7fadae530a6b4b94c25adce53177b5394c261d8e5323014394e84452011fb298bffaeca7e652db29e9948557b365317ff7594c5a1d56530a6b6594c5ded165323017a947cca6146ab32985eebea23a65316f54994c56c5c6531e335194c5ccd865309534194c2b4dfa531f4b5e94c32adba5308ab4e94ce58dda5335a33c0b6b4a63ef2cd298bffa34a76a52f529a6e2bc4a36a5317ff6a94f19c52a5317ff7294c2f754a53155f6294e81c50a531e537c94c2d4d72530cd36c94c254d325317537494c2b4d52530d2b6494c5aad125316cb54b87c4a74e92b129f7e4b44a764529129db44b84a63cc2a1298bffb04a62abe8129df14bf8a7f512c670df14c5ffdbc53c6714f14c2005dc5315455714c7c8d9c5317ff4714c5da5ec5316f95b14c33e5ac531fcf4b14c2abdcc530af55314c21858c530ba14314c2a05f4531e535d14c2d4db45309534d14c5d4dd4530d2b5514c5aad9453ca214514c218de453090332d16c8a61002d2298aa2a48a6179ae2298f91a88a617fec2298bffa08a64346fc298aafaf0a6146adc29efe4a70a63deeec29fd44ab0a62df2cc29867ca30a63f9ef4298557ad0a615ead4298430a50a61742e4298540a90a63ca6c4298aa9a10a616a6f82984a9ae0a63aa6d8298ba9a60a61416e8298ae5aa0a61016c8298b55a20a66b46f029b2d1ac0a61606d0298481a40a62d86e0298f2ea80a610c6c029860ea00a62f0affc9855caff2613b20ac4efe4ceb8d3f9322a311257bf262ffeafc9fe64b3f27b2e28fc98bffbdf279392b7c9d3e4b5f262abe97c9857ab9f27db92b748d3e4c23d58f9317ff43e4fb725f7931ef75de4e0445b793ebc94de4f96447bb9ebc98aa2aaf262ffecbc98639a2f263ce6f3c984a9acf2611a6d3c98fa5a4f261956e3c98f95a8f266b46c3c98411a0f263f86fdc98fc1af72680c6ddc98557a772611f21fcef6e4c55155b931f2366e4c5ffd1b9316f97ae4c33e56b931fcf6ae4c2abd2b93fb4972e4e60854b93174562e4c5e150b931e337ce4c5ccd739309536ce4c2b4d33930cab74e4c22ad539358710431727262a8a89c98bffbc727dd92b1c9852eb472672c691c98f7bb87263e96a1c98b7cb072619f281c984a9bfb263f9ebec98557b7b263c669ec98b7aa6083dd9315455764c2f359d9317ff4764c557ded930af55b64edd25ad9316f94b64c33e5cd931fcf5364c2abd8d9398214364c78cdf59317335d64c254db5930ad34d64c5e2dd5931f4b5564c32ad959308ab4564cd68de59392c95964c32b5a593081d150164b26179ae2c9a05ba8b2612dac2c98421a0b26126a574cfe64e4025799309936e64e8445399316877664c29ad5993177b6664e13251993c4c97a64f532569930af567a4753262ffe94c9852eb93263deea4c9eb448253b899317ff5c4461326179af8c98bffae32615ead8c9c064a63262baae8c9851aaa3263faac8c98aafa23262c7ef0c9b6b8ac326fa12d0c9b568a4326c97ae0c9858aa83261046c0c985b6832b3019317ff7fa4f3d257e93ef496fa4c7bdd3e93f40904a77bd262ffeaf49c6a48253b9e9317ff47a4c557dee93fa895ba4c5ffdae931ef74ba4fcf85ce93b591424869d262a8ac7498492a1d26184a9008fda4c7c8d769398216da4c78cd36930d3375a4c5ccd5693095365a4c5d4d16930ad379a4c32ad6693160b69a4c22ad269335a371a4f288546930ac561a4c341410c583498be6bf5263fb6bd498fd5b75263af69d49865ebb5262d7aad49c1e0831b39a938e490562635262a8af5498bffad5272012d54984c9a55263b8ae5498412a95274222c5498643a1526150ef9498b43ae5263f56d9498435a652614d6e949844daa52618b6c94984ada252615f6f1498635ac5263f36d1498bbda4527b2e2e1498bffa8527f512c1498aafa05262ffefe498b7aaf927fce2de498b1fa7926afcaee498bffab927f492ce49a36f87f3b1c930a0b7b24c582d6c9309536b24c5d4d2c931f4b7324c32ad4c93172b6324c208d0c9340630fe17e9277892ba49c1c4b692770929a498655ba9263d56))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7999910a9e66509ac7998b248c6830f330c017dccc2ec577330a416dccc2fc53733673775ccc5df45781ab9985d8b2e6611468b9984acbce67bb32b3998f06b4e663f1e93998fabb8e66dfbea399b39bb0e66460283998bbdbf66614d6bd998b438c883bb331f8f4eccc793ddb33174756ccdbf7d9b33673746ccc7d5deb3308e75accc5515ab3323014accc75edcb33177b52ccca3958b331fab42ccc29adf33316495cccc29edb33331a14cccc5a1dd33309cd54ccc22344a81c999c8cca26674332f199851fac66684b2d1998aac8c6cb2333096f70ccdbf7c84b1a199b39bb06662b3afe98c0ccc22141649fe998400afa663b62de998fbca7a6747d2ee99ff94aba661362ce998ad8a3a662da2f6998668ada661502d6998f10a5a663fa2e6998eb8a9a663e66c699a763a1a6612a6fa99845aaea6616160914ed4cdc13535331545754cc7d6555332301654cc5ded15330a6b794cc5a1d65331f794df474a662a8a9299e14cb8a663eb2a2998f7a9d9db85330cf7414cdc135f93308155e4cc7755b9337d1f4e4cc7965d9337d09564cdb5c4eaf5cc99bd87a3267f132f4998643ad266130ed4998fd5a526612d6e499853da92663fd6c499b0a1a1266b6f22f32fc4cc55157133b7e96c4cfec65313346db744cc7895513309c5644cc7d6511333b0b784cc555d61330a6b684cc30ed213316bd504c782661a6aeb20d04cc5f35813308a3404cc238dfe330cbd5f8cc23f5be330c6d4f8ce3c65de33fe71578cc33dd9e33d7191ce563c663eeef719f38cadc663b9ad719853da5c663f56c718f38cc59554e331ee5064a71c662f9a8719b0ba8ae83f63317cd5d8cc228db633159d4d8cc26f5d6330cbd558cc5af5963316fd458cc5df5e633e7e9598cc238da633fa19498ccec2dc6330a6b518cc2dad86330a9b418cc2eedfa33cd195e8ceb065ba33dc194e8cc5eb5da333141568cc23d51fd1cd198600a34662a8af5198be6ad466189ad5199ce5a546614f6e5198fd5a946611d6c519845da14662b0ef919e88cae4664082d9199180a646618dae919951faa466163ac9198b8ea24663c8af11984eaac4667c9233e8e88cc3005223317cd708cc7d25423308c9608cc560502331f817f0cc5eb57c3315576f0ccc5053c330bdd770cc20055c331545670cc26451c3317617b0cc7de56c3316f56b0cc7fa52c3316f9730cc33e54c330cd7630cc5b5d0c338c190fab7e8662a8aba19b0a1b68662c929a198af5ba8663bd6aa198fd5b286610d68a19853dbc86619d6b219865db4867443292198626b886673a20accd10cc5f358433ac19410cf7065f83317ad5e0cff9c46281dc199020a70664602ec19fbf487ddb58330cf7660cc78dc46018c198f02bd0663b0ab419e6a4b50666b4694198655b90662d56a41984a9b10662ea684198f19be06616a6b819fac895d23b0330d354c0cc5e3414e9e8198400aa06617fec819e6a4a20666b46f0198ac9ac0661956d0198555a40662d56e01984a9a80663aa6c0198ba9a00662fa6ffe98679affa61456dfe985a9a7fa63b22efe98f3eabfa617c2cfe99371859631fd364bd25427dfa7fce20cf6dbf4c7965afd309594bf4f1fa48db5e7e9853ba9fa616ae2300e3f4c7d5d0fd323010b3b7efa63ff6bbe9a7118b403b7d30921054066fa79bd2ebe9860faafa7cbd2cbe98bbba2fa63ab2f3e9857aacfa7fe52d3e9c3d4a4fa615d2e3e9f874a8fa63ca6c3e985a9a0fa619a6fde984a9af7a62ea6dde98569a77a61a56ede98b55ab7a62d96ed28e6f4ed7a51bd309597af4e57a4109db5e9f774b57a74bd295e98f7a99c3bcbd30bdd3e77697a62efa7d1ee2f4c20050bd36d317cf4c7aa573d31f4b6cf4c2a0533d3095374f4c5d0553d317d310a5727a6179a89e98bb4bc7a615d2b1e991d7b47a7e1d291e98536b87a619a6a1e9915eb07a615a681e98b0ebfba62d960cacdf74c29d5bdd31e754f74c26843fc9eee9857ab3ba35dd31f8d053a73ba611468ee984debdba6197ab6e98b5eb5ba611c696e98609b9ba795d2a6e9fd74b1ba6a12686e98f7a9f453f5d320415d74c5dedb5d30a6b4d74c2fadd5d361435574c7bd47301cae9be8fa2ba6121ef2e9ff94acba7f1d2d2e9c174a4ba64602e2e985bda8ba610d6c2e98ec3b33a305d31f237e74c7ddd79d323af6e74cffad39d317ed7674c5d4d59d354211b01733a610028ce98ad8bd3a61362b4e98fc6b53a62da294e98f49b93a61306a4e98461b13a6457a84e9ba9d85cbbf1d315455c74c228db1d316454c74c7915d1d316935474d9a5591d328e54474c8c043eedf0e98400ac3a62b62d0e984d8a43a62da2e0e98b1082a0341d317ff6074c29fd01d3097f7fb4c7c9d7ed30a976fb4c7cdd3ed30b6f77b4c227d5ed30c9f67b4c7cfd1ed3be717bb4c75fd6ed3ad296bb4c7de52ed30af573b4db7154ed3f12963b4c56750ed3d3697db4c7bdd76d3a4696db4c2f3536d317ff75b4c28d556d31fd565b4edbc516d3155f79b4c58fd66d31fcd2fe674da62ffe93699180b8da617baa3698ebdb0da616f683698fbdbf5a611f6bd698aafb75a7fce29d698fd5bb5a610d6ad698b35b35a612d68d69f6e4bd5a62c7eb569844db55a62f7695698eddb95a61376a5698f35b15a71e528569d4d4be5a7acd2b969e8b487fa3b2d30c014cb4c2ec5d2d3154554b4c2c9592d3088544b4c2025e2d30a9158b4c55346741d1698400a45a61802e1698bffa85a61a6ac16985faa05a7fe52fe698ad8af9a61362de69915ba79a62da2ee698be8ab9a63f9ece698494a39a61a82f6698fe0ad9a63bcac0a8eb34c57a5ccd196699cb1b1923ccd317ff5334ef1a58cd3163f4334c2bd5f4d315455d34c5ffdb4d36dc54d34fc4a5d4d3159d5534ffca594d3fe714534c56c5e4d309b15934c557da4d30cd14934c5b45c4d31ed15134c28d584d388214134c7f3df8d3bd216c346f1a62ffedc698feaa71a728d2ec69857aab1a69b8acc69f894a31a62b3af469f6e4ad1a62ffed469d23487bdb28d390097234c5675b0d1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8db98451bd6e70b72b5b99ce5b56e614f695b98fd5b96e6190ea5b98471b16e6189af9b8c2dcc5e35fd71f9b98451ae6e7ad72d9b984d8a66e62fa2e9b9ff5caa6e67396c9b99d85a26e614f6f1b98535ac6e63f56d1b98f5da46e61776e1b98643a86e611c6c1b98f21a06e61a6a1e74ff5cc55157d7361436f5cc59253d7315eb775cceea55d732de5675cc93451d731fab7b5cc21556d730a7b056675ae6a0221f56cb5cc5515cd7382b9045169ae73572c6b98fb0a1ae63f0efab98633aeae6128edab98eeeb9ce33573b2b9755cc7bf55573fbe9655cc27d515730867795cc595dce71b2b98aa2b4ae6114692b9f25cb8ae63feea2b98aabb0ae64dfe82b985bdbf2e62ef6bcb9bd87b72e610d69cb98535bb2e62c46acb98ec3b32e62d0e8cb98b5ebd2e611c6b4b98626b52e651ca94b98f2287a4bc97317cd525cc777589731d5d425cc2b75f1730c775c5cc31b5b173c3994c5cc75edd1731fab58ec6a2e62b3ac8b98f7ea22e76172f0b9e05cb9ce361731f61685cffce410cd90b985e6b82e62adaa0b98b36b780381731f87405cc595dfe7309f57df46fce61586df398bc6a9ce33e7317d3779cc20cd5e730953679cc5d4d1e730cab7b9cc5cacd241b7398f91b5ce62c1697398b558840bce7364333b3b69ce61762c7398aa2a1ce61146fb39f69caece63dfadb398ffda6ce6140eeb398fd5aace62cd6cb398af5a2ce61176f3398643acce62b0ed33984bda4ce64182e3399708a8ce62d7ac339fdf4a0ce74cb2fd398404af4e611c6dd398f22a74e6e50e1e92f69cc55155a7317cd669cc228d1a73159d7a9cfc7656a731d956a9cc5af52a73b9d9729cf57654a738dd9629cf04e50a731fab7c9cc29ed72730cbd6c9cc215532731fdd749cc273552730b1d649cc571512736143789cc77ad62731feb689cc21ad2273096b709cc761d427309871626704e6100281398f91bf8e61146be398475b78e62bd69e398bcdbb8e61176ae398643b38e62b0e8e39b0a1bd8e611c6b6398609b58e7d87296398530b98e63f42a63984b0b18e62ace86398f23be8e61502ba398f29b68e616a69a398669ba8e612a6aa398ba9b28e615a68a398695bc8e62d56b2398b65b48e66b4692398431b88e688c6a2398aa2b08e63cf2823984bbbf0e62c8abc398f49b70e613069c398f018570bd8730c01561cc2ec598731545461cc5f35e873cdd95a1cc5fb5a8730aad4a1cc5c75c8730b1d521ccb90d887309d5421cccb75f07316d95c1cc2445b07315854c1cc5b15d0731ec5541cc791590730855441cc2025e07333e9581cc2735a0730c09481cc7f05c0731681501cc59ed80731e7b401cc26f5ffb3086b5fecc29adbfb36b794fecc246ddfb31f2957ecf77659fb3d7d947ecc791defb30b475beceb764118dd7d9edeca5f662ceee7d9853ba9f6612eec7d98f3ca1f666556fbd98f3baef663c0ae818edecc200537b31fff75ecc5de557b33a7d65ecd8d0517b3175379ecc5ba567b30bd369ecc20cd27b3160b71ecc5aad47b31d9161eccd68d07b317417eecc7f857bb308990562777662ace9dd98b73bb7663eceadd98bbc9c2fb9bb30cbd0fee637662f9af5d984d6ad7662f5a1fdceaecc5bed2bb31efb72ecc7ead4bb30a6b62ecc57ad0bb31e7b7cecd850d13b1b9d9f4ecb67663f5699d9e4ecac763d3b31d7b54ecc8c0593b31e616d6c6276610aa09ccf8ecc798523b1b1d99180b4767d5b27b0ec8ecc3005c3b30bb150ecedb6583b30a4140ecc7d85fdb31f875f6cc2bc5bdb322714f6cc251dddb31d59576cc5de59db309bd476cc751dedb34c9f0ba36db662f9ad6d9d56ca5b663abae6d9856ea9b67b5b2c6d98636a1b663af6fad9bd87aeb663f56ead8ed6cc311d35b316674e6c7ab674f321544d56cef36595b308a3456cc32f5e5b316bd596cc238da5b30c87496cc2a1dc5b31fab516cc21ad85b316fb416cc32edf9b33d5f0fee6f3661146dcd98631ab36339b31769766cf9d659931acd9e26cb3366197a8cd9dfacbd3663f56b4d98af5b5366117694d9b0a1b93667abea4d9e46c8ec2b89b30cbd426cefd65f1b3f0d95c6cc7eadb1b32e114c6cc22edd1b31e7b546ccf57d91b30a6b446cc7bec3fb9f0d985d8ac3662a8ad0d9dfaca43663f56e0d98af5a83661176c0d98404a03663c8aff599ed08cb737eb315456facc5f353eb316fb77acc7f755eb317ad67accf57d1eb30abb7bacceea56eb3166b6bacc79152eb30b87151f79d662a8aa7598bb4b1d663eb28759e4ccbed662aaabb59d5ccb6d6756b29b598fd7bad663e3ea198d5acc2ec596b3154545acc228de6b3ed5959acc7835a6b31f6349acc5c9dc6b30c9751acc5cdd86b31ef141acc89c5fab3157d5eace7565bab30a25251e675662efa553ef6acc30055ab317cd66ace1e651ab3d2597aacc7d256ab308c96aacc259d2ab31dd772acc56054ab31f8162acd9cdd0ab3159d7cacc5e3572b39e596cacc262532b309bd74acc2d5d52b3080164acc76c512b31f7978ace8fa562b3ff2968acc26c522b315b170acc5b4542b30cd160acc2a0502b31d717f2cc20857cb32e6d6f2cc340c9d8d9e599472bb9664606ae599dd4b39665bca8e598bbebd96649a2b659842ab596734b2965984deb9967dc32e7e8d32cc7fed8cb30a07432cc7eadf4b3166b5d2cc57adb4b3097b592c669663ad6ea5985b5aa9663f56ca598535a29662bd6f2598f3dac966c28609cce92cc2ec524b31545712cc228d44b39f99612cc201504b30a057e2cc2f9d78b31f716e2cc5bc538b31e63762cc5e3558b3284d662cc55f518b30b8f7a2cf116568b3413f6a2cc31e528b316f9722cc2b3d48b346df1106711662a8a84598acebe16615bab8599180b61663af698598fd5ba16619b6a859853db216740b288599ca1bc166139ab059863cb41662df290598586b81664a1a0aced02cc551580b30a25402cc7de5ff3341df5fccffca5bf3322b7056767e662a8aef99b39babe664602cf998ebda3e662ef6f7998fd5ade6614d6d7998b43a5e662efa) (ReplayFast.packedGroup 6 0xa185be11b061613d23f5cc0c2c255dfd0b1d595f42c7bd5bd0b1fd74f42c27d5dd0b1f235742c21dd9d0b17794742c2975ed0b3ddd5b42c31cdad0b1e734b42c25cdcd0b09535342c234d8d0b0ad34342c342df50b0cab5d42c2ccdb50b1f2b4d42c322dd50b35a35542c208d950b1fc34542f8685e50b0ce55942c2455a50b08b50ad864a17710ae28584aca8a162ab2c2858eaca0a17790afc8584de829db790b154f6e42c7bd5390b08017642c76c5590b94856642e8415190b17017a42c25c5690b15716a42c769d7ff194858400b92163b62a4858440b12162ce284858f38be2163f2e97f8dc42c2f35b10b1f234c42ff815d10b83055442c2cb5910b172d4442c2e8de10b1e975842c27dda10b3c514842cc945c10bc1055042c27d5810b0cff4042c7de5fe0b1efd5f82d424dbe0b2d234f82c7fedde0b0a075782c7ead9e0b166b4782c57adee0b0a1b5b82c75edae0b0c874b82c5b6dce0b15455382c5f358e0b08a34382c76d5f60b178d5d82c5af5b60b22714d82e9965d60b08e35582d7f9d960b0b0d4582d073de60b0c6d5982ce065a60b082f4982c34a5c60b16f95182f65a5860b2b5d040c60c161002fd058ed8af417ea0add05d282a74161102ed058b38ab4163ce2cd058fcba34163dea97f8fa82c20056a0b1db16a82c5c052a0b09717282c55c50009a505f082b141615ee85058abbba413f20be7395c82e8415b20bb2b94c82c2ddd6209e905c882aa4163deac905f39ca2417420af105d95cac41617eed105df9c87ddb220b0b777082f97a5420be7396082f0e65020b98b911807f8161002be0585e6b78162ed29e05d802bb8163e4aae058452b38162b8e8e058bf3bd8163b5eb605868fb5816153e960585cfb98163c02a6058680b1816145a86058496be81733f2ba05862fb68162ef29a058f7aba817ce72aa05840fb28162b3a8a05848abc8161616b2058b85b48163e1692058445b88161916a20584a9b08163aa682058ba9bf01611a6bc058569b70163e669c058bd9bb01611e6ac058655b301617668c058419bd0162c16b4058f95b501612e694059ad1b90167bbaa4058b74b10163f8684058411be017b00ab8058b81830a3b00b88054c02c59a5d00b20635402c7e15900b179915a6620161706f005845cadce3600b1db16802f7fe5200be7f97002c25c5400b15716002c329d000b1da77ffcc7bd57ff3a4790fe377fe610029ff98ed8bbfe614a2aff98b28b3fe62ce28ff98f38bdfe63d2eb7f98fcbb5fe7eb8297f9d23c8285bcff3abf953fcc56758ff309f543fcc7bd5f7f3e7395dfcc33fdb7f30a5d0eaf66fe612a6ebf984798296357f3d37965fce67e593f18bf98400bcfe63b62b3f985ffb4fe62ffe93f98fffb8fe748f2a3f98487b0fe619be83f99ff5bf7e65bd6bdf98ba9b77e610669df98b05bb7e61716adf98b55b37e617aa8df99ad1bd7e610a2b5f98fc8b57e62fc295f985f0b97e63ae2a5f98688b17e63b1285f98540be7e6158ab9f98f29b67e61132d2a0ccfcc77d5d3f3e73954fce5ae44dfdc9f9fdbca27e63deaf1f985bcac7e6137ad1f98400a47e63b62e1f985e6a87e63e46c1f985ffa07e715f2fef98efcafbe617f2def98ffca7be613deeef98638abbe61346cef98607a3be63b1ef6f9ea28adbe7f1f2d6f9f4bca5be618e6e6f98fe6a9be61392c6f98ba9a1be612a6faf98fb9aebe62c56daf98f29a6be61932eaf98f3eaabe617c2caf9a0a6bc0c315f30801797cc2f3565f31f23697ce9de525f315fd717cc77f545f30c2d617cc78b505f315ff7e7cc5d3d79f31e8f6e7cc5f0d39f3e979767cc34ad59f31753667cc254d19f308337a7cc32cd69f31f736a7cc2bcd29f3160b727cc20ad49f3162b627cc794d09f3e25171307e3e63b62b8f98f91b63e617fe98f98fffba3e74ef2a8f98efcb23e617f288f98ffcbc3e63f62b0f98551b43e6181e90f98ec7b83e7d2f2a0f9ea28b03e62ea680f98639bfde63ee6bf798579b7de610569f7984a9bbde62e7aaf798f29b3de63e968f798f4cbdde61532b77985f0b5de6da6297799600b9de616221f98d3bce91e58ef3084f43bcd3b3c19bdfb798f91aede63f468678edbcc810536f3171575bcc75ed56f30b7b65bcc7ead16f3086b79bce0ee566f30cbb066a74de6179a93798f91b8de6187aa379851eb0de63c7a837985d1bf5e62f46bd7985bcb75e6137a9d798647bb5e76af2ad79fabcb35e62ea68d79f4bc8553beaf3d9790ed86d5e62a9ed579f4bca55e63f0ae5798f889a9534af31d7d62bcc55f50af308a37cbcc5af572f37abb0471765e619669979b104a25e3d2f3080154bcc2d4d92f3167333f3625e63b62f1798659ac5e63ee62e4ae8bcc200522f31db170bcc2f3542f3154960bcc752502f30b497f3cc211d7cf30a676f3cc7b5d3cf30937773cc755d5cf30ce9673cc31cd1cf30a737b3cc254d6cf31d536b3cc7ccd2cf31773733cc75c54cf317e1633cc2c1419318679843fbe9e62ef2754edd3cc76c5b4f31f234d3cc2ffdd4f31fff553cf528594f3d451453cc75c5e4f30c73593cc29cda4f31673493cc2c15c4f30953513cc754d84f31753413cc794df8f30cab5e3cc5acdb8f317734e3cc7f2dd8f3160b563cc858d98f3e031463cc2b15e8f30ae30b9e6d1e612c26a82ea3cc7d8528f31f87723cc5df5ce71a4798600b11e77e728479d45cbe1e74d72b8798bb4b61e63ab2987984b0ba1e720f2a8798520b21e63ec288798fc3bc1e618ceb079f39cb41e67b8226fec83cfaae5c0f3fdb9503cc31dd80f30867403cc595dff730b795fdcc26f5bf73158f4fdcc5515df7308a357dcc5e359f7316bd47dceab65ef73d5d95bdceaee5af731fab4bdce0ee5cf7315c553dcd850d8f731deb43dcc7fadf773086b5ddcc25adb7731d874ddcc261dd7732a3f04716aee61146cbb98643a2ee62b0ef3b98471acee79bb2d3b98bf6a4ee65c86e3b9df08a8ee72542c3b9f568856bb07730a7b44ec7f6e72d72bdb9937fb76e6137a9db98b5ebb6e616aeadb984fab36e616f2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4a57952c7b7d654b1ddf6952c2f7d254b1fdf7152c289d454b0a376152c59bd054b161f7e52c23dd794b30af6e52cb3fd394b0beb7652cb9c5594b65736652dc94d194b0a6b7a52d2b4d694b1e956a52c5865294b177b258f7929617fea4a5d452b12963f5e84a58f8fbe296133eb8a58ecfb629610be98a58bbbba29617ba6b12d452c2ffd914bb7254452f4295e14b09a75852c56fdd649d0a585d8a4297814ae0a58fb0a82962fe28d24e052c2ec5014b08a37f92e3c957e4b160d6f92c78353e4b17377792c5bdd5e4b0acd6792c2f74d45d8f25de92bdc96188e9524db92c5f35ae4b0bff4b92c271dce4b1dd75392c2bbd8e4b1eef4392c2fbdf64b1d775d92c2f75b64b4c1f4d92e09045741eb258be6aac9617fecb25de92a2c963dfef3258ad3acc962b6ed3258bbfa4c963beee325b0a1a8c96f61ec325a717a0c9613bafd258fae831b37a4b8d256e92e54953a4b1eb77692c7edd5a4b15576692c2f74e2e58d258f53bd4963f4eb52584a3b549617ba70d2ca92d850dca4b0beb5292c29ad8a4b177b4292ceacdf24b99255c92c5fddb24b0bdd27176649640825092f492c2ec5524b0beb20d77249611c689258af5bc4963f1a2cdcd892c5515a24b0bff4892c294dc24b165304ff684963d2ac125a4529bb3b024b0b5d7f12c5b7418d9be25861db78963c4a270acf12c2ffddc4b1fff5712c78d59c4b0c3505ef638962a8af625d122ad8963cb2d6258faca58962eb2e6258f7aa68934c4b08a36312c7fad0c4b28837d12c25ad744b088d6d12c261c11c59a2585e6ba8963e46aa25fa22b2897a84a8a258b96bc8963e5ab225861eb4896147a92258f1eb88961746a2258bd1b0896194e82258f4bbf09613eebc258eafb709616f29c258647bb0962a9eac25c612b309614ba7234c612fa5e5e84bd5795a12c5d4deaf1d4258400a5096179ae425d3e2a90961902c4258aa4a10963a92f8258f6bae096126ed8258edba60961202e8258696aa09612aec8258feba209616f2f0258474ac09618e6d0258f39a409612e6e02584a9a809611a6c0258569a00961a16ffc58655aff161666dfc58f95a7f161916afc4f7e2c7e1440c5afc584d8b3f1613ea8fc5843bbdf1614bab7c59ad1b5f17a2f297c58411b9f161862f284d3e2c76c58f8b1f2343e2fe715f78b1df95de2c2fe5b78b1ff94de2c2b1dd78b09e755e2c76bd978b09ef45e2c2a8de78b157759e2c21bda78b0c0f49e2c763dc78b0b7951e2d21ed878b09b141e2ef715fb8b369322566f7161002ddc5f4bca7717a8a2edc58ba9ab71618e6cdc58fb9a371615e6f5c58415ad71612a6d5c59bc0a57163ca6e5c585f0a97161502c5c58588a17162c421f98fce2c2f35738b1f236ce2ff315338b08ad74e2c57f5538b1dfd64e2c568d138b1da778e2c7e5d638b0c2d68e2c78b5238b0bf770e2c5d3d438b1f5f60e2c7a3d038b08017f62c2de57d8bbac56f62c56c53d8b09f57762c57fd5d8b0a5d6762c5b451d8be9797b62c5f0d6d8b17536b62c34ad2d8b08337362c2bcd4d8b160b6362c58ad0d8b09537d62e3e8446ddbac58400b6b163c669ac58499bab161a66aac584a9b2b163aa68ac58ba9bcb163ca6b2c58f99b4b1611e692c58615b8b162ee6a2c58fe5b0b16106682c58b05a13e3f98b08015e62c76c5b98b94c54e62c2205d98b0a515662c559d998b0a174662c2d9de98b1f675a62c2de5a98b72cd0ad865317098ae4c5868fa931615eec4c584fabede3098bc0c57c62c2005718b17016c62c791d318b1fc77462c551d518b0b476462c2de5118b23437862c5f4d618b08336862c254d218b17537062c7d2d418b16737c5070317ce8a80c58487bfd1614eebf458b07b7d1613ea9f458ac7bbd1614bafe98d7a2c20059e8b1db147a2c794dee8b1f335ba2f36441501d7458585a5d16fa7e088af3a2eed154e8b084f63a2c5e3d0e8bcd457da2c27d4119dbb45caa2b6d17568a9b458fbbbad16baca4bd6d5a2c2005968b0bcd45a2f3515e68bad4559a2c2de5a68b72cd49a2f5285c68b92a151a2c26c5868b15b141a2c7f35fa8b179d5ea2c5b45ba8bba794ea2ea445da8b1fd11ff36b51613ea1ff6e6a2c7de51a8bfe997aa2ce58d6a8b1f4b6aa2d9edc698d95458400b9516179aa5458f92b1516114a85458496be51616eeb945840fb651616f29945e4a2ba51614baa94584fa8317b928b1db144a2c2ffde28b091558a2c2c2da28b1f0b48a2c222dc28b0c8b50a2c254d828b175340a2c234dfc8b0ad35f22c7ccdbc8b08f34f22c30addc8b08335722c582d9c8b0b334722c25cdec8b15b15b22c5ba5ac8b0cd14b22c75c5cc8b1f115322c7e158c8b1d914322c5c65f48b08995d22c27d5b48b0a594d22c2b15d48b0c5f5522c564c3cf9ca45a64f97593148b1db17922c5ffd648b1fff6922c7ad5248b0cb57122c58243e19a245d2bcb0917208a8245e422bf1179b82bc45c6e0b7116d2469c45d422bb117688aac45ca42b311768f28c45857bbe413e88b1e6135416d1161146d445f422a5116c866e4459020a91162ef6c4458535a111617d6f8458b43ae116c286d8458b5ea61166f82db78f422c59842acda8458b308255b908b1ef54422f4115e08b9c855822c79843fadd0458f308757b208b08017022c2f35408b92856022c3205008b1d497fc2c299d7f0b1ed76fc2c24dd3f0b0cb777c2c76dd5f0b160167c2c24051f0b0d2d7bc2e06156f0b3c516bc2cc9452f0bc10573c2c7bf54f0b509363c2cb48d0f0b31c37dc2c7fed770b0a076dc2c7ead370b166b75c2c57ad570b0a1b65c2c2c6d170b1d7b79c2c321d670b16db69c2fe615270b087771c2c7de5470b154561c2c5f35070b08a37ec2c76d57b0b178d6ec2c5af53b0ba65976c2c89c55b0b08e366c2d7f9d1b0b0b0d7ac2c79156b0b0c6d6ac2d31ed2b0b381972c2c230d4b0b08d762c2c5be50b0bd9693c5f7e6161802b9858aa2b661613f299859910ba6162d7aa9859138b2616d17e89859708bc6174b82b18584c4b46161a8291858b02b8616a77e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1759444ac223de12bca4504a76c256179ad0958f29a425616a6e0958669a825612a6c0958ba9a025615a6ff158639afc561a56df158b55a7c562d96ef158574abc566b46cf158fe1a3c561046f7158b0eadc56eb6e0caceb8ac26c52e2b15b1738ac58854e2b1f41054071c5611ea7816c38ac55551c49fb15d18aaec568db6db15bd87a6c564dfe1ff6f58ac2005562b5d71658ac3175162b179d798ac7d2d662b08cb698ac332d262b16cb718adb5c57429a3158561bb853862b1dd5418ac3245fa2be9795e8af5145ba2b17534e8ac31cdda2b0833568ac562d9a2b0953468ac5e45ea2b0b555a8ac2f85aa2b0b651600654561762e5158583a94563e0ec5158fd5a145614d6f9158af5ae4563cf6d9158ae6a64563b9ae91585268f4cb522b17cd648ac5c8d122b16bd788add9f5622b344b688ad58d4783591158faf9f133c22bc4150eaf684562ce6c1158ba990823022b1da906567f8561012be159799b2493bc2b0ae54c0c67856c97a5fccf70ac759d5c2b17f7670ac5ddd1c2b1d777b0ac251d6c2b0af7664c7585613fa96158bd3b985618aea6158bdbb18563f3e8615c712834fbf42b64bd3e666e85612a6da158ea9a68562ea6ea158569aa8562fa6ca1585b9a28561416f2158be5ac85619e6d2158515a485619a684f8f10ac5e35442b15cd610aceab5042b3e2d7e0ac550c792dbc15847abede3b82b15554e0ac7755d82b7d09560adb5c4b6f5cc158451a30567396f415853dad0563f56d415845da5056190ee4158b5ea9056ecfa3c20e20ac2dd5082b5a357c0ae38943c7db8158aa2b605617fe98158fffba0563b42a815ebf2b2056107a88158b53bc0562b2eb0158b5bb405619de90158f4fb80562d7ea01585bfb00563efe80158aefbff962ca6bfe58b1ab7f962a8a9fe5e822bbf962cc2afe584fbb3f963eb28fe585eebdf96a126b7e58f7a9844bafcb15454bf2c5985cfcbc6e553f2e9b958fcbc3e543f2ce545f7cba3e55df2d4165b7cb93e54df2fd115d7cbf3e555f2c594d97cba5e545f2f879567c9f3e585ff8e26367cb154569f2c7d65c7c993e58fff8875bc7cb163537e968f963cc21fc6e1f2c567507cbf4457ef2c2ffd7bcb38996ef2c55153bcb1fff76f2c594d5bcb1d5d66f2c2b751bcb1ddd7af2f57956bcb163510eb75796e3fa95e5d2f2b9796a0b2c5e4d2f2c798416bdc5e5fcf2a17963cc20826fcf2c7ffd73cb21d76cf2d008d33cb17cd74f2c31b553cb395164f2f879513cb7b0f78f2c2dd563cb1e6168f2c7f1d43c991e5c7128589bc3cb1e610637687961002c1e58f30a07963ebefee58f2fafb9775ca0cdeef72c7c8d3dcb08a37772c780d5dcb16bd2fa173b9617628ee58aa2bdb961146b6e58b26b5b962d2696e5c0cc82023cdcb8e250b9f69b963cc21616e372c20550dcb9e257d72c7bd555c9bae58430b6b9617429ae58fbcbab9747d20a80d572c551595cb17cd4572c228de5cb0bff5972c7ffda5cb9ea54972ea395c5cb16255172c249585cb16534172c214df9cb17935e72c7bfdb9cb15a74e72c5e5dd9cb15b75672c7bbd99cb1d9f4672c56fde9cb177f5a72c2f7da9cb1df74a72c238dc9cb0c875272c5a1d89cb1fab4272c29adf1cb089b5c72c7f6db1cb0c6b4c72c5dedd1cb83253d226a3962f9ac8e585ffa23963ffef0e5dcd2ac397aecad0e58f7fa43962b4ee0e58adba83963ddec0e58ecfa03962b7eff658bbfafd9617bedf658efba7d96f61eef659d85abd9614d6cf658635a3d961876f765c192add97424a17ccebb2c55152ecb1fff73b2e19954ecb8d6563b2c5b7d0ecb1ddf7db2c5f7d76cb1fdf6db2c309d36cb0a2775b2c28dd56cb166f65b2c587d16cb08f779b2c7d6566cb0bdd69b2d95cd26cb725371b2d47f546cb361361b2cf9cd06cb298f7eb2c31e57acb0bc56eb2c29ad3acb1f9b76b2c596d5acb177b66b2c7c1c49ed8d658400bd5962a8ab565ee32b55962d8e95658fd7b95963adea5658ef7b15963aee85658facbe596dfbeb965db92b659618f2996584fcba5962df2a965867cb25963fde89658567bc59610c2b16585d0b4596150291658f29b859616a6a1658fa9b059612a681658ba9bf99611a6be658af9b799614169e658ae5bb9961a56ae6584d5b399619668e658b55bd99613e6b66584deb59966b469665869eb9996141ea6658f02b199615ea44a2c332c2ec5f4cb15455d32c5f35b4cb08a34d32c5835d4cb17375532c7c7d94cb1ebf4532c7efde4cb16f75932c7735a4cb1f594932c2f75c4cb1e7b5132cf14584cb4a3d4132c29adf8cb089d5e32c30ec2d29dc658be6a7197074aec65ea32ab196133ecc65842fa3196175af465b589ad196f61e3140ea32c2ec528cb15457232c5f3548cb08a36232ceacd08cbdba57c32c21b570cb09fd6c32c2e9d30cb0bbf7432c76b550cb09636432c5fdd10cb1f597832c2f7560cb34a36832cfc8d20cb1fab7032c5ead40cb15eb6032f5e9500cb7a457fd2da8bd7f4b6e796fd2c30ed3f4b15cd77d2c77355f4b0a6b67d2c32351f4b0adb7bd2c20256f4b0c49059275e962a8a97a5863cb9e9613f2a7a58b7cb1e963bfe87a58b17bee962e06bba5857a9968bb74b15454dd2c5f35d74b9da555d2dec3d974b3b0b45d2c3095e74b0a6b59d2c31ada74b0c3b49d2e1695c74b0c4751d2c5eb5874b314137e960e962a8afda58fb0af696128edda58faca34933b4b0c0176d2c5f355b4b7b0f66d2cec2d1b4b0a6b7ad2c31ad6b4b0a9b6ad2c30ed2b4b85a572d2c7d254b4b17ad62d2cc5044d0585a58be6be6964082a124dcd2c3005b34b0bb14cd2c5515d34b0bff54d2c7ffd934b1e4144d2c2505e34b155158d2c2d45a34b15f148d2c77c5c34b091750d2c765d834b179740d2c295dfd4b1d675f52c7d65bd4b0bdd3e6967a961762eea58aa2aba9617fecea58fffa3a961a4af6a58512ada963c4ad6a5f552a5a962be2e6a58ef8a9a962f0ec6a5848ba1a963b2efaa58bcbaea9614aedaa58eb3a6a9617ba6fd2f552c5f35554b0bff6552c7ffd154b) (ReplayFast.packedGroup 6 0x8b35842fbccd62ca6b335d69ab4cd6102a9335ee9ab8cd62eeea3358eacb0cd7006a8335d84abf4d70daabd3584de8783bba6b15454e9ac7d65cbd1ed358f7a9932b5a6b1545669ac307d1a6b95357a9ac7d656a6be7596a9af06648db5953592c9bfa63ca6b1545529ac2ffd8a6b17ff429aff8d5f26b1dd75c9ac5cddb26b08b74c9ac7addd26b15b7549ac7edd926b1653449af44d5e26bc135589ae04d42aadd135840aa44d63deae135f3aaa84d63ab2fc54e09af6b64106d8135f7a2820dbfc6b0bff5f1ae2755bc6bd6354f1ac7bfddc6b1eef571ac56fd9c6bf6354a6a638d766aafe98fb1ac2ffd6c6b1ef545aa758d6176296358aa2b98d61146a6358b29b18d7686a86358f06be8d61a1aba358fb1b68d63d7e9a358fdfba8d63de2aa35fe1ab28d68ebe8a3584debc8d63e1eb235c11ab48d62dee92358facb88d617baa235dac0b08d7d382dd58c11af29143c9dfc3584afaf0d7fd32dc358aa2a70d62b3aec3596c9ab0d63eb2cc359138a30d76b02f4358abeb7563686b87d56a1ac2bbd286b0bef721ae5f55486b9035621ac31bd086bef457c1ac5515706b1d776c1ac7d65306bfe99741ac5675506b3963641af4705106b1f4b781ac5be5606b0953681ae6754159d9035840ab80d6dfbea035ffeab00d7f8aaee14c01af715475c5ffd58aa2aff563eb2dfd585eea7f56e23eefd58512abf564f4ecfd5853da3f563cf6f7d58fd5adf5614d6d7d58ebda55532fab1ef573eac31bd4fabe75963eafbd143aed87d58be6bef561146bbd5ceeab6f563ffa9bd58401baf5787aaf3d4d5eae8f5597ab081545eac2f757ba9f3d5d1eaacf563dead3d5daaaa4f57bc2ae3d5853582eeb47abfe99046f70f562b3a83d5eeeabf756102abdd5ae5c969bbbbabb355046f677562a8aedd5ca6aab7571c4acdd5e4eaa3757d3aaf5d5aa9fad75753aad5d58f7aa575616bee5d5852ea975672c6c5d58afba17563e96f9d58b7cae75612a6d9d58617a67563c6622b6f4eac567553ab1ef54faa7275759aa1544c4eac5515e3ab0bff58eac5ffda3ab167f48eac79fdc3ab157f50eac5dbd83ab08bf40eaebb55fdabeed55f6ac7965bdab09254f6ac7d65b129eed5857ea83a35dab17ff7a9473b5617fe8ed58bffbdb562faab6d58fea879fbadab095905a765b572aaae6d58535a9b5617d65512e36ae0c942f9986d58400beb563b62bad585ffb6b562ffe9ad58fffbab567fd6aad596f5b2b562ea68ad58419bcb561716b2d585eab4b563f2292d58428b8b5617c2a2d58bf0b0b56150282d58688875c3f9ab08a35e6ad850db9ab1feb4e6ac25add9ab098711106b3563cb2ccd58faca33562eb2f4d58ea7ad3562beed4d5e52282a3b29abe8d5726ac256549ab1d59626aceacd09ab0bff7c6ac2d3d71ab17ff6c6af9d54129d98d5d088a83a3d1ab0bff546ac5ffd91abdf55446ac5e35e1ab167f586ac79fda1abf129486ac5675c1abdc95506ac551581ab17ff406ac2f75feab20415faae8e543deddf559d59bbd533eabfe9905af7bd562ffeaf55c92ab3d562ed28f55e3aabdd57ceaab755f894b5d562b3a975585eeb7253ceab154553aac594d9931c75585ffa1d562ffefb558f3faed5732aadb55bd87a6d578aaaeb55daaaaad5614d6cb55caaaa2d562ebef355dcaaacd5672c6d3558fa5a4d561996e3558b65a8d5612a6c3558ba9a0d5615a6fd558f19af5561966dd558669a75562b62ed5584d8ab5561002cd558ed8a355619a2f5558b6896e7b6aab0beb6aaad850dd24995558635b95561876a55590b8add938aab17cd42aac5675f2ab83255caac2ffdb2abfe990baf665561762e9558aa2aa5561146c95585ffa25562c4af1558492ac5561a4ad1558bc9a455610a6e155d312a855611c6c1558643a05562d0efe558fd5af95614d6de55844da79563fb6ee55853dab95618d6ce558b66a3956191af6558404ad9561312d655c32aa59562b3ae655e42aa9957fd32c6558fae85d7b0cab1db17d2ac2ffd74ab7a456d2ac5d7d34abfe99752ace58d54ab1f4b652ac332d14ab0953792ac5d4d64ab1e33692ac32ccaa19925585ffb8957372aa2558efbb0957d0aa8255840abf157b8aabc559d71acfa3b8ab1db14e2ac2ffdd8ab17ff562ac7ffd98ab1f4b462ac332de8ab09535a2ac5d4da8ab17d34a2ac78cdc8ab1d8b522ac32cd88ab0bd5422ac7e45f0ab08515c2ac56c5b0ab09b14c2ac28251b21e85585ffaa157de8a175ee42ac2ec510ab1545782ac228d60ab0bff682ac349520ab1793702ac214d40abfe99602ae989500ab08e37fcac5d7d7f2b0c876fcac2a1d3f2b168777cac2b955f2b1fab67cac21ad1f2b0a6b7bcac29ed6f2b1dbb6bcac341d2f2b1ebb73cac5b354f2b0c8d63cac34d50f2b08097dcaf7855772b16756dcac22c419859b958aa2bae562f9aab958bffb2e57bd2a8b95eccabce562b3ab395decab4e563dee9395f9f0b8e5618daa3958bbdb0e5614d683958b43bf6574222a894decac5515bb2b17cd4ecac594ddb2bcc9956cadec3d9b2b0c6d46cac8105eb2b15e55acac55f5ab2b0b1d4acaf1655cb2b1e2552cac26f517f1c5959d85a165614d6f9958f5dae656177636c6eccac5515332b17cd74cac228d532bf12964cac594d132b7b0f78cad1b6d632b0c6d68cac7895232b09c570cac55f5432b39cb60cac29ed032b16bd7f4ac7ead7d2bc719125677a562a8a9e958be6bba56155aae95d34ab3a562b3a8e95f894bda562ca6b695e64cb5a568db69695852eb9a563c4aaa94d34ac55158d2b8295434ac594df52bcc995d4af4a55b52b46db4d4ac7895d52bfe99554acec2d952b9115454ac29ade52b0ae5594ac30ecd5f9d295866ea4a57fd32e2958427a8a56a96ec295c3d4b27a3052b17ff7e4afc4a5792b0cdd6e4affa642abd9c9585ffbb2562ffeac958fffb32563b428c95ebf2bd2562cfeb4958f3fb52562afe94958453b92562d2ea495845bb12562ede8495864fbe256117eb895d6948277bb12b15454c4ac5ffdd12b1ef7544ae83a5912b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe90d8fa58eb8b521b15456486c559d121b1f597886c7de5621b0ab16886c78cd221b17337086c254d421b0ad36086c7d2d021b0cab7f06c22ad7c1b35a36f06f38353c1b0b757706c5bd55c1b8375050b738362a8a8e0dd306bd8362df2b60d8673b5837cc1a960dcb348285bcc1b1ef541ba69837741ac60dfd06a18363dea0a16fd06ce58d8e29ba0dbd87b683646029a0da849ba836137aaa0d8b5eb2836b47a8a0d869ebc836197ab20d8bf6b4837e442c880c906c7de5f819e20d85d8a88361146c20d8b06a08363c1a0accfe06c2bd55819bc0d8446b7036191a9c0d85d8bb037fc2a08a2d606c2005981b1db14606c5515e81b0bff5a06c5ffda81b1fff4a06ffbd5c81b1f615206c2385881b0ce14206c2b85f01b16e15c06c5e1db01b0c474c06c5b1dd01b1dc75406c309d901b0d274406c7c9de01b0aa75806c269da01b0ba74806ee055c01b16535006c58d5801b95f54006c7f1dffebe3f55ffac791dbfeb1f594ffaf1fd5dfeb91e557fac77559feb0b9147fac5f4defeb08335bfac254dafeb17534bfac7d2dcfeb0cab53fac5cad3a51c7f5bd87a1fd64602fbf5a849aefd6fa2adbf5ad1ea6fd610faebf58abeaafd6d75acbf585a3a2fd62c4ef3f591a1acfd6db6ad3f58be9a4fd6108a9bf8f1fac2f3547eb1d5961fac297507eb23437efac5f4d7beb08336efae7ce53beb095376fac5d4d5beb1f4b66fac32ad1beb16737afac5cad6beb35a36afae3c5415d195f58f7ab97d706eaa5f58f23b17d63ab285f584debe7d62a8eb9f591a1b67d6179a99f58be9ba7d61066a9f584a9b27d62ea689f58fa5bc7d61956b1f58b39b47d62e5691f59ab5b87d675c6a1f59ad1b07d615d281f58b0e87f0bfdeb0bff5f7ac5ffdbdeb1fff4f7ae7255ddeb99b5577aff3d59deb167f477ac79fdedeb157f5b7ac229dadeb16974b7ac22ddcdeb176f537ac327d8deb08bf437ac277df5eb163f5d7aecbd5b5ebaaf54d7ae9d25d5ebcca977e46abd62ffecaf585eea2bd741aaf2f58eac87bdb65eb17ff697ac557d25ebc375717ac796545eb1d59617ac7bdd05eb9b294c6a7f3d62a8abcf58451b73d617fe9cf58fffbb3d741eaacf58b29b33d62f268cf58429bd3d63dfeb4f58ad3b53d62f2e94f58adbb93d63ddea4f58ecfb13d62b7e84f58bbfbe3d617beb8f5849fb63d611c698f58b43ba3d614d6a8f58bbdb23d7e1ea88f5eb6aa9dd3e1eb9e25587afd8d5a1eb0bff487ae5dd5c1ebc6d54aaa683d617fec0f58fffa03d7daeaff758f7fafdd62b4edf758bcba7dd62b6eef758f77abdd63b3ecf758adfa3dd62efef77585efaddd6127ed775e9baa5dd63beee7758eaca1dd34eeb0bff63baf0dd42ebd8775a55bbedd61362bb758ad8b6dd767d29b759d71badd61996ab758b65b2dd62ea68b758569bcdd61966b3758669ab553a6ebf63549bac2ffdc6eb837551baf75d42ebdc375acd4bfa6306eb9e257ebadec3d7aebc6d54b6a775d617fe9d75eb6abf9c3daeb1fff56baf25d59aeb1edf46bac777deaeb1fdf5abac289daaeb09174abac28ddcaeb166f52bac587d8aeb997542bac5675f2ebb3555cbac7ffdb2eb54310b2f665d63ffee975ff4caa5d6e962165ee4bac551512eb163578baea1d562eba27568bac5da522eb1f5970baceacd42ebabd560baff9d502ebfe997a3a7f9d75ceabe75cf3ab79d7fd32095ecf3ac2055dceb0bdd65da6b9d62a8ace75c53aa39d617baf675e53aad9d6138ed6758eeba59d63f5ee675e8e0a99d6144ac6758b7ca19d6159efa758f7aae9d79faada758ee6a69d6161aea75ff94aa9d690223818e53af4a648db58a75ff4cbc9d6104eb2758637b49d6106e9275860fb89d73532e738d13affa6584ebe875413ae31d5f8eb15f75e3ac7565b8ebb0954e3ae1ea5d8eb16e9563ac2ba598ebc5e90ea7631d7c8eaf47585d8ad1d62be2d4758ef8a51d7ae6a1616f23ae9cd548eb1777623ac251d08eb15577c3ac75dd70eb16f76c3af9d5530ebda99614c7a1d74e6a17f6d43ac567590eba075443ae41d5e0eb17f7583ac7565a0eb0a5d2d37641d766aae075e5ea8237b40eb1545603ae56d500eb17697fdac7d657f6b3ab36fdac55153f6bbdb577dac20555f6bcbb567daeaed51f6b09c77bdac2f9d6f6b1dd76bdac7ebd2f6bd1c173dac28954f6b16f963dac33e50f6b0acf7ddac34bd776b1ef56ddaf3f55376b1dcd75dac2c348215abb5e94c9932b976b154545dac5c9de76b0c9759daed605a76b16f949dac33e5c76b0d3d51dac26f5876b17cf41dac7c3dfb6b155934576f6d7eb6addb5bb3ba76d6147eedb584afab6d672c6cdb5b6b8a36d62ab239b2fadac25bd6b6b0c6f6adadbf7cb35195b59d59b96d78b6aa5b5ecda85bdb8b6bf9b542daf66d43aedf9b5ecdaae6d78532ee14ecdaf4d5475c599b58600ba6d61762a9b58aa2b26d617fe89b58bffbc6d63ffeb1b58aaab46d7656a91b58520b86d62c82a1b58f70b06d613c281b585f8bfad62fe2beb58513b7ad6114e9eb58f53bbad62b4eaeb58fd3b3ad615e28eb5e76abdad62ca6b6b5e35ab5ad6128e96b58eacb9ad767d2a6b5852ea00d38d6b1545435ac7d65f56b688b5d5aeaad5b56b159d4d5ac2f75d56bfe9904136aad61146cab58b5ea2ad611c6f2b5a9429eaeb656b1545695ac2ffd256b17ff715ac7ffd456ba4b5615ac7b7d056b09df7e5ac777d796b0bdf6e5ac7f7d396b0917765ac28dd596b166f665ac587d196b08357a5ac594d696b6f816a5ac7bd5296b1fff725ae38d42cbda4b585d8b12d62a8a84b585ffbe2d62ffeb8b5e76ab62d78e6a98b58af8ba2d63be2a8b58b4bb22d63b2e88b58bcbbc2d614aeb0b58b29b42d7be6a90b58b0bb82d7fd32a0b58aa2b02d62b3a80b5852ebfcd6eceebf358fac8759bbe6b08154f9af5cd5de6b159d579afdcd59e6b1d67479ac75650069f7358aa2adcd63eb2ed34eb9ac55152e6b9d35739ac759d4e6b1d5959f471cd62a8a873585ffbecd62ffebb35f29ab6cd63f5e9b358f8fbacd6193eab3584cfb2cd63b3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a2ceb16c20052c5bf0e97316c7aa54c5b0d336316c2a050c5b17537d16c2f85745b08330ec8768b63c669a2d8485ba8b61096aa2d8aa5b28b68d6e15b0c516c228de45b16bd5916f1c6411c5d22d85baa48b7505ad614f116f60b5445b08016116dec3d045b670f7e16d1b6d785bf70d6e16c7d7d385b159d7616c2fdd585b16f56616c5f0d185b0d2b7a16c7cad685b08ab6a16c254d285b08d37216c2b4d485b1e536216c79cd085b17337c16cf775705bd7150b74760b616ea982deb0aba0b7905aa82dee0a9368b905bf02d4416c7bd4fa3df02d8aceac0b617bad02d8be1a40b6d5a21f5ef016c25642e9da02d8ed8b00b62a8a802d8f91bff3617febfcd8bffb7f363ffe9fcded26bbf362bf2afcd8efcb3f3617f28fcd8ffcbdf36158eb7cd8f63b5f3613ce97cd8ef3b9f362baea7cd8ed7b1f36175e87cd8537bef362adebbcd85b7b6f3611de9bcd8b77baf362bdeabcd8fd8b2f3618e28bcd8551bcf361346b3cd8b29b4f362c6a93cdf326b8f37159aa3cddf66b0f37fb9a83cd8f2c984fbfb9badcd5ee6d1b6dbb9b0b754ee6ffb35db9bcecd0f376b7362a8acdcd8faca37362eb2f5cdfb66ad7362aeed5cd8ec7a5736181ee5cd9ff5a97362ea6c5cd8fb9a173615e6f9cd8415ae7362c56d9cd9bc0a673617c2e9cdf8e6aa737a8a2c9cd8639a273612a6e74cf8e6c2ffd639b1fff68e6c2e75239b085d70e6c79f5439b173d60e6c2165039b1f69054c7fb3616ea8714df66c5515bd9b0c794f66c5de5dd9b553f5766c7d642aedcecdfb66a3b363deae738fb66c20056d9b15456b66c7d652d9b17597366c55dd4d9b1d8f6366c303d0d9b0c917d66cffad759b17536d66c7dcd359b0af37566c20ad559b1f996566d23346f018acd8acebcb37ec9ab2cdc966b4b37f5d2086ec966c2055c59bf0cd5166e1c55859b1e6f4166c7755f99b45475e66c34f5b99b09bd4e66c303dd99b1d8f5666c2005999b0c914666c7e45e99b17d35a66c7f4da99b08334a66c254dc99b1d535266c5d4d899b08f34266c5dcdf19b1f0b5c66d64fdb19b1f994c66c2a65d19b0b155466c3455919b0a7d4466c2484bf1df0cd8aa2ac336f61ed0cdfb86a43362aeee0cd8eaca83362ef2c0cde3a6a03362eb2ff4d8ec7afd36181edf4dea28a7d37d2f2ef4d8639abd362ea6cf4d84a9a3d363ee6f74d8579add361056d74d9bc0a5d3617c2e74d9600a9d363d52e778e3a6c55150e9b08a37da6fd535769b15c56da6d850d369b1deb75a6c7fad569b086b65a6c25ad169b1d8779a6c261d669b16bd69a6c238d269b307f71a6c79bd469b1dd561a6d1745069b75477ea6c5d4d7a9b2a3f6ea6c5a2d3a9b09bd76a6c7a355a9b625366a6c303d1a9bc3150ec77d5361002b54d85e6b55362f9a954dd726b95363cdea54d8eeab15368ba2854d8ba9be5363ee6b94d869eb6536137a994d865eba5366902a94d8607b253618da894d85f0bc5361532b14d8bf6b45361392914d8656b85363e96a14d8b65b053612a6814d8569bf93618e6be4d8585b793619a69e4d8574bb937b7d20d14d726c5af59c9b15554726dd9f563f1f64d85baad936f61ed64d9020a593611ea086ef326c76854c9b864d6326ecf94d245864d8f30be93610deba4d85ee9a48bb49b08014d26c5515d49b0bcd5526c2ffd949b17ff4526c7ffde49b870d5926c5c95a49b1f254926c2295c49b15c75126c2f1d849b17e74126c205df89b17d75e26c5ebdb89b0a1f4e26c2c7dd89b089f5626c5a7d989b159f4626c5e7de89b1e015a26c3405a89b0a2d4a26c24b5c89b16535226c58d5889be38d4226c2dd5f09ba84d5c26d86b5b09b1f594c26d90cdd09b0bdd20196a136bfa6c84d8aa2a2136102af04d8fbcac1377f1ad04dbb3ba41363cb2e04d8faca81362eb2c04d85bba01362c1eff8d852eb76337f1b159d6fc6c24553f1b0b0b77c6c5c2d5f1b088b67c6c322d1f1b09537bc6c754d6f1b08d36bc6c2b4d2f1b0cab73c6c2ecd4f1b0b3363c6c7cad0f1b09737dc6cd68d771b15b16dc6c208d371bf38d75c6c2ddd571b1d5965c6c5ba5171bdd8d6d467ce364602b38d8bbdb4e3614d6938d8b43b7b93c71b7b0f51c6e5c35871bf70d41c6c2dddfb1b1d595ec6c5de53319dd8d848aa76361616ed8d8f85ab6361916cd8deba2a363612a6f58d8ba9ad63615a6d58d8f99a56362f66e58d8479a96361956c58d8419a16362c16f98d84b9ae6366b46d98dec028f773331b9a8d74c6c5bd5531b0a5d64c6c2455131b0b0b78c6c5c2d631b1f0b68c6c222d231b0c8b70c6f5d15431b095360c6c754d031b17537f46c234d7d1b0ad36f46c7ccd3d1b17b37746c23cd5d1b0cab6746c2ecd1d1b08337b46c582d6d1b0b336b46c7cad2d1b09737346cd68d4d1b15b16346cf7750d1b16e97d46c208d751bd8056d46c776418519a8d8aa2baa36103eaa8d9020b2a36ce1e8a8d84debca363c4ab28d84e2b4a362f8a928d8612b8a362c1ea28d8bc7b0a367616828d9475bf23614d6bc8d8ba9b723618d69c8d8f8dbb2363f36ac8d8aadb323618768c8d8699bd2370b4ab48def86b523615ea948d8ad8b92361362a48d8ba8b12362fa2848dec46be236de6eb88d8b5eaa233b11b15cd4c46c7735d11b084d5e066a2361146c88d853da22362cf6f08d8fd5ac23610d6d08d8643a4236e2dee08d8471a82362db2c08d8461821e3011b1f1d04ba7fc362f1abf0d8572859d3be1b0c014f86c5f35de1b1f215786c75a59e1b0d414786c7a744365f70d8aa2adc363eb2d70d91809932b2e1b1e617386c59854e1b081f6386e0dd416ed870d8400bec363b62bb0d8aa2b6c3617fe9b0d8bffbac363ffeab0dc906b2c3618a28b0d8528bcc362ca2b30d8fc3b4c362cce930d8af3b8c363fcea30d8f0bb0c363e2e830d854bbf436132ebd0d85cbb743610ae9d0d8b29bb4362c6aad0dea86b34376a1a8d0df422bd4363cc2ae0cda86c79850c19d50dd486a54363ab2e50d8bbca9436137ac50d85b3a14363ecef90d8558ae4363c66d90da808a643612a6) (ReplayFast.packedGroup 6 0xc21d8ed8a08763ffefc1d8ef7af07612dedc1da77ea707616f2ec1dbe84ab076dae2cc1d8eeaa3076596ef41daeb8ad076fc36d41d8ad8a5076162ae41d8ba9a90761182c41d85e9a10761066f81d8428ae07614121fe0ec0ef6bb5303bf01d740ec5675503b26ff640edec3d103bfa15058b7c0762a8ab01dbb3bb40763c4a901d8612b80762eb2a01d8be6b007616f2801de3f6bffb6162ebfed8587b7fb6149e9fedbd87bbfb67616afedb966b3fb7a9428fed8535bdfb6456eb7edc950b5fb63e0e97ed8ee7b9fb62fdaa7ed9e0d85c8b8fdb6d7143f6d3bf5f7db1dd55df6df86db7db722d040766fb61762ebed8be6aafb61146cbed8f06a2fb61a1af3ed8b93acfb63e3ed3ed8bdfa4fb63de2e3edf106a8fb614f6c3ed8fd5a0fb611d6fded845daf7b63af6dded84dea77b63e1eeded865eab7b618dacdedadafa67031bdbe0ed7af6c2dd56bdbda816af6f83b52bdb662d72f6c2f354bdb1f2362f6f83b50bdba1ed7cf6c2cb573db172d6cf6c5e8d33db0ca774f6c5a9d53db159764f6c33bd13db1e9f78f6c58b563db16a368f6c33fd23db09f770f6c77d5c229a1edf076b07b7fdda81ed84fa8319bfddbe0ed5f76e7bb5bddb09f5052f67bb7c1daeeedb9f6abbb7c1daceedc576a3bb72ddaf6ed8f7aadbb7c1dad6edf9768337b2ddbe0ed7376d12b54ddbe0ed6376ea5150ddbe0ed7d76fabb575db09f5697676bb61a7e9aed85bcb8543d5dbe0ed5576ffb3595db09f50ff762bb613ea0866f976f83b565db1df525eb74bb7b82a173ec976c7ffdc5dbe0ed5176c5fd585db09274176c2c9df9db17175e76c225db9db0b374e76c75bdd9db171f5676c32fd99db0abf4676c2efde9db16df5a76c21fda9db16354a76c27d5c9db15455276c5f3589db7b0f4276c9bfdf1db46db5c76c7895b1db0c254c76cec2dd1db0a6b5476c7c1d91db17234476c2c8de1db16bd5876cd12da1db0a834876c550c18d9e0ed8ed8a83b62a8ac0ed8f91a03b617feff6d8bffafdb63ffedf6d8561a7db772daef6d8bfaabdb6101acf6d8506a3db63f46f76d8493addb6164ed76d8b8ba5db6112ee76d849ba9db6166ec76d8eb7a1db61a3efb6d8b8faedb63e7edb6d865fa6db6157eeb6d84dfaadb63b7ecb6d85dfa2db62dbef36ddc0aacdb62ca6d36d8b1aa4db7fadae36d8f2ca8db63eb2c36d857ba0db615eafb78feb6e55b57adb0b756eb6ffb353adb0c3f76b6e20b55adb6aed66b6ed5b51adb0bdd7ab6fede415edb56d8f2fb55b63baa5cd6cab6dec3dcadb670f52b6fdc358adb1e5f42b6c2bddf2db1d595e0a6e5b61002d96d8aa2a65b6179ae96d85ffaa5b62ffec96d8fffa25b7835af16d84a4ac5b62a92d16d8ea4a45b61692e16d8423a85b6148ec16d8533a05b63ccefe6d8f6baf9b613aede6d85eba79b6186eee6d869bab9b63e6ece6d865ba39b6156ef66d84dbad9b63b6ed66d85dba59b61202e66d8b29a99b62c6ac66deed6a19b6f61efa6dfdf4ae9b758dada6d8ed0a69b724daea6dc536aa9b6a126ca6db089ac11314db23017936c810564db09576936c25843fad926d8aa2b89b63c4aa26d8facb09b67616826d84abbf1b614d6bc6d84b0b71b618d69c6d861dbb1b70b4a1fd6d636c551598dbbfad4636c26f5e8db17575a36c755da8db6b794a36e21b5c8db1f595236c255d88db17794236c23a5f0db0c735c36c59cdb0db09534c36c5d4dd0db08f35436f8eb590db0a5d1475621b6a126f06dc1a4ac1b63dfad06d8b5ea41b6b47ae06da62da81b6ecfac06d8feba01b62c6effad8eeab96b37f5b159d6fd6c8c053f5b204177d6c255d5f5b1fd767d6c75651f5b17797bd6c23a56f5b0c736bd6c59cd2f5b1e7373d6c254d4f5b175363d6c234d0f5b1f337dd6c23cd775b0cab6dd6c20cd375b160b75d6c7cad575b35a365d6c23d5175b1fc379d6c5d5d675b09bd69d6c755d275befc568bc78eb62a8aa3ad8bacb0eb62eae83ade8bcbf6b63e22bdad8fc287e63bb5b0b754ed6ffb35db5b163756d6c7bd59b5b1fd746d6c7755eb5b1e615ad6e56b5ab5b09590bab656b63ef285acf2d6c7bf54b5b175762d6c21f4a35185ad8edabe6b62eaeb9ad8648b66b63f2299ad8be9ba6b61066a9ad84a9b26b62ea689ad8519bc6b611e6b1ad8699b46b63f3291ad84d8b86b63b0aa1ad8fc285cc3835b154540d6c2f35fd5b1f235f56c2ffdbd5b17ff4f56c7ffddd5b90ad5756c5cb59d5b083d4756c30f5ed5b0a3d5b56c58f5ad5b1e3d4b56c5e8dcd5b0ca75356c5a9d8d5b1e974356c565df55b16b75d56c33bdb55b1e9f4d56c5afdd55b0b7f5556c7dfd955b16a34556c29fde55b15df5956ee055a55b16534956c58d5c55b1f795156e0ab5855b09590aa760ab62a8afcadf856af2b6f61edcadfdf4a72b7515aecad8aa7ab2b7495accad8f12a32b6138af4adec46ad2b614f6d4ad8fd5a52b6190ee4ad847ea28b3495b50936256e0d25095b1efd7c56c5af5715b5a3d6c56d316d315b767d7456e48043abda8ad8aceb22b6460288adeebc827dbe15bfecd5856c78fda15be1512a5a642b62a8ae0ad85e6a82b63e46c0ad85ffa02b62ffeff2d8fffafcb7405adf2d8456a7cb613faef2d8afeabcb63bfacf2d85fea3cb63b46f72d8ed3adcb62f4ed72d8fcba5cb618aee72d8bdba9cb63bdec72d8fcfa1cb62f7efb2d847faecb6185adb2d8f16a6cb61946eb2d8b7faacb612fecb2d8befa2cb7702af32d8b29accb62c6ad32df016a4cb63ef2e32d8aa2a8cb7c45ac32d8f12a0cb6138afd2d8facaf4b62eb2dd2d85fba74b62e9eed2d8f47ab4b7a45acd2dbd87a34b67616f52d8535ad4b63d76d52d85dda54b615eae52de296a94b7725a1f5ee296c20050a5b0a5d7c96e7855b9f1b92d840ab64b7e25a992d869fba4b7758aa92d84d8b24b62fa2892d869abfc33e25b1db15896c3245a25bda2d4896c254dc25b1e535096c7ccd825b08f34096f58b5fc5bee2d5f16c7e15bc5b1d714f16cb5348d3dee2d8b2cab8b610face2dec46a38b614f6f62d8fd5ad8b6190e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf83d8fd7ae0f63e3ed83d8f4fa60f6183ee83d8aeeaa0f684b6c83ddf1291b6b107b0801781ec76c5607b0bcd681ec2ffd207be0ed701ee6f75407b0ce1601ec2b85007b0ca77feec769d7fbb23436feec5f4d3fbb083377eec2de55fbb09bd67eec254d1fbb17537beec551d6fbb08f36beec7d2d2fbb167373eec772d4fbb0b4763eec906d0fbb90b97deec597577bb1fed6deec26a418b19bdd85e6baf763e46abdd85ffb2f762ffe8bdd8fffbcf77c1dab3dddceeb4f76187a93dd851eb8f763c7aa3dd8bd1b0f76105a83dd8b16bf77616f2bddd84deb7776191e9ddd8aa7bb777184aaddd8b2eb37762b968ddd8ee5bd77612a6b5dd8ba9b57763ca695dd8f99b977611e6a5dd8419b1776171685dd9c35be776c96a248adceec2ec5b3bb17cd4ceec228dd3bbde5d54eec7fc593bb080544eec3015e3bb0a0558eec271da3bb0be748eec7dc5c3bb16f150eec798d83bb156340eec31bdfdbb15dd5f6ee5375bdbb96dd4f6ec2ab5ddbb157d576ec5b959dbb1545476ec550dedbbccdd5b6ef4375adbb0c25216965b77b5bae6dd8aa2a9b76144ac6dd865ea1b762f9afadd8636aeb765f4e1d7aed6ec32f535bb0c01756ec5f3555bb0c6d656ec75ed15bb1fab796ec2bad65bb1e1b696ec316d25bb1fdb716ec581d45bb0b07616ec26f505bb17237e6ec7a0d79bb955d6e6ec319539bb1e95766ec270559bb1ec10b1c733762a868cdd8f72bd3761646b4dde86eb537693fa0886ca6ec5515c9bb17cd526eeed7589bb0a25426ee7d75f1bb0aad5c6ec550db1bb1ee54c6ef4375d1bb083b546ec28ed91bb086b446ec59ade1bb1e07586ec221cc0b5d0dd8600a4376192ae0dd8b4aa837618cac0ddc990a03763f56ff5d8bd5afd762d76df5d8addb82633ebb17cd77aec32f55ebb0c6d67aec75ed1ebb1fab7baec7f6d6ebb0a7b6baec581d2ebb0b0773aec77354ebb15cd63aed816d0ebb16557daec31d41929bb5d8aa2b6d774aba9b5de6aebad763c4aab5d8bacb2d76197a8b5d8be6bcd7618dab35d8ebdb4d763f56935d8575b8d763c36a35d862db0d763fb6835d853dbf576160ebd5d94c5b75762b9a9d5d8591bb5772abaad5d863a886cb9abb295146aecda2deabb1efd5aaec29adaabb17fb05be655762ba2e55d8f94858e34abb0c0162aec550d0abb1ee57caec2c8d72bb0b076caec221d32bb867174aec7ead52bb166b64aec5ead12bb1eeb78aec2c6d62bb1e5b68aec5aed22bb15bb70aec28ed42bb0d3560aef7c3502bb09757f2ec2ee57cbb17210658779762f9a9e5d8451bb97754baae5d8b31b3977c41a8e5d84afbd97614f6b65d8b3db59763cf6965d8aeeb99763f56a65d8435b197614d6865d8ebdbe9763c0eba5d8f83b6976197a9a5d8636ba9762a86fd20d52ec300594bb1545452ef7175e4bb0981592ec5e05a4bb1617492ec5775c4bb46db512ec789584bb0c25412eef175f8bb905d43c86f1761322b85cee2ec300538bb1545762ec5f3558bb0991662ef93b518bb1e817a2ec2e0568bb08276a2ec577528bb46db722ec789548bb0c25622ee417508bb0cbd7c2ec31b570bb1d7b6c2ec7ead30bb1d6b742ec7f6d50bb0a7b642ec2c1d10bb0b61782ec573560bb0b23682ec31d42d29905d84c8b81762a86a05d8f72b01761646805d8443bfe762cd6bf9d8bb5b7e7614769f9d85b085a53df3b081557cef4e759f3b0cf546ce63e762a8af79df3ceade76f61ed79d937fa5e77dc3a46daf3cec2ec54f3b17cd63cec228d0f3b1e0d7dcec3435773b1ef16dcef8835373b0a7b75cec7ead573b08eb65cec22ed173b1d7b79cec32f5673b5b5f063674e76194e939d8ed3b8e764686a39d8be9b0e761066839d85bcbf67612a6bd9d8ba9b7676137a9d9d8fa5bb6762ce6ad9d8aa3b3677f1420b46c6cec76c5eb3b15455acec7c8dab3b969d4acec57e5cb3b0bf952cec5fe58b3b1ff942cec7b1df33b1de75ccec2ebdb33b156f4ccec7dbdd33b7b0f54ceff875933b26ff44cec79bde33b767758cec763da33b1e2548cec3095c33b0c9150cecec2d833b0a6b40cec7c1dfd3b0b235f4ec5af5bd3b09834f4ecd12ddd3b5709574ec24bd9d3b0a79474ec5aa5ed3b0ab95b4ec7e65ad3b4a55060565a762a8ae69d85e6a9a763e46c69dc14ea1a76147afa9d8b1eaea763c7ada9d8b53a6a762b2eea9d8677aaa763d3eca9d8b5fa2a762d46f29dfdf4aca76f61ed29d937fa4a762a9ee29db6daa8a77495ac29df70e878fb053b08017e4ec3005793b1db16e4ec2ec5393b1fff764ee6fb5593bc09d664ec3105193b16417a4ec2fc5693b17a76a4ec2de5293bb89d724ec789d493b7d09624edb5c5093b1dd57c4ef98451839b89d8aa2b62762aaa989df08eba2764dfea89d8ebdb22762ef6889d8fd5bc27614d6b09d853db42762d0e909df88eb82763c4aa09dea3ca91e3813bb21d404ee7c75fe3b0c575f8ec77bdbe3b1f9f7f0e67c77b63aef1d85bcabc76171ecf1da43da3c762b62f71d84d8adc774e3ad71d8bcea5c777c22e71df58a888334e3b220d638ef51450e3bd4a17d8ec31cd763b37e756aa76c7618029b1d85d8bac762a8aab1df30eb2c77fc3a8b1d8aa8bcc763aa2b31d8bc0b4c7616f2931df08eb8c762b3aa31d84aeb0c764dfe831d8ebdbf47616f6bd1d8bbdb74763f569d1d8435bb47614d6ad1d853db34762e368d1d84adbd4762d0eb51df88eb54762b8a951d8512b947611cea51d8eb4b147690f6851d8edcbe4762b62b91d84d8b64763dce991d8b54ba4761062a91d8518b247615d2891d9b15abd13e23b08a3588ec7735a23b15cd488ec22346f81e11d8aa2a8476eceec11d8f12a0476184ae214ff0ec55157c3b7b0f6f0ec9bfd3c3b7677770ec78955c3b09c5670ec30951c3b39cb7b0ee54556c3b0a7b6b0ec7ead2c3b0c87548a798761802a61d8be6b18761146861d8f52be876134aba1d860bb6877982a9a1db0a1ba8762d7aaa1d8ff5b287658428a1d84b5bc8763afada24d90ee8875a43bd81d490ec7e7dc43b447b048f688761002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb634ffec77fddffb09f957fec77759ffb3eb347fec7c1deffb0a6b5aaa6dff62a8ad7fdf076a5ff7f7fae7fde5fea9ff62ccec7fd8f8ba1ff757fa1656fdfec551577fbe0ed6dfec311d37fb0d2775fec219d57fb09f95d0672ff7c1da8bfdf1febcff62e6eb3fd8b5bb4ff618ee93fd8eee9932bc7fbe0ed51feef7f587fb1ddd41fec8c05fbfb0c7f3d876f7f62a8addfdf076a77f76bfaedfd863fab7f7c41acdfd84fca37f63cf6f5fd90c5825eb6bfb15456afef83b52bfb6f0b72feee8354bfb09f9067f717f63ffe85fd8b6fbe7f63dbeb9fd8aefb67f62fbe99fd8fefba7f6184ea9fd8f0bb27f6146e89fd8537bc7f62cdeb1fd850f9be03a3fb1fff48fef83b5c3fb0b7550fef7bf4d021c1fd8ff6a07f61502fefd8b8885d537dfbbe31062777bf7c1da9efded40bbbf61762aefdf076b3bf74dfa8efd85f8bdbf62d4eb6fd8f53b5bf63f4e96fd8633b9bf63beac6b8d37ef83b58dfbfafd437ec27d415fdfafdf076aebf795dadafdf076a6bf725faeafd8628aabf62f0ecafd8acba2bf614aef2fd8f2bacbf63bbad2fd8efa9f47b25fbe0ed717ed98b545fbe0ed617ee23f505fb8aed7e7ef83b579fbc8fd6e7ec27d539fb0c5f767ec5fbd59fb087f667ec297d19fb1dff7a7ec57fd69fb0c776a7ef9b9529fbe5e9727ec2f3549fbe0ed627ec337d09fb8ab97c7ec775571fb7d096c7edb5c531fb159d747ed92f551fb2abd058a723f7c1da7234c47ec2565e1fb1559587ec2d1da1fb154f487ef83b5c1fbff7d507ec77d581fb0bdd407ec77fcc27dff7df076afdf6119edf7d8eeea7df693b27d1ef7bec7ffd5efbe0ed67bee4bb51efb937d7bbec79656efb1d596bbec559d2efb09f773bec2fdd4efb15f763bec5bdd0efb1d677dbec5fdd76fb08f76dbec555d36fb1e4775bec5ddd56fb1d7765bec251d16fb0b7779bec55dd66fb163569beeb515f629937d9d59b8df61802a37d8aa2b0df63ffe837d84c8bf5f7c1dabd7dce3eb75f6188e9d7d8b23bb5f62ccead7d84b3b35f62bae8d7d8eebbd5f62faeb57d851bb55f62e6e957d8b5bb95f62f6ea57d8fdbb15f62b02857d8fc0be5f618eeb97d8aabb65f62c6a997d85bcba5f613eaa97dc93eb25f6137a897da36dbc5f616aeb17d8f12b45f6184a917d9d85b85f63eaea17d8535b05f616d6817d861dbf9f63e0ebe7d85b0b79f62e469e7d8591bb9f61406ae7dd53eb39f673968e7d853dbd9f63f56b67d8643b59f61146967d85a1b99f63c86a67d8b6bb19f611c6867d8b54be9f61906ba7d866bb69f62d929a7d8f02ba9f63da2330ad53ec78dd94fb4efd453ec20dde4fb1695593ec31d5a4fb16bd1d56649f62b3ae27d8aeea89f6106ec27d84dea09f616aefc7d867aaf1f63eaedc7da43dbc8f338fb17cd763ec228d58fb1fff663ef83b518fbcbbd7a3ec27f568fb17fd6a3ec7ff528fb0b63723ec5d8d48fb0ba7623ec7e9d08fb08577c3ec295d70fb15ef6c3ec5e7d30fb1f7f743ec7f7d50fb1dff643ec5fdd10fb1635783ec2de560fb09f5683ec551520fbe7bd703ec577540fb08df603ee7ef500fb0a257fded850d7f7b0d236fdeccacc2bd59fbd8aa2bbef72f7aafbdca8ab3ef61a468fbd8f7cbdef615f2b7bd8b17b5ef735a209aecbdef8544167de7bdad37a9ef63c46c7bd8583a1ef63f56fbbd8af5aeef6c286dbbd84dea6ef72a2aebbd84c7aaef69dfa0b3ee5dec7ffd177bedbd79dec7b7d677b15df69dec5f7d277b0c2771dec289d477b1e1761dec245d077b0a6f7edec59bd7b7b0a1f6edec587d3b7b7709047b7b6f61002adbd8ed8b36f62f9a8dbdf076bd6f62c6ab5bdc6f6b56f7f97a95bd8440b96f618a2a5bd8b28b16f63ca285bd8fc3be6f62bceb9bd8ff3b66f63e2e99bd8f4bba6f63f2ea9bd8b2bb26f62ace89bdbd87bc6f64dfeb1bd84deb46f616ce91bd8fb3b86f7157aa1bd9d85b06f614d681bd8483bfaf63e0ebebdf95eb7af616469ebd8b91bbaf61306aebd8b5eb3af668968ebd8541bdaf6ae12b6bd8636b5af62dce96bd8bf6b9af63b0aa6bd853cb1af62d5286bd8b5cbeaf63fe6babd8405b6af612a69abd8ea9baaf618e6aabdf148b2af61196e220c55ed873c2a89f2bd8aa2acaf62f9ad2bd8612a4af63df2e2bdad1ea8af6fa2ac2bd8b5ea0af6155a601afe5ec5515797b17cd6e5ec228d397be0ed765efecf5597b1725665ec571d197b0bc77a5ec205d697b1daf6a5ec5ebd297b0b1f725ec2a7d497b0b9f625ec317d097b0b777c5edec3d717b8f9d6c5ec9bfd317b1e1f745ed1b6d517b09bd645ec7895117b0c25785ec583d617b178f685ecec2d217b0c91705ec29ad417b1f07605ec2c8d017b17237f9ec260d7e7b16bd6f9ecd12d3e7b1ed9779ec2a0d5e7b5709679ec31b51e7b0b2f7b9ec590d6e7b1d856b9ec29e52e7b16a9739ec238d4e7b3bab639ecbccd0e7b175316a57ecf62a8abb3d8be6b6cf7c1da9b3dce9ebacf613eeab3d8ffbb2cf617ee8b3d8b7bbccf63aceb33d8f23b4cf62eee933d8ebbb8cf6128ea33d8abbb0cf7f62a833dbd87bf4f63c4abd3d8612b74f64dfe98ecce9ef83b5da7bd43d569ec5fbd9a7b0c7f469ec219dea7b0a5f5a9ec319daa7b1e574a9ec7fbdca7b0cff529ec57fd8a7b7b0f429ec2de5f27bee3d5c9ec5675b27b20414c9ec337dd27bc93d549ef85442e7dc93d8aa2a24f7c1daf13d867aac4f7427ad13d8f12a44f7f9aae13d8ebea41e3427b1545609ef83b5027b08cf7f1ed21ed7c7bf23d6f1ec563d3c7b175957267b8f62a8aae3df076b38f68db68e3d84debd8f63c4ab63d84e2b58f62b1e963d8467b98f67616a63d8535b18f618d6863d861dbe8f63d76ba3d85ddb68f7a47a9a3d866fba8f6e59aaa3dea50b28f7d62a8a3d867abc8f62b62b23de38e826c3a47b17cd491eedd95c47b2ba1511ec3005847b17cd411ec34d5f87b1ee55e1ef6235b87b0c954e1ec29edd87b0c65561ec7ead987b0d41461ec321de87b8a2d5a1ec5c850119d43d8aa2a50f7df3ae43dc41ea90f63b8ec43d8be3a10f6182e) (ReplayFast.packedGroup 6 0x98775e1f8f0c1645abc38591b2f0fb11a8bc39555b8f0be7870bff59e1c5755a787ced549e1ef70c127de3c38be6a8f0e1146c3c38aa1a0f0e3c86fdc3c268831b37b8717cd6ee1f170d3b87614376e1c57ad5b870beb66e1c7ead1b870a6b7ae1c2c1d6b87177b6ae1c5c8d2b870b2372e1c550d4b871eed06367170e176285c38aa2be70e2f9ab9c38451b670f2a8699c3d261ba70e18daa9c38bf6b270f298689c38b91bc70e160eb1c38b83b470e3e0e91c38fd5b870e10d6a1c38535b070e2bd681c38b5dbfb0e2b76bec38643b7b0e18369ec38f3dbbb0ff586aec38631b3b0e2c868ec3c361bdb0e191ab6c38ba6b5b0e1a6a96c38404b9b0e3c8aa6c3996eb1b0e113a0a74c361c7e343d99fac38451aeb0e11c6dac38446a6b0e3d9aeac3867aaab0e1a6acac385d8a2b0e2a8af2c385e6acb0e17fed2c38aa1a4b0e109ae2c38404a8b0e3d0ac2c3852aa0b0e177afcc38f44af30e2d1edcc38ba8a730e2ab2ecc3be84ab30edae2ccc3965ba330e195af4c38b58ad30f22a2d4c38be8a60c329870a037261c33d50985a4c38be6b130e155aa942c261c2f35f18717cd5c61c2ffdb1870c6d4c61c5fb5d18787435461f9d0d91870ce34461c320de1870a2f5861c55e5a1871ed14861c8addc1871e335061c24cd81872cb74061e710dfe8709535fa1c754dbe8708c54fa1c5e2dde871f4b57a1c77cd9e870c4b47a1c752dee871fd95ba1c24d5ae870cad4ba1c7db51489e7438451a9d0e11c6c743fec18321b0e870bb17da1c5515768717cd6da1c228d36870c6375a1c590d56870b2365a1c2c1d1687170779a1c7c1d6687088769a1c7ead2687086b71a1c29ad4687166b61a1c57ad06871e077ea1c2b6d7a871e7b6ea1c5a6d3a871e8376a1f3b955a871ecd66a1c32351a8708097aa1c79156a870b256aa1d467465b995438ebdb950e2ef6a5438fd5b150e14d685438583be50e2d0eb9438b91b650e164699438451ba50e3c8647f0d4a1c2ffd92870a6d44a1e890de2870cf558a1e190da2870a0348a1c2a0dc2870a2f50a1c55e582871ed140a1c8addfc871e335f21c24cdbc872cb74f21c254ddc871d535721c55659c8708c54721c5e2dec870bb35b21c77cdac870c4b4b21c7f65cc8709355321c20a58c870ba50f5a6190e1802fa438451ae90e2e46da438583a690e3f56ea438eedaa90e2d76ca438adda290e190ef243869aac90e2b7ad2438471a490e3c86e2438fc6afba3448715656121c7dd504870bff7e21e710d788748116e21c331548859c438f19bb10e1666ac4384a9b310e11a68c438f29bd10e1516b4438f45b510e3e9694438445b910ec4a68442d221d9b358887be3105a76110e1002f84385e6ae10e3baad8438ab2a610e2c2ae843868aaa10f22a2c84385d2a210f83fa0cacf821c551560871fff6821f83b52087ef7d7021c5da540871f596021f820d008715d57fc1e78957f0716356fc1c20d53f0716df77c1c7b7d5f0715df67c1c777d1f0717df7bc1c7f7d6f070c276bc1c289d2f071e1773c1c245d4f070a3763c1c29bd0f07166f7dc1c287d7707161f6dc1c20fd3707165f75c1c2b7d570709f965c1c7775170709f579c1c5f356707d28369c1c2ab52707f22171c1da0254707918361c1cca3d0707dd837ec1c7ead7b070b0763107760e18029d8385d8bb60e1146ad838bd5b360e2bd68d838fadbd60e19f6b5838643b560ec28695838471b960e596ea583b3a4b160e3e0e85838535be60e15b6b9838f3db660f706299838fbeba60e2fc6a9838f66b260e189289838aa1bc60ed97eb18386a0b460eadb653bec8c1c3005c3070bb150c1c5515830708a340c1c318dfd0716435f41c25f5bd070b234f41c2c1ddd0717075741c7c1d9d071fab4741c21aded070a6b5b41c5eadad0715eb4b41c266dcd070cfb5341c2e6d8d0715fb4341c2b6df50761435d41db2fdb507b8314d41c3505d5071e455541c7ef5950716294541c2025e5070d195941c20442b31d2838be6a4a0e1146e2839947a8a0edae2c283ca41a0a0f9906fc838636af20e3af6dc838fd5a720e160eec83974bab20e2bc61722e641c2f3519070a6d7a41c32b569071d656a41c7ffd7df994838be6b920e1146a4838f5eb120e157a84838636be20e3af6b8838bbdb620e3f5698838535ba20e19b6a8838583b220e17d688838b43bc20e1646b083b0a1b420e11c690838449970bbc1070bb15041c7ffd8107e0ed4041f47f5fe0797035f81e2c0dbe071f614f81c2fc5de0717f15781c7e1d9e070a274781c5a9dee071ea75b81c7e9dae0793fd063365c0e1762e7038fffa9c0fc1dac7038628a1c0e2be2fb038ef8aec0e2f0edb03848ba6c0e2b2eeb038ecbaac0e14aecb03c9fe8795b16071fff7981f83b566073ab36981e740d26071dc77181c7f9d46071faf6181c587d06071f1f7e81c7a7d7a07085f6e81e4ff414bd9d0385d8bb40e2a8aad038be6b340e11468d03f076bd40f8bfab503e001b540e3fe295038afcb940e100aa5038602b140e140a85038b63be40e2bceb9038eebb640e2f5e99038eb7ba40e19dea9038ef7b240e17de89038fb8bc40e2de2b1038f31b440e3fde910384fcb840e3bbaa103b7efb040f300681038637bf80f8806be03de01b780e197a9e038636bb80e3af6ae0385bdb380e3ef68e03847dbd80e3f56b6038435b580e2cd6960384b5b980e1136a6038583b180e2e3686038eddbe80e1376ba038f35b680e16469a038600ba80e1a6aaa0385a1b280e2f1a8a03d101bc80ea77eb203850cb480e1a8292038450b880e2e421674d101c300584070b694101c7795f8071ea10b3a6f00e12dedc038eeaa700e596eec038be6ab00e197acc038636a300e3af6f4038fd5ad00e160ed4038591a500e1686e4038697a900e2cf28e50e201c5f35080717ed7c01c2ab5700709bd6c01c34f5238198038be6ba00e983ea803baf7b200e3dfa880384debc00e1a7ab003865eb400e141e90038636b800e2fdaa003864ea5303800715454001c228dfffbe0ed5ffeedff5bffb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5e38baea178e18daf9e38ebdae78e2ef6d9e38fd5a678e14d6e9e38583aa78e2d0ec9e38691a278e177a4744f8f1c551563c70bcd68f1c2ffd23c77d0970f1db5c543c7a82360f1edb8d03c70c797f71c27e57dc71ef96f71c2be53dc71df77771c28bd5dc71eaf6771d75c51dc7e2217b71e9c8d0229b6e3d371b5b8e17fe96e385a1b9b8f45c61eaed371c55158dc717cd4371c2ffdf5c70d235d71c2c1db5c71fab4d71c75edd5c798235571c77dd95c7c2e34571c31b5e5c7175d5971fcf0da5c70b594971c5a3dc5c79d2305a768b8e2cf2be50e171c2f3505c70bff7e71c29b579c70cad6e71f5bc4169d9ce3bd87bb38f7786ace38aa2b338e2f9a8ce385ffbd38f01c6b4e3863cb538e144a94e384fcb938e3df2a4e3857cb138e3bee84e38517be38e3d5eb8e38eacb638fe1c698e38adeba38e18daa8e3c471b238e2a861e22c471c2ffd21c5f0e385ffac38f41c6d0e38f11a438f7446e0e3cd6885d7b41c708a36071c790ceef180e38be6bfd8e2e46bf6393648348bbec70bff4fb1fdd8ddec70b9757b1c26dd9ec716ef47b1c567d7029f7638b1aadd8fb2c6d763ceb1a5d8ffac6e763f9b1a9d8fb6c6c763d5b1a1d8e2bf2fb638af3aed8e2f5eb814edb1c314536c71de775b1c205d7029ab63bd87b2d8ff7d28b63dde1a4d8be6c7172559b1c7f9da6c70baf5c0a64d8fc1dae363cb86a8d8f9ac6c3638b2ba0d8e2fdeb814feb1c7e1d7ac71ec76eb1c2f1d70299d638b33bb58e2baead638bebae0539ac7154546b1c9bfdeac78abd5ab1cec2daac70a6b4ab1c31adcac70c3b52b1c241d8ac785a542b1fcaf5f2c7368b5cb1c7d65e889d963f076a658e1292e9638523aa58e3ccec96384eba258e17aef163843bac58ef61ed163dde1a458e4dfee163c936a858f157ac1638b5ea058eb47afe639f39af98ef096de638535a798e120ef2bcf731c20055cc715456731c2f351cc70bff7b31c5ffd6cc7e0ed6b31f118d2cc709497331c55254cc71d496331c2d250cc717497d31c291d74c71e676d31c275d34c70bd77531c7cdd54c709b76531c21dd14c716357931eef0d64c77b0f6931fefa524c726ff7131c26f544c78abd6131c5d5d04c76b797e31e21b578c70c256e31c7d6538c70b237631c5af558c709576631c260d18c7344b7a31d5c2568c70ad76a31c29e528c71d857231c23a548c73b3d055c7118e2ffe8463ffd1be18fc0c6b863f821b618e14fe986384bfba18e3e4ea8638453b218e152e88638b4bbc18e116eb06385b7b418e2ede9063844fbee8bc0c70bff5031c5bfd80c7159f4031c2dfd5f45ffa385ffafe8e2ffedfa3f076a7e8e13feefa3f821875fb5f470bff67d1c5ffd1f47dba37bd1c79fd6f471f276bd1c229d2f470a9773d1c5a5d4f4708b763d1c2dbd0f47176f7dd1c327d77471f3f5f3876e8e2f9a9ba385ffbae8fe086aba384d3b2e8e2b4e8ba385cbbce8e2f2eb3a38adbb4e8e2dde93a38f77b8e8e3b3ea3a384dfb0e8f7c4683a3840abf68f8e46bda38aceb768e18469da38576bb68f6346ada38eacb368e3bee8da38baebd68e18dab5a385bdb568e2ef695a38fbdb968ef61ea5a38435b168e14d685a38b35be68f9daab9a385edb668e3b7699a38b43ba68e1376a9a3869ab268e114689a3cd51bc68e3f1a47f0d8d1c5f35a34708a348d1c2ffdc347eaa350d1c77dd8347175d40d1c31b5fd470b7b5f51c5dedbd471f7b4f51dec3ddd47086b5751c29ad9d47166b4751f3b55ed470bdb5b51c76edad4716874b51c26edcd47093f5351c34d58d479aa34351c7e35f54708e35d51c320db5475769051766a8f7dd20c00f551c5f35554717696551e128d15470c6d7951c5fb56547171d6951e328d254761437151c77ad45470beb6151c21ad05470a6b7e51c76ed79471ebb6e51c2ffd39470d357651c33d559477ccd6651e6064127d8ca385ffbd28fd046b4a3849fb528f9daa94a39d85b928e14d6a4a38f5db128e1776d818c251c2f35f14717cd5c51c228db1470bff4c51c75edd1470b7b5451c5ded91471f7b4451dec3de1471fab5851c21ada1470a6b4851c59adc147ced55051c5bed81471dbb4051c5a1dfe4709bb5f91c24fdbe4717dd4f91db5c5de47a8235791c5fb59e47171d4791c32b5ee47a7235b91c28bdae470c834b91c34d5ce47aee9047169c8e12f276dae391c2ffd0e47fe237d91f648d764715d56d91f3b553647093f7591f2c8d56471d596c1172c8e2a8a8b2385e6bcc8e17feb3238efbb4c8e13f29323efe1b8c8e3cb2a32385acb0c8efa128323b6b8bf48e2d1ebd2385a7b748fade2ad22ce91c2f35da4717ed5691c32b59a470bcd4691c33d5ea472cb75a91f7945aa4791514a91fa0c5ca478e515291c2d958a47166d4291c2d15f2471f455c91c59e59961d9238aa2a648e17fee923c491aa48e3beec92384fca208b124715457891c2ffd62471d596891e208d22470c797091c7be542470af96091c28bd02479ad10f577f88f6c461544df11c5515bc470bff4f11c5d7ddc479e255711eef0d9c477b0f4711ee88dec4796235b11c2895ac471e2541116588e7616e6238535a988e18d6c623861da188e3d76fa2385ddb688b744781250be67688f6eca9a23869aba88f5786aa238600b288e2f9a8a238511bc88f8446b2238636b488e3dca9223864ab888e12eaa2238ae095cfb84471eed0be66088e17fefc23efe1af08e3beedc238eaca708f1846ec238bafab08f3c4acc238efabdf0b18470bff7a11c27d56847a4236a11c5c8d2847bbc37211f3b557045a42385ffb108f60468423b0a1be08f7f86b823849fb608edae29823aeb8ba08e19eafa14d411c31cd904737e7508a6208f7786f023bd87aaf0b604715eb6811c2fad20471feb7011c7ead40470a6b6011c25ad00470b077fe1c5ded3785bfc3e76ab8853bf870bff4fe1c5da5df8709f557e1e0dd59f87175f47e1fcf0def877b0f5be1eef0daf8717234be1c2c8dcf87cbc353e1d850d8f871feb43e1c25adf787098771e16ef0e160edbc3b68987c1b3787) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x176f58c9e084c3dddd19385ffa464e2ffee1938f8ba864e1a6ec1938ab7a064e163efe93845fafa4f042615beef49c2ffd3d2717ff7749c7ffd5d27e0ed6749fca4d1d270a7f7b49c59fd6d271e7f6b49c25fd2d27157f7349c7c9d4d2708a76349c2a5d0d2716977d49c7cdd752708b76d49c2dbd3527089f7549c327d55271f3f6549c277d1527be710ebf7ca4f6426b293e289b4a4f052692938fffb8a4e186ea293d209b0a4e16eaac92c149c2ffdf9271fff5e49fc10db927ffa34e49c2f7dd92709f552096b24e1002cc938aa2a324e179af49385ffad24e3ffed493f076a524e1292e4938aa4a924e3a92c49385a4a124e108ef8938523ae24e14ced8938f33a624e3daee89384ebaa24e17aec893861ba224e126ef093869bac24e156ed09384dba424e2c02e093843ba824e2c6ac0938efaa024ffd9aff138febafc4e2c6edf138eeaa7c4f1626ef13e589abc4e12aecf1384fca3c4e3bbaf7138facadc4fce26d71384dea5c4ed6f2e5acf389c55154e2717cd6389c7fed0e271fab7d89c75ed762716bd6d89df50d362716057589c5b155627483d15d072c4e3ab2a312c589c5515e6271e255989c5925a62750934989c2335c62728e5137f68c4e3ffec31385bca0c4e11d2fd13a9e6af44e14e6dd138b39a744e3ce6ed13858cab44e3aa6cd138ba9a344e11a6f5138ee9ad44e1066d5138599a544e10a2e5138ad8a944e19a21fe0e289f83b50a271da17c89fd04d72279a136c89ff04d32270b757489e444d5227f1136489c21dd12271df558227c44e17feb113e7b1b444e2c6a8112c889f83b5c22716575089c77d582271e61050b6044f9826fe13f076af84f6c26de13dc0aa784e2bf2ee138563ab84e3edece138bf7a384ed246f6138eeeb19336c2715456b09f83b52c2715c77309c5ebd4c270a9f6309c317d0c2761ad7d09c77d574271ddd6d09c7d65ce719a138fffba84e2bbeaa138f0bb284e186e8a138537bc84e143ed7e4d909c2ffda42708574909c2eddc42715ef5109c5e7d84271eff4109ee055e085fc13d209af04e3b42dc13fa09a704fbec6ec138f8bab04e1a6ecc138ab7a304e163eb814fa09c20f5682709976a09c2add282708ef7209c5a7dafc9a41385ffb104f70268413855bbe04fe086177edc09c2005b02715454c09c2f35d0270bff5409f83b5902797e34409c2525e0271d495809c2d25a0270a474809c799dc02709d75009c2f5d80270d374009c26ddffc708775ff1fb98dbfc716354ff1dec3ddfc7fbe957f1eef0d9fc726ff47f1c5c8defc709bd5bf1c3095afc76b79443665f8e2a8ae7e38be6a9f8e1146c7e385ffa1f8fe086fbe3ffd1aef8e2dfedbe384d3a6f8e2b4eebe385cbaaf8e2f2ecbe38adba2f8e2ddef3e38f77acf8e2b3ed3e38ecfa4f8e137ee3e38adfa8f8e16fec3e3f731a0f8f39c6fde38aeaaf78f3c4adde3e76aa778e2ebeede3849fab78fe3c6cde38f2ca378e2ab2f5e38eacad78e2d1ed5e38efba578e13f2e5e3f9e1a978e3dba) (ReplayFast.packedGroup 2 0xb39385ffb4e4e2ffe93938fffb8e4fc1daa393fcc9b0e4f624a8393853fbf64e2cfebd938f3fb764e12fe9d938abfbb64e3e4ead938453b364e152e8d938b4bbd64e3e6eb593845bb564e16de95938bb7b964e113ea593864fb164e3e7e8593845fb2a4bf3270bff5cc9c5ffdb327d1934cc9f7a4dd32715f954c9c579d932709d744c9c5ebde327)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| pos 87 ||| pos 106 ||| neg 107 ||| neg 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| pos 87 ||| pos 106 ||| neg 107 ||| neg 118) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| pos 87 ||| pos 106 ||| neg 107 ||| neg 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b106 : f 106 = false) (b107 : f 107 = true) (b118 : f 118 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 65, 85, 152, 174, 212, 215, 237] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| pos 87 ||| pos 106 ||| neg 107 ||| neg 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 237).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h237 : (2 ^ 237 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h65, h85, h152, h174, h212, h215, h237]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 237/2=118 by decide, show 237%2=1 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b118 : CertH5.Sinz.extAssign p w 118 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b32 b42 b76 b87 b106 b107 b118
