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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719709601923))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 110512261111943) (leaf 110512261111941))) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 113810124955783) (.fork (leaf 120294539230241169366663302) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 84023517546408279781031942) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606352326811) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 123708011454623) (leaf 123708011454621)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 101716168335497))) (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 128152926073696271925018760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 33538124898317))))) (.fork (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 25841409253391))) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 1450033)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 64325524299827) (.fork (leaf 64325524299797) (leaf 64324987297813))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968418983) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362543153)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 127008023060679)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))) (.fork (leaf 127007486173319) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 57730333810761) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107668906183) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 137826103698209809360273604)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 120410416455883) (leaf 113813212455051))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 121509793849541)))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 130306960629901)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 1695823) (leaf 61028331806791))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 44535523123217))) (.fork (leaf 101553901350691461298487368) (.fork (leaf 123709085573325) (leaf 132505178595533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 64327135158341) (.fork (leaf 64327403610181) (leaf 64327672045637))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 1761367))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511432038939215151126) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 135804250415303) (leaf 135804653068487)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930377))) (.fork (leaf 142662397308512430324252824) (.fork (leaf 1794139) (leaf 67626206978075))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538517150))) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123710025212065))))) (.fork (.fork (.fork (leaf 123710025179297) (leaf 123709890961569)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 61029942616163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 1941613)) (.fork (leaf 68726792429613) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 148707174039094307952623788)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291503)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 140203907735759))) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 132507192107185) (leaf 132507192074417)) (.fork (leaf 141303419347177) (.fork (leaf 132507057856689) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 65427854778423)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440295513)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)) (.fork (leaf 136905775554745) (.fork (leaf 136905775456473) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846119099))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607277) (.fork (leaf 68727732084845) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 2089087)) (.fork (leaf 70927023825007) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4276487) (leaf 4243725))) (.fork (leaf 4292877) (.fork (leaf 4227345) (leaf 4260113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4292895) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4210999))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4227409))) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4325715)))))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4276583) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4456927)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 12214558774)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 15033172059))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ff81ffc0fff2dc19933da48c07f207f303f9d0fe80fea072781ca00e940e96076781da00f6c0f6e03e401f241f9e07e8c95307fe07ff19314c97a89fa073d01d701ebc0f6e72100f7783ff03ff81d1e076507b501f180fd0e4201fb507fe07ff03ffcb70664a703f903f981fce87f407f50393c0e50074a074b03b3c0ed007b603e401f241f9e07dc639f0febb21319144c9408fff03b0b90490aed926a0ffc0fff308398bfd0fbc857cc82504004515216790ffc0fff2dc1812501254092b024b01c400e240732073383adc0eb8075e03b0a1d900eca076a03b6220180ee08ac6057d966fc1d7e8ec6455d991a0c8d20754427e02eec135e647302f609ed6d69c28a9167c8dff46af837ac17ac30af4503028d85e0842ea1357918a14548a4704930c9090b3014e23fd90fff027b012e159e4867246732339d098c0cab0657019601976066003330114111b4845910ff5b83042d9905cc858e41f42bb19110c88e8770457dd10683ff18de5158d9102b7060ea6457d8219c3a159064b70664362a07227e80e340f6f07bf2c495177764c61454db83071d03d780f9407d156b0a2bec177609af9ce70fff07dd03a1c0ec207b203e153f583ff01d400edc0f7a07cf03fdda81d841ec824885b320b98df51d1e076507b501f1aa07417800e98076a03dc03e5a9fac1ff8c81c876a30838fee8200228a90b3c87fe2dc198fd10928092b024b01c481cce075c03af01d940ed88770719d82b18786e4bef30f707fb0189c85ec029089ed6d84428a9167c862843ff1841cc5fe8ff60396039680e9c0e9e076d03dd81eee0f9a07cd81fb01fb407f6319d98e711574523c2adc83eb90fc8e3c744d3826a813560f16477da13f0c3ce8bb705d7016c51bd68dee46af81ac80e0c0e160312a17b945c428a90b3c87fe121788eb4c41463b64278813f013ee04fa077da1e891eaea3ae2111b89caa2058ec90ffc061631d10f57851522cf90ffc062543832357c1bd6620c077db8e840b628bae30f3a13581e2ce25c0f2d09e68a7d059e43ff016c80b52c7b50f2d3c3730f7028a9167c87fe31c0213c40a4404fc04fb813e81df687a247aba26acc70e8bda02d8b8e201854311e0ffd8e120ffc63820623b88b88b583eba0c508c274f770b3e4627249b0312c1ff8c6ee074e03b603dd81f35503a158c634d31ae18d7cc6ce636d31b5227e81cf40f5ea81d0451073d81d02a074f0dc97de61eec6c90a4e073f81ebaa0756e0cb0e86359075303dfaa074387c1c6e071ea81d0e66075d03afaa07428a93fd85ea80d0da1ac80d6206e1038214b40bd4e1a2d44d7d117adc1812500e240e6703ae01d780ee0bc3730f707fb0b6485ea805eb0bc59339eb487435901c12f53c10011454859e43ff03ff8b7066311424a024a812560496049701c481cce075c03af03b3d0ed887704563187b8786e4bef0ff6017b0bd500eae53da96c210a4209af031322f580ea8860c0d22a90e80eb484f2050d812e12f3613aa1ffc62ff7181b841c0fe407f4072781ca00e940e9603b401ed81edc07c8c5df07fe07fb03e680fed8bea0ffc0ffe2dc181ff1c20e3fae0ffc0ffe317683f9d1c9e072803a503a580ed007b607b701f241f9f1cfa167c87fe308381cb01cb4074e074f03b681eec0f7707cd81fb0c47c85403138a2e680c4205ba3163226ac1df68bae02d8a1bd91bdc8def5e1ba1ac00d640d662adc81b781bb60e160376015940c50e2ac458fa3f8859f218a10ffc62ab077da2eb80b6286f646f7237bd786e86b0035903598ab7206de06ed838580dd807e442b298ab1163e06384304896e83d152ef8200c2cf912dc629002d8a2df8171c62985850a35ed0d7c86b003590376c1bae07fe02b2815e4599e4c0c0fc907fe310581f91ab721a1b43590375c0ddd30360b3c8b3e431421ff81bd686f646f7237bd786e8d5f035801ac81acc55b906fb0376c1c2c06ec03f222ef9475a620a05bf02e380b52e27203d1218240aca4bba0c7104f46db707fe311f98935157455b903f2389a5135788361454859e43ff03bed09f861fd44d381358485e23ad078b21e598f6b896a0b3c8b7e02d4a16790af21da6229e915118c16c538429b02d980a2c0a2f04f34699851521ff8c4900efb427e6208851521ff8135662084278827dc09f407a262d60f57b11b0a2a851521ff81f5cd23c30f70f0dcc45c623442910291f1104686d0d6406b103708375c0ddd88b6a4802cfaa6ec856530f521005167c86223110816c514ee054942ba220e9f9d42ddc59f41ff8c3fa0efb44d5988601f5cd23c057de1f783ff015f0c4240c4e70f7356e710741ff8c40c30a130ff01f91475a23ae02bcd42f8338a73f6a21587b8786f87aa1af486be46bfa357c0d6406b40383037bb0f6556e6a11c1ff812dc057c2bb003eb9c3ce3c3730f7031390c4ce1e95850a35fd0d68070cc3c7070659168e0f83861878c31341899b11a9aaac3c707fe055d156e4c3bc1f92167c862846150309c8b2016c6167ce1d15850a35e90d7c8d5f035901c181bdc0c4e4313230a816ee16c608dc8a2a459f218a1c2a8619202d8a2df8c3280c4e4383238391c1e8d5f035801ac81af40dd606ed01c240d820de730d7a18c4184c61b042c482cb80aca0480451385da50b9015ca163e2cde0c50863842c402cdd0af205650237228a90b3c87fe06150164009008a1702a9017b8122e8f164457026a8485e23ad0ed3016a511acc544445f460c8301015e70c842cf90b55852a0b3c8b3e43ff016c516fc617030b9a18e40c1207a244f5022dc3b508cc7433227699c23806540655814601a3c0d2f067d81a441a5609bf42b2016a516df44a20c508638706f87098237228a9167c86284318830980c4c870647072383d0e108d5f035801ac81acc0d7a070381b681bce0d96060bb4ee4166e858902402289c0a4cae622ed30deb46f72357c0d640706070b031390c4c86284613a3f883ff016c8c24405793098218080c1407a244f5022dc3b508cc74332276990ca80cab04d5014601a3c066e067d81a44137e85640250214b856bc10050c508c4e43832357c1b760dd606ed01c240aca0bda031c2309c163f2efa14d40aef03ff1847044088519c2250cc74333219500cb00ca703450345c1a5e06881948e110966cb18f83cb410010b3c8abb053502a190a8ac544029717f042d4c28a91ffe5b832fbda25b8135e6083455d148f0158c056007db03edc1f740fbb07df03efc0e420722074381d100ec407b207b301f081f0c07e047d321f6909f80bbb02be02cf9c14a85aa211389014c1881e29306ea357c0e0d08c60802846e4314235781af40daf037c81c24614206384ed3092e51c1e86b2036d0379c8c1c8bef063f02cdd09220c2a1fa6810556db4fdca0802846e4515218a10c620c2602fa018990e0c8e0e4707a357c0d6006b206af035e80d9806f90367037e80db430a11fa691839082a8a2705efa2518090084c50220099a859f218a13c5223ad304a182640b628deb46af81c183a5c8c7a189d059e42d9016a514d60fffbf7d0b3e431422f5c0bd405b146f5a37b91abe06b2036c81c180d7c0e1603132c2840c7086487a1d046e47ff96e0cbf8a60743034221bc08fc08fe070f81c891cac0e57072f97f90398c11b91ffe5b830228823e811f60e1e03a223a681d3607522ff20ea787ff96e0c3356605c471d839fc1ebe0f8647c783e5c0fa05fe40fa5046e451522cf90c50db832fe8b800511fe09fa0280014040a040e36073d03aec1ebc0f6b03dc83dec0f7c08ef047b0319c1efe84fc05dd8fbf4c01807b17008980790bd205b146f5a1bd91bde86f846af81ac01acc06b4036401c181b1c0ddb03760359c0c4c840142b281858163c60221fb901309082a842804270ae68200a12d914f6085715cd07b4455d87698167c85e902d8a37ad1abe07060313218580f4a89e68a710b3e45bf016a80bd805e583890b3e5f060f7ac17ee85ec02f2817a40f0485b145bf017260ca428a90c50db832ffb218d81ff684fc05dd866bd1c1e86b2aaad0a2a6dc197fbcbfd28e66074797fa8753428a9b7060711039281cc109f960bab7065fe3476703b580ee28bbb69935b832fef22eec203087f1786f0a2a6dc197f590fe2d823427e0379d34601bd21454db831a1eb60b909f81fe61ffe0fb607db83ee81f7c0fbf039083a1c0ec407b207b301f0903ec3ffcb70605762fdea20585bf81029111c2aba8c7c1e46b70640ad023736e0cbf64847e072b0395c1cbe0731457dceb1adc197ebd0af81feab7065ba92dc197e9108a20e1e074d01d481d4e8bbb057dbe2fadc18b464b7065f882dd416e0cbf12057c03e883df80fe007d207fd83fe80ee253b365e981679b70607d9675422aec485e23ad05cd0bd242f54151ab706ac4e09a809aa038b03ca8b7065f7f457d817781ff6fc86b706079845dd89b91f17c3ffcb7065ba42fb22269c13560e6a03be01df81df40ef6073583bf80ef08eaa071383bb81dd6071403bb03ba8158c515aa8df19ab0200a28a91ffe044c2dc197c710e220e26073301cd01d740ebb075f01d891d9c0ed6076f03b7c1034081f03b8a3aa9158c04f602be17c900bd836d843ab2291c0a421a1b4757a1ac80d6c06e10707810d8189c8626430117ca934e686f246af81c240c508616061383ad90c708956030481d65126c0a07045b9a198763abf700ec08a9642b882f58b55c2e681774076042f601d590af20eaf5bc25e27859f218a11ffe5b832f74a17f017fc0bff031b031b80e5c0e5f03a801d481ef40f9e07f783efd1ff68efe4563013d80af80a2a6f79a2ee80fb0defc42910c2850c4a99a91af50a2a6f7a351500c4a89f7027d03d198b581eb28a861f9a7b2c8c4743832357c1af430a102f6151500f18afdc0fcd0fff2f6d83edc1f740fbe039081c881d0e074403d903d980f840f86121d877882002236d167cdb83056316f60bd3e8408022882298114e0e1f073d039fc1d1e0e97074f83a991cd4bc370ff6017b00e6c8e6f6f540686d0d640704070797a9c0c4c8c4e430602f58348a860a121d016c51cec8b7e050d813c812ac09d6467fa1a010ca80cab03389128d0d31088e79c228aa14548b3e4290827dc5e2caa2f45eb016a9b00c28a9167c86286dc1979bd149c0e3a038f01d001eb60f5e03e301f280f9c07d143bb2f0dcb9f01fec07c3adb610bd80a47029083c191e3c9a1b422481ac81c1e062646272183017ac1a4544db81828487405b143d323098143604f204ab018e13576999e46571a56851522cf9b7065e5c03be03bfd0efc0ef607358389c1ddc0eeb038a03ba8a8debc370523814843fd96e32b7065e1507bf01fc40e6007d2039883a9c1efe07f907fd0f0dc09ec5e3b45cd041000fb2de4922a18fce851536e0c0af25e4245239567d17d73c121454db8303cc2de10bc4e0f1a44d7593a851536e0c6db085ec0523814701e3487984d0da1ac80d6206e106eb81bb8bc4a07d9566990a54a8d60579046d371c423642cf9a6ec90ba4200a2cf90aca0a772c46a15250de4853106af810550e125a28442758808515373ecbc108e3b071f01d041ebe0f8f07cb81f0517743690691f36d882002236d0b3c87fe2dc1977b10872043a03948396c30b08cbe4330213d80bd806540657038a90cf00d2f0673034ec0e2c9b04674202e9916fe04ac09a3059e4627a1ff81ffc0fff2dc1977390bc205e205e3831780b400b46027b017b00f128f2a690c22e991a748d3b432a032b8194e0ccf033c019800d1c1ac355a49a24823722cf90c50dd3d447f814000a020502038e01cf811de08f60633831a80f628bba2eca376d10b540bea053b028a918545d996ec2a1485968576b51454852202f482cf90b629cbe1bd705e90200a2cf90b628deb46af81ae81b0e06d106df838180e0c05ec06272305dbaa88531054ba1070106e271a18540a770313376155fc81c2214548b3e6eb721488baf885aa0615029dcbb0a86e0437121ac01acc0e07038436818200a1525152c853121322357c1abc0dd606ed4c83859f217a40b628deb46af836fc0de40e06038302ced1674b6814553015c42a4c28a9baa45d594523826b80bd20b3e42d8a37ad1abe06ba06c381b441b7e06f20383068c9167486266eaa215c4cd844548345a8bf74359037f82fb422e8129e271a08028c2a053b818990e0c870863982357c1acc0d5e06bb81b181b4e0dd606ed01b880aca587d02ba213b8109c11a6167c86286e9523198b04687d44379237991bce8bba06af81ac00d640deb07038383c0bd205b14615425f8200a28a9ba3a840c040f03a19177436d8452381484ba3c5d0489e1044cba1d0401451522cf908985b93440b810380e408bba1b6c2291c0a425d0402f4816c51bd68d5f06b5836fc0de40706021b02ce90c4c8571152d044c0615029dc0c4c870846b3035b80dc40436152d05402e72815e6e6c428a9b9e63c370ff6170edb6c411b9167c862845838161411ee582343792357c0d7006e806f5817a47d6c16c60e520e5b0c2c232f90cc084f6032a032b80bd80d2f0673038a9851e1c5a11b68a2a4627b72d113f404fe04ff027fc1c6e0e7b03d703da81ede3c372e1f87fb01ecebb9b478da291c0a4204490d0da1ac81c1e062645eb01830348aa43a03d2213c812ac04ea44cfaaa50340c28a90b3c8c4f6e5021788178c0bc7072b03a680f720f9707eb0315897de3c370ff603ca956da5a926e1d8fc782002100511b6846e47ff96fb0b90284110413011f81cbc04f62e470391d485e23ad055d910cee0c428a915545c434ff6237ad1bdc8d5f035901bc81c2c5c47452393c5678957099b8f8875107bd83e7ee1fd71b509ec078e5bc20236908d8dc7245cf110f8a8d658222c10c515614a819c539fb556a0802846e4515370ccb87e88aa04558207809ec5c4345cd017503fd88deb437b237b91abe06b0035901bc81b1c06d4070b1711d14740522039c225ac6f0809db046d211b11cee895602300118809749a8da2f50628459da2ce90b1041f61454bb9b452381486a11c28a9786e1fec1dcda291c0a3805210d39b51500de48d5f0384d44a8200a2cf90c508a57029601d04a832b0a145eb035fd210c86b405f5d22dae11170351f3e37880f890400446da3ffc1ef607b457ee013d8485e23ad055d87698475c361f446d21519195c0418032f0198008a0848210ff5bad2e03a2e683fd8bc376a17874685152ee6d148e052104d702cf909ec5bf103a301e190f24bc370d0dab34c852a06b20ed410a911c1e0f3b45bf06c1c62748eb45fb80abb1b0fab44c3c0411b9167c86284583816141c9c0f8f07ef023dcb04686f246af81ae00dd00deb02f603c3d0bd205b15f5b41ccadc1815d8815a5b83168c81679189edb832de121698169c0c5e0394839581d3407b907cb82d1818ac07f943be22beea21d6e0cb77e857c0e635b832dde215f03e956e0c5be65b832dd416ed015ee5b832dd387d9adc18b520b706514a2dc196eac0af96e960fca84f68a875b832cdfa15f07bfc15f039856e0c15f6ebd2a83a3f3a1ffe5b83057f01c900e4c0e8e03a401d981ed60f8e03f481fa80fdc0fb643f822b180af80a2a459f2f0dc3fd836d8452381484343686b20707831390c4c8bd60d22a1828185416c611b68a2a4627a1ff81ffc0fff030d16d3915fc058002c10317c0e480726074701d200ec8076607b581f141f1c0fcf43f481fa80fd88fdb03f703ed9a81c0ca6056316d7d134e09af03bd215ea7b7d6d510aec59bf03f0b68215baa5b5642ef13dbc3bd43e9d1576eb3a786e3c392c3b83e9d0ef489aba83d04004515216790ffc0ffe07ff96b050928092a0495812580e20071203990399c1d6e075c03af01d850eca0ecf43b481da80ed88edb03b701010194c0ac62d6e8f0dc97de5b1a442d96c90b65032421910d106880c041000ea884341d7f0a2a4523826bc343687544359010d00d6206e129680ebf851536bf80bd80eae4755a9ed4b61089af03aa227b809708671467321950195c06782d71a1748d714c90892c00bf745eb0bc596d182f9b075fa3b1915776b4e17341018082001d511d7e89ab04f7012e10ce28ce64673a1950195c06580667819e00d52066006830353c316a0578061fa3ab90bd80eab68fdcf458515226b81d5ccf4544478287c4cfc15d8b37e0ec6457b83afd157608672d6a21350757427bed6842fdd1d5c85f04ac50adb075721124113e8cbe433021950195c0662033c01994133e846c450d8287c467428a90b3c8c4f43ff03ff81ffe5a8445a7017800bc205e205e302f1c18bc0729072b03a5c1d340ed603dc83e5c1fac07f647f7831580fe48fba6a0703298158c09ef2d5021350795428a9b50e3c3725f796a281e54da92452381470b11a86f246af81c240bf168a26484496005fba2f585e2cb68c17cd900907d5c2e6820304f5d0ef959bf07e3b150d5a5428a90b3c8c4f43ff03ff81ffe5a0242d4017f017f40bfb02ff0316c1cb60e5e074f81d441dbc0f7b07cf83f780ff005a105a3818a41fec87f447df35038194c0ac62d01827bc1454da23452381470135e09ae03bf23cb91e2eda251e1b8686d0d640dd70377015e8b4a25a4e1f5f040042e9150f27cec1500b48e07e568d7011b1117c0565b0ff08db4224968b50ca80ca70667819e0b46a5a3b450f823ad2cacf962134c85f02c46a1bc91abe0709b451040065c3a255c0cca840a4657010f80cc0226e198e06840348034a876b0236a0c508bd62638863882bb1682aa1ad68340800bc371e1c8db61b0ee0faf45cd01df915ec0c3e4352a353d0d508654032c01968194e0ce7066705ddda8ea25da0aec54356d04950758b65681c15eef8be173405de061f28b547d7c13507974236d14548c4f43ff03ff81ffe592d44fd027ec09fc09ff038d038dc0e780e7b075d03d6c0f5c07b247b501ed90f700f7647bd0237c08e2062a031603298158c59332cd4166f8b3be89a77e4359da1b6c215d8b37e59b91ecf0a2a44d7826b8b36e0eea478da1e0535fe8cae0677819e80d400d46081ea10f8b38e45154338a1952cb9c1ff81ffe05ce02e802f9c179c04d044b784ca82bb54708515213c413dc3f2a44d78eeaacdb82bde739c1001145489af04d703ba91e368781422486bfd195c0cef033d01a80133eacc4207b0b9a2c9b96690975e1ec20a8059876a3803d9d157638a802f2817b00f028f1b420021124113e8cbe465fa19810ca80cab0657019e019dc0d0f1f932267d0994854642a2a17c80848f1fa1454bc372c3b83ba9135609ee2cb8a26b81e368781628ab3d2d0ce28cae032a033bc0cf406a0081ea10f8200c89579ee70a2a43143655d147430a146bda35fd0d6006b4070d81c3017ac06384fe083d9d157622e85c55832b83f148d1602f602c5c652207816a308f1b820021679167cd93a07b3a2aec45d08cae0677817940bd805e90812a1e050b62843e026522df8093805a94697a34d90ca8065a033881a180cb204ba65f6854585eb02aa85f373f1a0aec3c370820015e03d84216cb26053e6624b086703d821779892c10011454859e43ff03ff81ffe587045270293c0a500e3a038f039f80e800ebe07af01f090f8c07c847cb03e691f3c08070202816880b480ca605631638d0aec590a56b0a26bc661285de660132fe45152150013de58fe1dcda269c135e09ae03bb23c190ba56376173405444343234390d108689432a032ac0cb0065a0354819b80ccc0d4f033a062d411b486206c7381dd9135609766c6ed8ad880c237b90d640e16a77b3c372c3a161dc0eec89ab04f758cc82a221a191a1e868968baa1950195c065a0667833780cf006a90330034180ce818b528069777ac5622bd80ba405444343234391a1e86884344b45d50ca80cab0657019600cb40ccf066f019e00d52066e0330034180ccc0d4f033a062d411b4977744bb21881a01a09bb09430a2a43e024100787285ec052381470147c0521078323c7934369ae24359032b80d620d8f06cf836a80dc206652968361f40af408da4236222b8117c588d5d9ea2f5ac4542ce916768590b03d06284379237991abe06b003848f68d0c7089b6430c04f085c78574858f014e857341005167c884f04b5a1055172e66c2145489af080c34c98433821980f80d7600eed0400446da28a90ffc0ffe07ff9609108a2045204530387c1ccc0e7a073f83a1d1d1e074a43a601d390ea00ca6056316155b0ac510b4433d83a8433d830ac25226ac13dc05ec039b239bd08d48cc75101219501a5e63ae14548e6a44d7827bc08d48cc74667219500cb40d2f035481aa0316a583942bb02bd8aec01d0a1454d83244fb01ce5b0664b340e850af7aec1582e6c1782bdc3a14634ea38cf0dc2030324202f602f585e2c85e502f482df8844f022613df607e08dc8628458302c1c2cd415eac0d416200b12046e6a1f862882002236d145487fe07ff03ffcaf7e886f021c010e408740876070f01c441c6c0e3b0390a1c941c9e872a039621cb8a81c0ca6056315f501c7ed7e30713a26bcafe2d3c4455d81139197c8660432a032b81a5e06a906a74a5c9e1b8406064842a2f578b217c017d42d75038b2391930b0ab6d465f214427f641679135605d20c2c232f90cc0ce7c432a032b81a5e06a9067303538316a547809750af72bb00389d135605ec0715261610b3c8cbe433021950195c0d2f0354833981a9c1ad54c75862d409748b86187f07fe07ff03ffca93856cc2bcf83f981fce8fea039403a580ed00f6e03e481fa00fb88fc66bd335ea892e44a9993f70ffe02ef1560913563bde1ffc0faa6bb0a269c13560ef76536558c8515218a10ffc0fff2bc123298193c065007fb839681d3c0eda07bb83e6c1fb40fee03ef21f910c708e164359037b8af0e55b5aee5523c2b1b81ff8aee8d5b1aaa907fe07ff95d6c1fee0e5a074f03b681eee0f9b07ed03fb80fbc87e46bb283bed13575dc20ffc57611f5d3b5402362236997cc98eb434ca34d9195c065a033481966aad558dc0ffc57602bae8fae92b34cbfa91e0f0dcab6356d20ffc55b58e7f0fff2ba483edc1f760fbf039101d100ec40f6607c315d311734556607ff88c287d343ffc997e234b1f4d0a2a456315c28ae44896e04d7866acabd4573f665fd717ab9d35cf0997e1f520a8005deadd30a2a6b9421778ae52871c075d83d7c838a852204fb01e6915ee55f9059da161894fe220426074ca56db14cbf039001ec40ec007c126564e73a65f95c2cae308efa44d59521895e00976425d32f44795d5c4d08dc88fa047d959d4743559c81ddc0714075503bac1dec55736656cca1ab390efe85cd15c09ae080efe44d581749ecb55598abd21f621454d6d444b7026bc33560a2a6b6f21500add256ea438e01cf81d760f5f20e2a148813ec04f903cd21e9515ee55f9059da1619a1053295a64c28a91c9c0749206b227d809f205e502f603cf91e1e89aa7a8b56d71dcda1f890fa898d351d6a26a8cd9c1ed10f62befd4acd19ab2b68b5b3477b55b3dad9a3baead9a4ca1a877556531d704014237228a90ffc0ffe07ff82aa8ad4c84120413021dc0878047e047f01c890e508e57072d2397c08f455b9065315ac40e2889ab25f32174ab00428a9135e34452b5522e680bbc4cbf0e41062845eb018e150a4dd5e145487fe07ff03ffcad240fb703ee23eec0fbc8fbf03a201d881ecc0f8602b00329840fa8af707ff958e07d3411b9145487fe07ff156e4ace288fa047d83a591d360e9e43a903298acfa0e86665fa28a9173405d21dcda26bc735c1500acea8b9a2b3b839ad13575802145489afacb70a2a6b2e039ad13572f9a145487fe07ff1594d1ebe0f8f03e4a1f301f3687d00653159690a80565d0777226acac0054862ad8017b0783c28a9135f2f4e15eed326145487c16b2a226bc9ae64cc16db11934997f0a2a43ff03ff8ac7e8ebb076701da11dae0eda476f83298ac8a56412b200eaa82a002bdcaae689abaa3f4dad0ec1517b0ec107fe2ae4358d41fee0f7707ed158deaca5559a65fc1ff815ef55a208dc8a2a431423298ac2c8b0702c2831bc1fae0fdf047b9587d7d7005ec0787b58801dec89af02ef1035983973576a2523c9e0fa8ccbf451522e68326c89af08e43035917d53576abe087ba03df157d0ac0807b168bd828a91dd689af265fa2e6831a6c1c54697a27d80ca855cc0f3505401f7e957fcaa3f50eeaa3a63ae145489af02ef0f88d0a441cbc43792379d1abe06b206f5d554857b81ec59ae6517b1dd70b3e43143577117fe06002af0d5e7aaf1215000bbd577aabc48af72aab350f50d641bba997e1f62173455dd42a009d39ecb555983ec428a9ab28d2386ae49572c7e54d5ca457b81f590ba418d3477d234bd13ec065403d0a331ced442e6815ef55f2ab3428aa145487fe07ff03f981fce8fea07b701fa0ab74d5bb44d381490135f52360bf52e0a1ffd295e0ffc0ffe055f02afc7f3c13503cb555510d6406be64555260167d0400446da1ff81ffc0fff0d7fa6bd8195c0660034701578113e8450421f021f80814844511d706285850a35fd0d68070c211109a704d7826b81e568efa6894878aaac5a1350135619ab03ff01e591ffc55730f294442970507fe07ff155f5163c0fe607f3b291d1734549d451523ff80bbc10406a710ef78cd5d57ba65f87d687ff1549112dc55716ab99291d173405dea93b0a2a46534c9983ff03ff81fced54c1e1b95544aaac86b22aaa03eb9aa9c98d34697a1a651a6c8654065701968198e0669032c8236908d88400446da1164116cf9da0d7c30a1a49706b10370847429bb42cf91734526003ff132fc7d7411b91454862843ff029180a480525064f01940a46406384384a38591abe06b20364036fc0de406b1059b216240900848c2a9822e68aa12ccbf05d78fae846da1ff8512e0fae665fa634d1a5e8699432a032b8198e0669585507fe2a7603bedaa1685402a8e863ae5f34236d0ffc0ffe07ff834bd0d3286540657032f8198e0d1b033481578113e8450446d211b1090513620ffc517b1f5d046e4515218a10ffc0525064f01940997e5232031c23eb90e12870a470b214e81abe06b0035901bc81bb6070506eb82cd90b1205650240350f515cc84680c330a2a459f23ff8a97a54cd45cd153781deec3e702d8a37b90d640e162221548a851522cf9194c4c995e1b816c520800a7a05f501718a9a28a4702f64fe88d0da1ac81bae06ee38db0a2a459f218a1948e8ca61e1b8db610b628a47028e02fa834e686f245eb0357c98e25a9214548b3e42d5152c917344a474653132656db085d20523d4aa851535281194c4c996a528db61148e4cbf0d0db51110d64053a0370afd582ec932fc0f20bb4a25784bc987ff1291d0bb24cbf1f5507fe07ff03ffc10b653f507f303f9d1fd40728074b01da01edc07c903f4129683ee428a91ffc0ef765c1226b80f10d1290f29059e4653a19590cb286540657019680ce206a506ab034d8097498b5061fa1881170c3b6b0b53046c446d22118105e102a0af0e81e155548e2a8c436d85e1b87fb077fc1001475c85d105cf034bd0d308699469b28eb6a174186aa1dc2aec08924f4b628aa32b80ce28660068d01950113c8556421f014d8803411b90e0c8e0f46af81ac81af40de7059d22ced0b24665e167c8c4e45eb0be6c348aab1a360f0faf591f54111f570ce64657241084ad85a982402667a924c14ea6064bd2567f439ac1dfc0eee077581c500ef532660bf80e5e03a883b781f3e52380fcb2f49599f06540655832b80cb40cbe033b01a081a7c06790351019667c842c78167496ab4b47a30a8e93c15e27b7c2aa81576242f11d6b7b68314269cd0de48d5f037401c2417ac2f9b210f0576158b148e07e3c28a90ffc0fff042d94fd50bc00e56074d03b580f720f9707eb01fd91fde0fba465302b181454d105443301df1135e05de192102bdd910c28a910cc53b129d914f8422a653e2134114f91a22ed3e7465314f48a7874f9a0ffc4c8e145489afa7c70fff3ae10ac665fb08671c7f0b9a288ba1ff826468a2a47ff83298175605da05dd94f55158c75c25fc653d2134153d1843387d6a9e7a219c39043ffc3ae0b100059f216c522a653c31e1ba15d810ce0e3fa78552381c8d08670f630400443383ebc1f4e53ae0fb30c4f43142301c17acc2fa08dc8a2a431422c98192c4cc0090152381f9d08671d0d0540291e02bde9d5410c0085c09ef25f1040a851522cf90c5087fe07ff94af0a7148a460292032980ca00c9e07fb839681d3c0eda07bb83e6c1fb40fee03ef23bed0c708709470b2357c0d6406c806df81ac41bdc5260512f0b3e43ff03ffca59c537507fb839681db40f7707cd83f681fdc07de477daf0dc343686b2035881b84a4c05242167d0a2a47ff94cc0a6b00fb607dd83ef81f7e0721039101d881ecc0f8603bc226bc0bbc33a919498bf89321a19cf4f19013c40a3c06b206cf836981bdc0e0f3bc90400451534c751c6c0f5f07b583dec1dd689af1f7e949d909e204fc04fb013e41efe879a4218010b808148ca7432b232bd0ca80cae032c033e80d040d3a035281ab00cd20d56033e017b0316a05e503c12281c0af4c52208dc8a2a459f218a1160c0ece07c783f5c1fbe0ef6459da26bc0bbc0de748a3abc510d6405c803708a96859f34b80a62a87cc03e8016b8646abc3720a3046e451522cf90c5099ab2976a16c00bf8072e03f702d6c0c680efe44d781778314a189f46af835781af452f5144baf4544f3a06e1459d22ced0d640589036d012010922149a145484f1027e027d81ff68f464607015e98b4c28a9167cd2dc5e1b8686d0a4206b2035881b84a5a0871105af0414597ec28a910de071444d7d2588200a2cf9786e1a1b435901ac40d9406e12968224bc16bc105130590b3e482052428200a11b9145487fe07ff8209c082808aa022b023e811f60744474d83a790ea40e6b44d781779967c11b9145487fe07ff814940a440a472955a23e811f60e1e03a223a6c1d3c87520735a177997ec2cf90ffc0fff294983edc1f7607de47df81c880ec40f6607c301de13d429fe6035f247396752329303590cb50152e898646f73e3483ff14a291ebe0f8f03e603e6d0fa00eee42ef323583ff149d8a50a072c07ed526b823734a0510de08fea4b1046e4314349e1160c0b07076703bd90b3485de7a2b525e4388d254859f21ff80e380ebb03dd03ddd0f7c0eeb42ef0f830824042ea167c87fe292f03fdc1cb40eda07f703bed6142bc371e8e21770175e16c6a4b05254476b83b7c1d5485de67470e57072f81c510bbccb0e614286be4359037b83356524c477f21779e8e44101921411b90d7cf5820c708d7a458f9766851521ff80ca40ca60ff90a9754a23cdd82eb02ed82d8c1b85148e68720ffc0fff0563815843ef428a9a24489a704d7826b815ef48b20c508d7f4c1121ad00b10070c0c71059e4627b445ca42a8b4e05a7817840bc40bc70317031780e520e9703be23ead09ec07894795348610ba4ac4e9e96cf5506574f57820021679a3e484090495024ac1d6e0764076d810100b4a0754475fa13d8097086714673a19d10ca80658032d01a140d52066606a781a268fd4287cc60411b10af8077042e9062d49e8a86204230d0a7846da313da39e89fb027f027fc0e34073c07ad81ef00c540eea43d821e051e3684f61bc2011b1a3bc992d5a91040067a5b1455195c06714677819e80d400654081ea329c087c040a4223021184cfc1679189ed19f42d402fe817f60c5a072d83a7c0b420b4703bf23cb91f5e8f174200213d8a35c08da42be03fe90ba408b627a5a30f9195c06a54330019e81a0c0d46032a10be0f6c41001198e86644332a195019560cae06538333c0cf006a10677034fc0cc00d069f210400446db465108100452073521d090e6c8e6f427b0b34c46d546410f8a077a42be4f6fa8c0a1001101c0e27471fa38a90e2c84f60c2c232f90cc086540657034bc19cd0a3ea2e6078443b923c180af80f1a42e94cbf82002236d194e0ccf226c840a83432fcbc344545b80f208f1e28ac815f03cc54550a2d40eef54d73af4820021679a2b2515a427b0b34c852a42a4423622369167e0b9e045b13cb9889488bf39ff057c1dff09ef265fa634d1a5ebb7938cb040042cf2293c0a5005a403bb21f0109ec514942e9015f03e8c236d0ffc054443432343d0d108689432a032b80cb0065a0667819e00d4206600683019980ce808da44bb2116411d6888f050f8226d131c04c802be013490a3487d1464d0be79f2629ae846da3ff81ffe0ad742b4a2418587d3d48a208d10920ec90760624a510a288b142509e2c077aa09f086760ab062868858cc2520808dee435901af81c2c30a105eb041f67b6c2198735421983aa42bdca20a509c44338ebf84338fab820021679a1488409049581cc81d6e076403b483b6c100c040402d294301228e1149282082fdd648418960c38837fd0e048d5f06b3035e80d8406c606f581c241b6c50cf03b8227bc14548b3e431422b6c163c0bd62699247210c70b9fe02c30289c0b62b78c4981818600eb089f625a6bf478200a28a909f8108905eb047217e8a110e20e921230082a8a061fb92c43d09785d7e0ea889ab057b83afd0af80c4f43b8227b80ba417774338a339d0ce88654032c019680d0a06a903330353c0d1218b50310230fd8586053902a2215a046d5423909a809aa04d5942780bd81dca1e540af702002236da12850424407011d011d40e5b9ffd0400446da102011cc08e7074fcff482cf2313da07e506042d302d380c5c0e9703be2451c2292504102be01fe513de0bf75921062581bfe870246af835981af406c206f581c241b6c0a2a459f218a115b60b1e05eb047219a6486385cff0161879c005b1498181e81094a09f625a685d682604100111b6d05728292102011cc08e7074f82bde7fa4100111b6880e023a023aa8005410c0ef40eeaa0974e73682113a990eed411aa0880af72739b41089d4c877e273f0eef83bb32f4c9ce6cce12746101882002167912dc50064527814a01c740e7e07ad81f140f9407ce0403810140b4405a427e601f4513dc0af72739a1f01173405444343234391a1e86884344a195019560cae032c01968199e0cde033c01aa40cdc066006830353c0ce818b50bbba25d9187e8620680683038250d402012cc98c0450f82678b2d4183809d139da11b6cffd27f9a11d011d40729072d82bdc9e2438fe080088db42290229811cc08e7074b83a7c83ae4f120e854fea45cd015f015ee4e7343fca17487d5c19500cf0134a9eca4fcc9f930400446da1ff81ffc0fff278901e110fb29aff4d7b032b80cc00d060347035580abc18b502282227d10fc043e0475a11141236040a428d2329d09910a9615f64e73675a1feca7b782bdc09ec05ec02002236d0b3c8c4f43ff13ea113f604fe04ff81ef008e2062c03c0a3c6d8a2acf8f67a5a19c5167e049c06570195019de0d4606538132517ce043e16504607820021679189ecf7245fd02fec0b420b4707fd23cb91e2e8c3e67a5a1a95195c06540330019a419de067a068301a801a8c0ca72291c323846da313d0ffc0fff27b9227ec09fc09ff046f818a80f028f1b67a5b1455195c06714677819e80d40065405e70329c1a5e09974265210f8465a10064223099fa78901e4179b81f66189e8c5f9e6110404547037ad0dec8d5f035813b800dd215660b3c8c4f42f081788178e062e062f013d80bd8078967ab13d5d195c4f4b1e554f4d11b70f2a67a5a287c111eaa5617d60bea031422f586eae18e20cd224119e910400432b03399cfcc236d0cd20cef349d0400446da16791254092b024b01c400e640eb703b203aad0972867143392195019560ccf0677023ad10fc0506099307f044f73cab846da313d0ffc0fff214a9145511d686714339233990a0c06540655832b8194e06a9066b033b81a7e0d060c681180d0a34863a179d043460ab086f070f82fba739c10059cfc4e8a2759225b81356043427822104810de0e1f0398b39cd20ee7fb29d56cedf03b881cc01d4c04f602f603c6914548628458f02f589b54cdd527752357c9dc08a3a1850a35ed1afe86b0035a0386c0e181f8a0c7106284384838680c70cdd945bf06138887c42a462d58f5a83794dc8a75a07fb10bd80bd603ab215f009ec06286768069cd0de48d5f0384818e10b233b3e163d3afe0c50ceb50236222f89d7e1a734d0da1bc90d640d5f06eb81bb80e120638461381594573c28a96142892606bd24aec29ec116446af815400de4166a44043abe1454cea00c514eac44378387c0e62871445ddce73a75302fdd97de857c039803a9a739c28a90c50ce93077fa3aa83fd886f646f72f0dd0d6006b206230386c1c2c0bd6031c2164429c48a27192f0b3e45dd82eac0bb4077102d8b33841bd68d5f9b8d0b9a05fbb3a189d0339ce10de4e7f0e61059e45b502d9a01ec387c1d4c857c97df061a058f4e72865f219810ca80cae035483539092c313d1a0c0d56302133097737046e4515218a19cb60bf746ffa1c091abe0d6606bd01ba00e120e1a037a04180221c0bd625f7b34c90900863845138e14c64bc28a9167c862845cd1371d15360bd626e7137549bb04e4146af81bc80bd2055005dfa16710b8c0a3a1850a35ed1afe86b0035a0386c0e18591a08008c4f431421ae01af40d9e037401c241c3430a1031c219049c368432042f810d01cd40e2702052329d0cac8659432a032b80cb406a506ab034d8316a063058c4228a913ce077445130325d0c180c07187504014237228a9167ccdd945bf016a8171c05c60c27015712ed289b6022202868146c0a37051381540090092f942ce21204107e081606f32379d0bd806b0035909ed40d88094f26ee937d51c4e871666ed0718a6f683b990ee4877444f386aa41dce8a079817040047ff827b82f96a0b10657025d90cbc0660068303558113698b50417021fd0990146a1cd48e764737a27b9fa1c17a45dfc2cf90b580b5e177f0df646fba357c0d640d7a06f38c2866e45372d1abe4dc99b8d0deb080c2219e6d6c15402ce4219e6e2440619b56f0de0802846e66db2104810de0e1f023d047200e2889ab04f7017b01c56be4c1c5d0b3e66d522eac0bb44dad02d8a37ad786e8d5f9b57071107334d9ca6790a2aa6cf018a10bd20bd6031c21c250e148d5f0358037d80dd21f57177f06284318cd9a84b7135ce64cd36440bd24d7e46af835e80dd030a10fab93624d0dc17a49afccd8746af844390dd00de74fab81ac81bee2efe08dc8a2a66bf2357c1af406e802402289c216e5da614548b3e46fb02efd16bc1f57437524aed1acc0a2703871f8a8515225b8135e4cc94555133a89ad48f5f07c7ccc28237228a90c50cd5b4583831bc1c9c07490767023dc23908bea26ae2148978a42fb9f9541005167cccf02692a24bc09300734075d82068103e3b3945cd02c789a78848c02f601d59080088db44f792f8894fe046c446d222d808b2040a4475a10802d9c860571b914e20c0c04aec29ec0bee08b2215409a5805ec261dcbf386ffa1c091abe0d6606bd01bd2693435ad0d6c8d5f0359035e81bce30a10b39046e4515218a199f88500028101cf811de08f6063382c782c848bea03c7334447e4084f104fb01e697db0582214548b9a02ed040611bd68d5f036c81bc89a04185342ce213c413ec05860b0a079a85152148813de3ee0253f876a03cd428a97672901846f5a37b91abe06b2070b02fb821121642449310b18200a11b90824047e1d9ca2fb883d411b90c5084d4266ea2c1c1e3e0eaf1f7e8ece520308dee435903858844c3c7c1e4e0e2e1f7e8ece51d5e07380515240611bd68dee4a712357c0d6409260379042c51c2c059c42c41054a662133090fc4a69044d519b183da2fbf53484ece5173532fe0a10149a080088db44f792f8894fe046c446d222d808b2040a4423822fc11d68ccf5c6e219500ad006860a892c834515226bc20308dee43590385813df2fb21454cca144d782bdddcdc1de559068540055d8f8bd134e242f11d6b7ab9e1b9323d0e12870c46af81ad00de40d7f185089ed8ccf428a997ec4c6f1b6c2291c0a3809af0d0da3aa80d6406e105eb4c8282b2c26b859f218a10c7085e902fc016c598f0c73f03bcb31d4d39c3bbd98e60b3b43792357e638c2a9814ee1526167caba121750b3e431422e680bd805e905eb02fd817dc4bf3431c330bc343686b2035b01b280ddc4c59260d3307516bc105142bc4bf88200a28a9167c85910d39a1bc91abe06b8037403868988a1040080c016c53f1485c605c70289c0ab8924f25f30401459f224bc0930081a040f82d781d54905142ef010011454844c0437027bc15ec097f44fb013e40eb28eb6660c0eaf85152c285124c0d7a46bda357c0d6006f2035c81ba49844859108b9859a859f33069983a8b5e239f905188200406097ee3bbe0ef28ec720310a07050d92565316a86a946ab21950195c0cc7032b1135d25d41594163c15ca080087fe24aca62d5193406a94355235590ca80cab0657032f80cf206a2032b0226d17ce043e0c7609a697a4a854a39f877984d38135097e2db620ee4875620310eaf080c0ee686ffac47080b4109020552f650f82cbd30777226ac0af44a7f2578012e9970e8ca7432b219650ca80cae032d01a941aac0d3694b74bd6426a12f503c852eed97a48af7787305de7b9f0bee7c5f04005196a255c1a5e840a432a020b8197c69420b3c896e025d27ae1970e85b2032ca5ea10cb40b86069b05a982b922b9d085829fe0af52ee6163e15ca0c5085ec02f482f580c70864125d4b2ebc64840af7545f104046f721ac80d7c30a1057b90339f17a1e1194fe4b8f25d0240610dec86b0070dcb998627a3bbd3d709aff45bf032b842146036080088da423622c7c116c0c974306018602f50372b1e9d0a2a431422898144e0c96152c8538820303bbe080088da4236222d8108c102a1ffc07f203fa0393c0e940ecf03db01f200f920fcf239f03fad94b409ef02bd0a3b4948e8b9a25b283bdd9624859e47ff01588157e47b647d523f19167eb3fa1ffc101842ef037ad0dec8def437c23ea98e7e0d5f0358035980d6849db07e321b201bbc0ddb03760359c94f04aca259a92d144bfc100508dc8a2a4293214200900844a059510b98200210051ffc056502bf129fc11b4846c4ed4022d8117c0f3f425201055107e0a7b9503097a966718d392630ffe258f03f190af40a2a47ff0a3b4948e8b9a253f91cfc11b4846c47d521164116c08b702b1108201e7ec25e961b0ffe055f92c510af428ec2523a2e6893b60ffe25890ef7a40222e6a586c3ff895e043e7025d3134e258410010b3c8ffe02bd129fc11b4846c422c822d8116e0f3f657812bf594ee0ef744d5caf687ff0a3b00800859e47ff12ba41deec3e72258212e9095c0b860bd4040a8338a339d0ca80658069781aa41a9f296e1ffc101842ef037ad1f548d5f036881e5195be4ad053f504004237228a9091808bf0240210290a100ca7432b227390ca80cae030101a950524236d11d6902c5c6e211180c0a5b3a1ffc11d007d522bd895844ac0445f129fc23642e68953520120802ca98020aa105808384a9a2402240610bb4097e06f5a1bd91bdc8d5f035801ac80da20e06036a038581454862847ff129fc11b49da80236211641e7ec20803d532a6c139c8a3602848ec010c3018e217ac305a1ffd2a4e1354a7ea08028ffe041f810a09524ca6b888504006402240611bd686f646f7a357c0d600d6606ef0376c0dd8057e02b2929fc11b488b602052f6902ba4331d199c8654032d034bc0d5206a894b708ae94df06be46bfa1ac80d680dee038604060888520121ffc4a6725328faa87ff038590d640dee080c4a5782b10177a457c2bd811b48cc74667219500cb40d2f035481aa031a618b5740f09ef07ff1295851d9291e1ffc473147ff017781f54c7024653a19590cb286540657019680d4a0d56069b474aa4b9127ed944c48b6043383ff81f54ca3e2457c73187ff11cc508008a2a4627a3ff812dc09f6027c83cfd0f54857a0218010b808148ca7432b21950195c06a506ab108a40c60860462d30400451521679189e87fe07ff062c01f54856224fe83bdd915e89f6027c83cfd0f54857a0218010b808148ca74655219590ca80cab065701a081a74068006ab062d462d286060302030d8174e863042e08287809d484dc0a3518eb4c541a4887ff1267d8e9a0ffe24e4927c81f54857a24edc97682bc03ff893b60ef76220327ac89a65dde14548ffe0338a339d0ca80658069781aa41a9e18b50310230fd183e318003d5213e079fc28a9189e8ffe04fb013e41e7e87aa64b7b0831145c0a1e0663a33390ca8065a035481aa0470c18c214548ffe24dda174831a68ef74697a27d809f20654079fa1ea9198e0af684190a2a42cf23ff81f54857a24bb227d809f20f3f43d530831198e8cce432a019681a3c0d2f035481aa0316a49a402d4a1700c0541679768085b403080159165d520110c984442470b21ac81bdc499064c8926540af525e61ffc05d2077bb22d43ca43ffa447416791ffc057a24c022ae80ac40abf07d523f19475a242f116a8bd240a8c862042db05a987ff125e592f60ef7640b879487ff125603ca43ff81f54c8af07ff03bdd87ce44d689210a2a4292014864024313d84188cc74332a33390ca80cae032d01aa41a0c06a80c5a908a40a3485050c610b3e46dfa357c1bd605e905eb107802d8d24e028d428a91ffc48044326028ec0a4044424384a1c291c2c8d5f035801ac80d9006d1036a01be80d620d9f06f711d341ffc48af07d523ff815ec473f07e32a7e91ffc492f1f6c0f3f8341234190ca80cae069781aa41a9c062058c00c3fa48f12380921c86a946aba19500cb40cbe066381a940cd4482e446d21881919a08ae030109ce8653a1950198e06a5046d211b10c408c3f4457022f80c04060c04e72139191903b00136d04004200b238091f0098642602213c082a8416041b81029139c84460301018811a9c86a84657019682cb48cce045f846c8200a2cf9094804a52466810550b62853e05f5017310c180c3f4c0481a951a9c86a8432a032b80cb40ccf033c033d80cc00cce9079068246832341d0ca80cae032c0333c0cca0d4e0330823690c40c82e445701808139c84e4425e061784db41005167c8ffe24131210c2d8c2cf91ffc0ca7432b219650ca80cae032d01a080d4a0d56069b120980c408c3f42d8ac600094a3cfe1ffc983a1ffc48904c5803ea90ac448ac2402322a94a23110a1ffc48a153f54804622121c251c2c8d5f035901b201b7e0dee903f0400451523ff813ec04f9079fa1ea9140e0a1b0218010b808148ca7432b21950195c068290f70ffe244521588157e0faa52b30fc6851523ff890cc47cd44fb013e41e7e87aa450d817b00f108a07243d232b81a0c0d563b090400432b019940cfc068124370236908d4861c0231026fd093c102a08008458022d010298410095e0236230dc276428a91ffc064c0523111090e128e1646af81ac80d900dbf0358837b8903e0faa4c69a34bd0d308699434d234d90ca80cab0657019600cb40cbe066381a080cf206800334835580cf80659907904a60252810551e7e896705038a1fc3d542cf91ffc05ec02f481e210b62c82e42550a21109680a2b050381ea931806ac608008401446dafdc8082a883f057b11374205410051ffc288444b50281c082a84a41e7f0401459f2474020e485e902d8a25a8172f03721ffc480742d90a7e98a2a9aff4d7b019c5195c06540330033bc1a0c06a006ab034be3ebc2cf90b628af687cf0400446da28a90b3c8ffe23e6a269c135e09ae077ba1e510f1089ee04330a6b95ed01aff4d7b01748195c45154330033bc0cf40d060350035181aac06714c5a81950194e0d2f23eba2cfc093842f80205210f81136888f0475a14180a3484ce0993059e4627b148c0b52c7c94256028ac141c460742f8863087ff0a3b40f2885e98f690400628aa6bfd35ec06714657019500cc00cef068301a801aac45230653862d40814851a42230287dc0fc3ffa3a4c29ae31f41001167c862847ff017940bd80bd603c431d38312c475d07d5227bc8f021ae9077ba61c44cd69072562f8995c0b62bf49031c237ad0dec8def5f062357c0d600d6602bb037fc1b1c06d4036802fdd191c1ae24657019580cca046c446d222f875ec0401420aa12d9094804da13bd2e33059f23ff80b62b75706f5a1be11abe06b406ff8359c17eec51802f803f19089247314200299ad20e4849a0255010c0085c040a4653a32a90ca80cab033b019e4134c8a2b050f8133110fc40b2167c8ffe23aa016c56eae0deb46af837fc8a311d021ffc0b7e2113907101dee843484bb0ffe02b102afc8e803eaa0af0c6220ac40abf07d523f19086805d202cf28eb47e7216a61f8c88674d210a2a47ff018680ca246ff442d8a3b01ffc260d47ff015881774472a04330ef7838321c211abe0d6606af01b894a24100114548b3e431423ff8135e04fc0c38862580bd204c2562f812a84cae05b146f5a357c1bfe0e0603831146017ee8430021703f1917ac05f00205218e10f288caa46470112419560624433c8305d134c985e050d87aa8200210c810be102a1ffc46b845cd02ee83fd88bbb07d521bd91bdc8ef7435801ac813560e1b070b11b8d1ffc04f6236f83f191454862845eb02fb80c708614051302c9c64bc3ff80f5484f2236bc44087ff02aec475a23c24657019800cd21c9053f5059e459f8256c097486714339233990ca80cab06570329c199e0cff0677034fc0cc00d0607ff01e511ffc0a1b14fd210010b3cc5232303a10290b840446027621190b2d428a91ffc45fb4278814640a2c461044b7026bc8c320faa631da2ae8157e0fc651d6890bc8c88463644e781679167c8ffe04f503cfd8cdc05b145bf030ac0968468e0b530449044fa32f9197e865406558329c19bc0cee0259119d0b3cc10010b3c8ffe02f602fbc0f10c53d1208232b8196e467d42bb1182d8a88854105b5014d9d3d410054874a40503832fdc81abe0d5e037c8fd3420ac10010b3cac0a6305a14d816d49d1608028a2a431423ff81bd686f646f721be11abe06b0035901ad00d9006d4070b0359c30bc879442248227d197c865406538197019bc068a068b81a586522464845f30966817ac3f72031c21858082a8a267ca138c04557229ac0a6c12ca0b3c8ffe02d9016a514d607944224817c88a50227e30e2189602f483ff88c6a09e60f55463245bf1089e2a3c1005167c8ffe02d8add5c1bd686f646af81ac01bfe06d4037f02fdd8a303f3802f803f190bec8794455d818507180be5002550fdc820ac3ff80ac418710c4b0474013cc09ea03d52617879fc3ff809ec3bde1454c2270a4d05340ae9040042a2a15190a6c909a08008ca7033c063b42054100111b6965a4475a111810fc040a449b84cc851523ff88b6a0faa42b1117510a4204fa04fb813f00f548f3f477ba26ac1ffc05ec02f481e21126c45e445bf01e5112ad0e02167c8ffe1bab816c51bd6879446af8286c12ac0dff025c22fdd8a30067142f8090847e3428a91ffc45be077ba26ac8b8489ae03ca21e218b7e8401459f22df887ce857621c5a2e3c0b9109e28b7ec3e742bb422ca26b44b0851522cf9135e18710c4b017a458be05b1457d3e0c87ff0a3b01ffc457f077bb163c8b4645411babc5a68ed421999840c865805cf0256d0ffc3ff88a5445431f8d0a2a47ff01484135c079443c42b34c5fb8429507e322afc8b248576225822e780958451f8a2b0b3e629b90ba83040638851522cf91ffc0b7e02d511605135c079443c42bf70852a0fc6455f9145e1cc43ff853a5097614548ffe04d7813f08a8418960c389150c1f8cc56e45f502fdd0e0286b20707908c50aed15b66eaf14aa0800840147ff02fa817ee914906ffa357c0d7006f9053d030a87e9a05cc420aa12a80968041603ca21ea91436455002052329d0ca80cc7046d211b108b30822088c046202362331d2cf886540246019b031a850ce0bca05ec05eb40899601059e855dc53e87ff02ae8157e0fc64ed345388653a19590ca80cae065f29c782bcbac5831423ff81bd68dee46af81ac80e0c0e16031323139184e06384304bf30859f2454628c432f90ca8068a068b8ca445574236d189e87fe07ffc4ef8338a33990ca80cae0653819700cc11392311418a28a0445132225224dc4bb416790ce2867246732195019560cae0653819e01a5e06a1065b019801a0c241002d4a12721f5c1001475c85420697a1a610d328d3651d68195019560cae032d032f80d04067903510196487d8114221742cfa126e043e044da223c11d68506026621325179c863a0267051a82003137808148538022310d9cb2d4236d087c089b444782369115e23ae123423ae08b4236a1ffc0540226929fa8256079487ff01e5114548b3e431423ff8535c04ac07f5a1944898204b8449b03cfd0bd20bd604fbc49983ff03ff81ffe0671467321950195c0ccf033c019800d1c1ac344478287c113e89a642f9055e851523ff888800faa6248214900a4209ae03ca21e21535c0feb45dd449d83ff019c41a7404b8425d212705d342cf90c5085e905eb016c51bd68dee46af81ac80e0c0e16031c22be9a57c2cf90c508ffe02f2817b00bd20bd603c4216c51bd68dee46af81ac81bfe0706070b111080c708641222282fdd0be00beb064701e511f8ca9ae022483fad0b3c8c4f62320226d197c8cbf432a032ac1a5e06a90677016a50c60849c050704cc82002236d087c087e222ba1950194e0ccf033c0102911d68957050f89a6851521ff81ffc0671069d11129174c849c025c225580f5484fa057d0626820026c1109748d3644abc29687ff02ee8540e3fae1454c2d30c510ffe2217a9fa82002333d0cd2c2d1432a032b80ce2069911d705f2d084812ea475a0abb11d70a725174410010b3c8ffe220c21270126e05a94697a1a610d328d3651d68195019560cae032d032f80d0406790351019640814c2f80f290ffe21fe825d9475c8d2f434c21a651a6ca3ad032a032ac195c065a065f01a080cf206a20334819640f288400446db0be033fa840a4283010f9ca2c16790ce2867246732195019560cae06538333c0cf00d2f0350832d80cc00d0602d4a72421f5c10fa191c100111b68ffe2180079482002236d0b3c8b3e4627a3ff816fc05aa21cc22e680ba80baa07f5a3ea9873c439f4d7fa84287c980cae066d033ac19de0d0606ab01310316a0c3f431030ec412ec8671433a282c50ca8065a064381910194e0d2f0344814690b52850605b5816d811d689965e6d815110a8c889a02052211c247410010b3c849c049b816a51a5e8d36432a019680ce20686032c812e90814842402a221598159ef36a1ffca7ea0b3c86694d652e371195c0b6e35970ffe214390d190a8029fa47ff01e5114548ffe14d703fad0ca20afa02cf21ff886cc4380424e016a51a5e86540338834e8174c12ea080087fe07ff03ffc86b404b84338a33990ca80cae0653819700cf00660034706b0d143e088f044da227d134c843e02af22aac081488bf084b0a2a47ff012a812ac07aa4615813e80c4c870646af81be414ee17320800859e4667a19a50ca80cae065f019c40cec0656034c825d9097085a945b30255c0814843e1e6da266c44dc3ff81f5485ec03c430af408008a2a42cf23ff885d843034292014840f28c2951f2603fad8644849c049b816a51a5e8698434ca34d9475a06540655832b80cb40cbe0341019e40d440659217c040a87ff10c4c12ec84b84cfea12a812ac0a0703d523cfd1856243a42e621c191abe1be60b3c86714339233990ca80cab06570329c0cf00d2f0350832d80cc00d06120810c082d4d0a3612ec100111b6c2f80205210f814bc041a444da223c08b823ae189e87fe04ab86001088c0a1f044da2699133e898f05f3a190828d428a9167c862847ff01728858c0feb4328908d10a42062643ca21c191abe070905eb018e10c8242b502cf23ff88584849c02d4a8eb61624327c0c9c18e20b3c8ccf4334a1950195c0671034301a640b52a3ae166a097687ff0bda014f43f1a18364b96189e897651d7267f583c61a6614548ffe2147226b80f288788566990a5615241679189e867143392195019560d2f0354834dc0b52a3ae03182127014b60c0f02f305b88d468976846d211b1080088db42cf222d808b21c650475a16a5475c08bf024e073fc4bb4629c2054333d0cd286540657019c40d3223ae3609422b451523ff80ca20feb42f6108fc3c442cf91ffc05f405f502e3c1f8cc27d07d5308f1475a8eba0a8042610515309890ca309a60c4c870643842357c1acc0d5e06eb037680dc4294842a4a15940a62041544270574831422f580c70870946af838180e0d097e1ffca6ca1ffc0afa536536810c4d04f80f550ffe2115908c084680feb42e9108f017ee8dff46af81c244d200fc645eb018a10c70864102f60313d1ffc07884d7fa32b81a0c0d560c5a818c1141c051a450d423e9f2607948593830b9b6ec3ff817d40fc643ca28eb4157604491622a3c2851523ff8844508b21854189a1ffc04f104f703fad17acd21e0aec0bd6843b0c9a03070c3f8515228180a3c0a3f661523ae097509f7027d03cfd0f54c2063b510ffe027b1085d17d40fc657ee29fa831422fdd1bfe8d5f06eb037680df20709031c2190483eb07fe11b4846c422c0116808c0046220590cc74333219500cb00d2f067388eb9e3d43ff81fd6a69002e9082c4185c0fc64bbba29e8095417321ffc0c2620f78db75164e2ccf1f8d062847ff032580f2885ec03c42b34c5fb8046c47e3222f814f4fd22195c0a0e06ab06308314236fd0dc28d5f035901c240e0260ba10cc389e10cc1df20aec0afb0753213d876a8235a08dc8a2a43142c9080c70badf0a4d2fdc0fc50bea05fba37fd1abe06b8037411649f928f7f823722cf90c508ffe04b71045511fe09fa0280814081c6c0e7a03ae03d781ed60f6e43dc83dec11de08f61f7e81e098240419442e482e5812d40bf748a4837fd0e028d5f0359035780d700e0f20ce81ec523a1039e832a07b4455d88eb4485e260b07bfa15f031342c78a19c10050898417605fba45241bfe870146af81ac81abc0d7a037c81ad80d94107202612fdc80f62886e5fa6a10980850417b082c22c782ae42aec475a242f1305830a87bfc10010b3c8b3e42f802fa80b900b8f03da21e390892414203d8a2aec475a05a960ada1b211abe0da7027701e9582b28a1b049f8e30112bc240e081504c0424d0100111b68c4f52100227d197c8cbf432a032ac194e0ccf03450345c196c0cee194882ab9155e85360205210f814bc408e0835044c2093841c9098484c05fb9035790d628d5f0359035bc0d740d87036881b641b9c0e06038301b94110c04a94c29a2a78825206262aff059902a4055483642365d1abe06b406af0371823a1045a10b6086703d8b03e112d4053c02612365d0d680dc6057b8a968237218a11ffc4089457f02c18160e0584039283a3c0eca0f6a03e301fa11fac0fde047b83c3d135440da442d8454d81f0896a026121b290d640de7057b859a8200a2cf981ce04c2436421b291b2e8d5f035901ad01abc070106e30105517ee853102e4054a8200a2cf90b920b9705fba37fd0e028d5f0359035780dc204154298854aa06a81f5181ac8afb7bc53f250fe30b3e42a0103210d6406bc036501bb8818684b405cb02e5c12d4046915d70de703808166917ee8bea815f04014226013010984bf72024d102e0082a886e46af2357c6b5c1005107e04280213102b02292114702ae016690fc4a69002be07f182002236d0b3c8c4f42f802fa80fc48f27455d81124475a2420044fa16a5197c8cbf432a032ac194e0ccf03450345c196c0cee02052ca44087c0a5e020d22abd099888af0507023ad163418c208028a2a47ff0b5b066321896162f8fdc47ff68a1a051d1003c098084c25fb90126810b60415441f810a0807a406f203023a381f9e87e97c5f040042cf23ff812560ecf475fa3aad615e09aa05fba17c017d40eae476322aedc6043ff880b6074207d523eadf17c100111b68ffe202021148114c074a439b2c2bc13540bf742f802fa81cde8745455d811247180889f465f219810ca80cae066f01994096489e608d50ffe2019b00c03db4100111b68438021d038a91354185844cb232fd195633ba1ffc403003e4402382cf2313d7c5eb0af02f102f18178e0c5605fbab5d417d40f2a55b68fc7851523ff80fe407f403c4226a87ebe3fc147f5a12300a2434875fcda1ea90aec0bea04f303f193b4c37cd11b5046e459f218a14cae04b402e482e58172e096a1fb5218e117ee8476064b037fd1abe0d7706eb0376808d2fd2214548ffe02932c9080fe407f4072781d281d9e07b603e403f3c0f108faa44d50219c0802846e459f218a11ffc3f94423b0243c121c04881fe0a995c096805c905cb025a80c708bf75b6ea10551bfe87004380a357c0d6006b206cf0371c0da40dcf07038383c136c0b2707e322a784d20055447f5a10780c4889c6182f0401431423ff8089804c25fb9021b90850084e1fd503fad4d200fc645f502fdd22920dff5fa9a357c0df2070902e62323c31c42cf90c50bf9b42fa02fa8171e06384385238590d6006b206ed81bc41bae0b2b7e91062845fba37fd1abe06f90384890482e64100108028ffe1fbd013010984bf72024d01055107e3f7f07e322aec0f288449044fa32f90ca80ca70205222d8972411b917d40bf748a48fdd08eb411b9167c85c905cb02fdd6dba8dff448f3f608ab40401831421b651b6c8d5f06b301c240e0460ba08dc8a2a459f218a14cae05c9031c22fdd144e0dff4fb08480831423ff812d404c2534803f1917d40bf748a4847591bfe8c962d4b0ffe04b5013094d200fc645f511d68200a25a80b988428098537577e71056515d704015f95841588eb051a82614174812ac17774338a339d41628654032c0307df96c213820ac15e17a4c2cf90c5085e905eb016c50c708deb432537a78ed40f3f832a019600d520d4f424b04a669173f2544fd03da80f70fc860892134a7e408f7b07ef01fe07b9ef8be7c6685400cd5811b90c50bebb4280014040a040ebb07af03d7c1ed608ef047b0319c7dfa3efc42bb0fc247e0a0eeb44f7beec85bf0a12c7e080eeb44f73dbd851521ed117d40bf74b2121c090b30ed0a09a81e3a7d9689ef057b09a400f68bef11f79a2fa868aa2fde7dd83dbd1dd70b2f1ede83bad2c848bea1f7081e69181c1da84663a33390ca8065a069781aa40d50e34e0bd20b3e42d8a37ad1abe06ba036883818182cfb36140e0c0e0ed42e370198e86644332a195019560cae0653a73d8abfa12904e3c28a9167c8526436ca36d91abe0d6606f581c0817ee85e902d8a2df817d40578142587b49f17a3e3c7d6e84d41e4f09ef7d6b0bea22c90400446da11b914548b3e431422bd877368afe058302c1c0b0a0ece03e3011e011ee0c66134801f890bd80f0f4793af9301dec91c845f50bc51147e05e902d8a37ad0dec86f846af81ac00d680d6f036401b440db80dce070301ae40dd20d671f3a03cf9140e3e6a4c5aa1aa51aac8d57432a032b80cb40cc7032b019a811b4846c422d01160081488bf11d7040142260f9c1102c620e08028415425202619182c0837139d0401446da11307ca28816020b0225838ca055a4c69814d07cae8cae0334834180a348a1f1bbc2c2a822c88da83328343c1a9c08da42a2215a031041130c41c100512ce04c2442704f082e906bd835fe8cae0330033bc0cf40d0606ab062d411b68c4f4df7830fd0c4098c045158287c0a2008eb4b2d218c110fc04ce456b05be0b633e2d03ea01f580f623b9b42bb36d89f14a2bf81ed607ea7b9f3e23426a026a81e5616080cd8bdcf84f78f8791d760ece076bbdcf9f0d23d7c1f1e07cc7b9f3de15ee9011b90c50bde94280014040a0407ba063382bdc7bd60bf742f4be0586f5a1be11abe06b40364036fc1acea25e08008b3e42bd0f665195c065603328236908d888ae045b822d8117c079a42052f68d08c406b003d2a1b240da806e004ef2a25d171e18b21acf0dff5e8987018237218a133563dcf458302c1c15ee3d150b353dce1ee90f76c7bb819ab7b9f3dc61ded046e4314214000a0205020633865511dd685767b7b0f5e03e303e5815eedb6214548a3a051f82bdc33563d9b5ece8f70d0bd80f0f4d748f278237218a16db085020633815e8080088db5daa0236908d888ae045b01164116e08be03cd2f68d0d6006d402f601e0935ec1c650475a63ac08c008bf03d2a102913bc860c2f510b3e43690381c138c84e445bd8c1687af01f1992143bac1decc90a0bd807824d71078e851522cf90c5087fe05af816c017fc0bff0300818d818dc0e5f03a903de80fdc0b5605ad83fdd0fb0bcfd1eb6228fc0a4430a146bd2357c1b0e06d10383017b00c480ffb44f78f5cd15eef47208028efe5e7283d1909c889c7441d894f82372f4b109e23d5e07fda2bec188e87064707a357c0d640d7a06f38f3a459d4100111b68a2a42bd0f5341dfcbb54046d211b1116c0459045b83d1909f007ac42300118880e428a912dc09f6027c83d190bd8078c42f28281c0af408b7060702369198e86644332a1999199c86540655832b80cb0065a0667833d80d520cfb06ad034180d3c06a80c5a8c50428d42bdc08dcbd0d42f60be301dfcbd15059d22ced0b123d1c0240212447a1c86d95e8986da86bd21af91abe06b20364036fc0d62a25e0de48de746af81ac81abc06ca0370a8979e738a2a8237228a91ff6af860cd7a5a3d0e0c8e0f46af81ac81af406da06f38149916768491332f046e45152291c0a4209af04d703bf91e5e878c54d703fed15f6168f431221c191c1e8d5f0359035e81bce0b3b42c4a72f8293228197e8c17940bd8078c4503ac978523b2428515218a1192cde260a6016c635d21e12087c265a0b3cbccc1e48262d5193406a946ab282c40ca80cae04bb21a400d32232e0ad3040042cf2313d0c0a0c0e0603816a51a5e8699469b21950195c065a065f0336c0ce20682034801a941aac0659025d225d9316a06305e41230fd0c880402021081469094284c8113708db45152313d0ffc0ffe07ff82bf815fe058002c0816080e48072603a403dac1f9e87e903f501fb11fb607ee0238011c818ae0fb6465302b19e3b416790c4086a543532353d0ca80cab032c034bc0d220ce702d4a15a516de25da0800bc7e0205220bc2b5410010b3c841905b798aa82cf2329c1a5e3b6c0b53059e5dfc218080c0a0c0e03cf2f0580b5298eb1e31a256c097486714673a19500cb016e14333022d846d41001784e865403310345c1a4c3c331e29012e912ec84ae080322338116c041902362b2d82b5410010ffc0ffe07ff8339919ce86744657019600cb406600347019980d12046c446d223390ad0042004238227d0a88055e42ac217c87934db6120808dee4819a1ac80d7cc2860b3c8c1e056f223180adc900645c3822d8097488da4673a1960333410010b3c8cc70338811b111b484ba445b02e18170e04ae0205232a919560cc60693815b84674100114548d2f469b219500cb40cc703388196408d888da4457022d8081488460231012e9097087a945cd06945093404f8057b8db61148e0a3e0d0da27390d64369a1ffe3beb42e8063ad0ba40d2f432a0331c0d080690046d215a5116c297e779c07a95df2a307c12b6382076b73b691dadaef750ca80cc70338811b109d212ea0b3c8ca70697816a576d886724673a32ac0cb00691033302b5908d888b60231100684e78eeec772209764338a19c919ce86540655819601a8e069103330353c15ac846c5dada22d85b5c184a0b3cbbb2432a03498775a8c1e02b72ed6d170ee0820b3c86710352812e9170ced6e0800859e4331019e077343b5b431022e180b840a2e025d2339d0cb00666023622339084009a61e4d3b396db10d4f4354219600cb40ce70667012e908d884ae119d059e5dbf0ee140b528b6f02b4a1a410d22865406558351c0d4cedfe1a5e8698432a032ac0d4a06a403093b5b82cf2eddc0b528d2f56d6a1950116c4df60b3c8b6f049d815a50d208691432a032ac200c86640463046c9daf040082cf22d9d6a1410010b3c86a546a7a19500cb00ca706978339c0b5298eb025d225d912b48ca20c3c8c3e4c7418eb87ff03ffc08b208b659450cc746672b27d0ca8065a069781aa40d5018eb0c5ab1858663a19990ca806580653834bc19ce18eb6ef90d6606db052682cf230fd16ce187a0800859e4527814a9ccec2cf917ac37711cd9216b816bc0b7e02d50b5b0312c39e31cfa8ebcc0e4007b007d383ebc764c84d40f212c900777aec750be80bf748a3837fd1abe0d7a73fd0400459f218a10c70870943852995c1abe06b006ff81b5017ee85ec05c781e110f20857c03eca27bc35c48cae032b0199408d888da445f0ebf87600372c1e9d0a2a427c84f082002100514548a3702612130108380415441f822d8205415f03ecc236d189e86285d6ea13f813fe0e3707b3a2aec71503ade46ffa1c091abe0d6606bd01c240de8063842fa39fe864b39fa9c558bf796ba8eb650e4c0e5e6ef308db4627ac9087598858002c103f6c0fc28abb02be01fc15b5e3798113f3abc43f2a2aec758e057c1ff509ef0ed3011b111b48400446dadf35116c091a045f888c420541005167c86285d3fa13c40a2c3a86031c21c250e14a65706af81ac01bfe0e06038301b5017ee85f005c78ea551576269016728af91098484c0420e01055107e057c03cc22798089238c0444fa12c9197c865419bd09ef0200a3f3959ca062443bca305d098484c044f30107009c207a8420aa21384efc17d017eeba7e1d40813d83bcc2aec09ecaf920af8e9de1454896e1857a28d9613c1029087c08b608350a2a459f218a1740c06384384a1c291c2c8e17532b8357c0d6006b206b301b640db80dce06ff81b601bb60dd7037302fdd0bd80a9e05c78172074a00fce43cc22aec3b4c23ad12178debd0aca3a304ed4027d87a3c167974888abb116a89080475a242f0c5a816a531a6054642db0620851521e190f2485651d0881de5746084f904fb01ea11e768a1b0503876a1198e8665432a032b80d520d063b0904014237228a9098484c0563f8126808380526420aa2998107e084e0575a165809220554428a221e8139e3a164297022d8083488da565a8cb68200210292d6a8ca74447908c82e906bfd421422020657023691aac08b60c5a87194630a30fe0be80bf746ffa1c091abe0d6606bd01bd008dc8a2a55d0a2c7c144e4ad20974897644ab824dc205411b914548628570882fa817ee8dff43812357c1acc0d7a038481bd00c708591088701201144eae820800846e4515216790c508a4f0294014a80e3c0f5b03e28201c0f80b2421ce122fa817ee8dff43812357c1acc0d7a0374037ac0e1206f4031c216440b38910e02402289c216cde1a11b68fff07c3a2aec150c868646872343d0ca80cab06570333c1976069103300e679693c10010b3c86285cb8a2938149e0528029501c781d7c0f5b03e281f38100e07c05bab86258648406385ccda135078f41f4559743cda11b68fff169a22cf917d605911bc622fdd6ee6860c06ffa1c091abe0d6606af01b180dd00deb070d01bd00b62859c5cba815f0080287d142b8018605974055c43d3211281e3c84b6020aa4fe80eec85d23573397304f787d1830a027983d341005167c86285c5aa295814ae052c052d038f80f5c0f8e07cf8206c082007c15c61061d40c708709438521c311abe06b0035a035ac1b9c06f206ff81ae40dd20ddb06bf82fdd0bd830a102f803c1d1354057c03e92cea80f888f1f44f7b9448c3b08eb82002236d08dc8a2a42260e470163c086e02ce244380ab48586024021110123e13030246059582cb4b81f0575a3cdd11b4846c465703bb90c1809f6022c822d80cac0699034e0130911d6840a4c69812a82f8288470b89059e5c84212300b24055a422205969703e0cae034c8353831a6390b0bfb0e3490b528a2e594717b843080257cbfec236d08dc8c4f4226022580900855a424081624162e0554443d0e3ac11d686684334a19a971b88cab065701968180e06ae034c8355c0c60b1840c5a814403234287c111e089b465f219810ca80cae0336019e01a5e1aff02472269931a604662f710ccf4334a19a90ca80cae032d01a940d320d570c699e358246016480ab4844404d3259690cf0867946570195019560656065d032f80cd01a4d113738bb1c5f87c48224a8c082be01f494d2084d41e3f0beb02c882fdd0ab28dff46af86e8846da313d0c50b899427f027fc1d7407b05bab8e2a431c417c071363c6e714e84d41e370b3e42f4816c51bd68d5f06ff82fdd0be00beb07b3a3c6d15760449145f84d28200a28a9167c862842be0e19c30ea06384384a1c296eae8d5f03580126009320766076f01d810ee28d6b036a060950bd809ab04f7017480bca07564d7b06bfd1d5e8cae0df78198019d60cef033d034181aac18b5061fa183031808a1a05158286c32b00eb643aca13e0277411b91454b85245f58164417ee8dff43812357c1acc0d7a037401bd020c0110e1850812010b388a271bc32154085bcde98704c0e47076383f3964842d7504f78100514548b3e4314261c4163e377342460289c0bd805e903c3216c51bd686f646f7a357c0d600d6606ff81ae41b0c0ddb037602fdd0aca0c8e03c92e0a1117c08cf023621055082cdde20802844c6ff937f903b001c800fb2b24216bab81d91000d4f8d7fa32b8b2d427bc08028a2a459f218a108980b1f1bb9a1230144e05ec02f481e110b628deb437b237bd1abe06b006b3037fc0d720d8606ed81bb017ee8565064701e41089216560236222f809248aeb442b0897855d8dfd11dbc07715bbd26908c4b0dfc11cbc28535c27324216ba88eb4485e37b64c388df244d201da60200a28a9167c844c058f8ddcd09180a271be68236911ac84f104f3027a8117c0f5a47a3a17a430bc85b1437b21ac00d720d8602492109844bc100111b688b6022cb7be87fd227bc3b4c08da42002236d163e3773445b01164091808eb4667a19a50ca80cae065f019582ffe102a0b3cb7af45a383fe90efc89ee02e92cfe9bd583bfd475c2f4959af18d317a48151959e8af9232722fde11b68c4f42c0016081fb60fa743f821f8515762daf1bcc0227d135405ec1e1d059e465f219810ca80cae068b834bc1a1e05564c698151914d65eaa145485911bc32289dbb9cb33d173cbd2617d605916dbb0cc74333219500cb00ca706978339c475c0976519684ba826a0eaf97098e4782002331d2cac865402231ed8859f2538885d4100508dc862844138105008f80e7b03a001d200ea2040c040f023b808f20e86598c862586e0e37555bab818e117d60746439c213504d20b7ce167cafd31c2d04004515218a117ee8dff43812357c1acc06b806bd01b180dd00709070d036d80de8063843208dca909e20522051b815f01d4e8b1f064ba16710c180586056d818601cee9303039d227d81cd685d2164f84bb411b4846c445b011882054dc806e448598153b815f01d4ea69008b9074685152db64293428a90c508a3a064b028980b388738425b039dd0b0c04d40226021b813cc04c20735a25580af80ea742e905ddd15b620b149818307cd5cc2cf90c50844c05bf016a86dce36e805fba37fd0e028d5f035901ae00dd007090707818e16dd42ba1464b019200c480738444b03a9d09a8284b03a3229e82ae428a9146eaf766dc8b7ce0af80ea75b70a2fa80e70a8290e8d0bf7438021ac01c0e305a17ee99392ed3093a12ed04b40a2932f1145534c905eb028a96bf284f102910673d0d6406b6037081bb81bdc070407078d9fd0a8036901b59a26ac6d6e36bf1a72a3af80ecc0ede6d450b3e45af0dae46d488726072f36af838f01d01b51c38dc1cf60eba1b51afbb873581c501d5436a35e2d0401459f21130135636a245af016a86d48881702070da11ac94da286d18a8be167c86285a72a38980e6805ac1517a17b03518875643792357c0e120638464703abd535c36810ee30401459f2295814ae1526167cb5980c5104014237210501154045613fc34cd9b40a10d80b942a5a145489f76bff04014237228a96cce36594413810501cf6074003a401d4411dc04790735a3a19613a09ab1b2d841614d201da60753a27dc3b501cea080284120413038dc0e3c0726072f01c510e4099b544d58d96954ecd0fa5fb8391e545eaf9b02f8017b00bd2361e1b2781f000f600fa76c3708db4627ad9010b00058203e281de90fc289ab055d83c9908920aaf43462d88868d410010b3cb6304527014a00a520ebe07c3a1dd95e2c8abb04d583c7908921044506a0d17846da313d6c3684fe04ff83ba91ece89ab055d83c6d089204d2433ca19e919560cae034c08eb91e1418a11dbc0f9f67290a2a5aff0d8400ec007844777abc5913542c8903eca27ddb00c18a16c103394475523b1d0eac877144d5af688515227dc6c022f16475523b1d6bf41d5a167c8b8f060b8c47877721f050f888f0744d5afdc8200a2cf96bc48a4e052b0295c1c7c074103d703e381f3e0eee59d4826ac0a9207c15af3acee5850ca8bd5f3605ec03e22bf70783c1005167cb5a6424c012641c4c0734075d03af80ecc0ede040d0207c1d54b3a904d58d6f00ec0b5ca1517abe6c0bd80ec757ee075683142c2851af48d7f46af81ad01bfe070c05fba18e117d631e50763a9a403b8c18a1089805401ad4ac2851af48d7f46af81ad01ad606f206ff81c30086c0bf7431c22a5d154c06490b35101617ec817b03ab42cf90c50b3191a912d21c6afa85401ac08d62c339e86b203708d648545e85c802fa015250c708aa60f228709871b81c780e4c0e5e038a21cc56b0664e264848e37038f01c981cbc07144398a66d5135609ee55ab04014237222a808acd1f60c50b54c031c21c250e188d5f035a01b640de40dff06bf82fdd0bd80bea13da8d5686ac68e7b03a001d200ea20e6b4753a3a191cdcaf680e8d046e45152d544333c8b3a42488149955ec0a0655a50e37038f01c981cbc07144398a1c811c56af681c8f0a2a44930249c6484b4eb20b10a2a42fa02fdd1bfe870246af835981af40e1a037a0d4c836ac892604938c909336a8e37038f01c981cbc07144398ab8440e4089aa17b410588237228a91cf6074003a401d4411dc04790735a3a9d1d0c89ab13480d47d20b08a3a54ed0b3e5a728bf4da82c10011cf6074003a401d441cd68ea74743226ac13dc05d2057b09a400e8c859105f58325d0c182c9f0bd4011b111b488b602052186008c439de14548b3e431421af80e020e160ce7a2fdd0bd8063844930249c17d605e9082c29ed40b62b4ae1a758c2851cf6074003a401d441d4ea6901d0d0e37038f01c981cbc0731534807208200a2cf90c50844c1a66a1ac80d7c0de7038083858339e8bf7431c219240bd2059a42d8a2a981bd68d5f06df81525152e842869992fd2167d0436440b81031850c100508dc896e1a1ea209c082804540455022ac08ac0e7b03a001d200ea2040c040f011e4312c0b3e5a3903a1917ac347d1a450d2a1695c42ea184e189a0c508deb46f72357c0d6431e5535b0a2a459f218a10bd205b146f5a1bd91bdc8d5f035801ac81b0e06d106ff838181b1c06d4070b0673d17ee85ec060b018e114740a3f06470139013bc04a9025b04c0851522cf90a44bf520c50b47f031c21c251c2c8d5f0359037fcd16c17d0184cd16e0c50b475031c217d017ee8dff46af837693fc41c290d600ddb4ff105401a3703a9d54eed16614548b3e43142113009f80bd6198c821b8130c84c253f80995c0c70b1e546af837ac0b6285f405cb02fdd37b6189a4d2007465a2282f59a2941c091acc06f43f7b0a2a4314211305be433191a1f218e110dc05220384a13091abe0dff68870beb02c891c8831422fdd17d605e9132b863897ea0b3e8200a28a967de84f10291013f009f209f60c8282f58339e86b2035b01b841bae06ee1a0a21048104c0e37038f01c981cbc0731438ca38bd324a858602bd03038116e1303446d21840198e8cce432a019680d5206a80c5a861e9517abe6c0bd833fd19ff218a11d740766076f041a90eac877142a006a31135406f246af81c240c708c8e03248cd74757cce5031441005167c8a4e052b0295c0f5c0f8e07cf81f490f888f0742a4826a84d201f0608028b3e59d18ce79149c0a56052b829681c7c07ae07c703e7c1036041005ab816b817ac329319d4815240f828a2a431421130677230a10ce7aa8bd0d642f9b02f601ad80d8a06ee070781f111e0e886e04d5026190984a6900254abe910fa486490627218e109c407094ccf2357c2ee206d90a4d062846bd235fd1abe06b406ff81c3017ee85ec031c22fac1e0eb1e503e2226a84d201f4a1b7e86e146af81ac81af430a1339f0401459f224bc1c4c3293305906284c4b0ce2017ac19cf43590375c0ddc0dee19c9b29793de2f16859f238dc0e3c0726072f0a1050aca057a02f4816c5661ea11208028a2a459f218a1124e0a3a051f8c909336a8e37038f01c981cbc081702070131813540bd6198c8ccd40bd2335702d8a37ad0dec8dee46f7a357c0d6006b206b3037fc1bb60e16037602fdd0c708c8e03248c7941c5c873144f786b890aca0cae02bd019943d8c2b9e167c862856ba01301666c0bf742fa02e3c1c5c86384384a1c291c2c8d5f035801ac80d740d870368838180da80d9f0d16812a50e6289ef0d71255fd195c057a04db219943d8c13c2591c18a2167c844c02a0021b80984b327570881724172c0e4745fba9a400e029a340e630b3e48a882cf90c508bf742f4816c54cae0deb431c2357c17d631e517090e47859f218a11ad686b646af81ac81bd6070903808623831c42df854ec0e475425a26a8cdac28d97824216c65fa8a4e038f01d001d7c3242197f8c88410ce1f0210ce0af70f81040142372cb0d104e0414022a022a81156045602060625865decbba140c0a3660a708675bdb0a2a459f218a1659e8a3f02910219810ce0e6b4743226190984b2d402f6017a417ac05b1532b8c7500c708deb4254a357c0da20e0618f29196859f22e5c0b920a9658410bf7859f22f58339e86b2037081bb81bdc0867074322a5d0a6027f80b63040158bd8ca8109e232ae420902098312c0b3e4433027bc13cc09ea038a21cc50e328e2f4261217a4487484b44f913293194f0caa9652ac90a545e886704330ca95635e3aaa167caf1659108172409843bbe64e2b29d4433b23583142ca3465263295192102f585e2ca7bc545f31af04330eaa83642c470c82c236d189e8fff02c1054c8200a104817ac0867051522cf90c50872042f48c9d90d640701070b0673d17ee86384291017d00b62857a06f5a1cc51abec796167c86e106f702a5914ee16c610ce32351936238dc0e4cc9a664d08eba03b302199914c236d0b3c86284c4b0c90464840bd61517abc59644205ec05bf017d00f600faf07d383bbd0f0885e513da818e13490999e4653a19590cb2848c032a032b80cb406760334834d811d685a94283021f809381332644628aa11b68a2a4627a25b8633a322944fd813f813fe07b0589221489910c1005167c8a56071f01f05152e8dbf4370a357c0d640d7a18509a1b85152c86c0e280eaa0777ac885147e0522620f0bd60ce7abc590d642d6c0370a94485152c735124c0927051d028fc0a443211471306204c2ec11b9312c09864261212686414310609010400459f2313d0c508e5e0cdaa2f580bd204300217026a84cae040a431c2329d1954865643208195019560cae033b01a081a7406a50352033ac1aac063045070c7840e62b1e546af837ac0b6285c95743062846ff81c184c182fde316a051a42cf21ff8180e0620430f22b6c0b800ba7430922d9814366896167c8d8743622357c0d600deb038026508200a28a9167c99cf4c8281ac80d6206c50370837b8635e31b6440b81c810bd20a9642d8a2e5c098484c144fb066d5098c12a6080084300217010290cb2865a069b31ab8200a2cf9125e049809830a2a42cf2bc59314c0b7e0f19013091f5e04fc04fb016a50fb2879c43033169851521c980ecc0f8e03bd23e9d312c187118c7a1488339eaf16435901b84f19428a9167c98f1562f817a4147e30920b6318b00c5a85ea10c40859e4627a301c0c0ac5f20b3c8c4f571c01810485a16a6145485761898213c45ac0896e04fb013f0620a086718b7a2bdc3d84c5b415ee1e7262d68af71f5f314946070100111b6859e4627a1ff81ffc0fff0218010b8116e040a4653a19590ca80cae067d01a401a540d3a035283558316a061e431021700174e85b405b502b69137e8c7702428b0f857b87d9828d2313d62828c070607018c1143c1e6611b6859e4627a1ff80c3c862042e001910174e863045b5018f16144851a42870136409bc1e6611b68c4f5884227ec09fc09ff071b83ae80f5c1896189202198775426190984849a025502f5862348dff5887a357c1af4c28617ee85ec02f8017940f0289aa0265219d91e368654033c04d0851522cf91bfeb0af46af828d85e08c2f2620ac40e6142b092613b0867057b8fa7987f8c30115ee08670ec10401459f2295814ae0e3e07cf82f5861880bf742f28c3b961428d7a44338357c0f828dbf0a9530e245030c3051454862846dfa1b851abe06b2038481b68348c18e208008c4f43142219c0860042e03e0a102915f6054a4653a19590fa48dbf4370a1950195c0d5f035901ab01aac070906f3862d40c7086410324818c10b388c07617b0701435901b840a94bf8e312c0867617518540c6105860c790deb182a05b1984082cf915ee072018490c27461423055426122f5831328a2a4314237fd0e048d5f06b301c241b6c063842932289c0c940c9621310b0e11d7046e451522498124e1202167c862846bd235fd1abe06b406ff81c3017ee85e905eb18b38515218a11bd68dee46af81ac80db20dff070b02fdd17ac06384325019240a4c892629c518f30e030a2a4503028fc146c2f04170a02f5808028b3e43142c17017ee85ec02f4816c51bd686f646f72357c0d6006b206d581bc81b0c0e16031c2192429c4910e028622bdc60aa84c244c32610d0854085709250b3e46ffa357c1bd605b1457b8c15010cc3bbe4fe0261a08008401423723ffc104e04140455011581cf6074443a403a681d36075103a901030103c1896153b8c08d10b608660433810c0085c0e6b474321029130c8afb0653a195909340ea7432a032b813de06760341019a419d60d560c5a8146911b685ec02f28655873742cf90c508af707432c03817ee8c7f02f4816c50dec8dee435801ac80dbc0ddb070b018e117d606490647029fc575c2cf908980dff4380a1c091abe06b206b3037ac0e120e1a035b01bd00b62affc0735a9fc010dc261a09ec2df34515218a14d200746456d82c780b388586032004c0c0c70873a45f58283c192e8e6e4306018603d82ac9f073ba1180236435983714219c3e0c3ffc1f6c0fbe03b101ec81f0cbe26157623ad11d729cb8d5801dc513dc1a87354d05300a9319cf4359037b885d43ffc5f762fc017e38bf15158c0ac707db03ef85e903e9a0bf807ee5f6b0fff17df03ed81f760fbe3ad90f8e07cfafb5978b21fa80ff0be6a1ffe07ae03d921ee01ef40ac65e2d0401459f23ffc5f348a57052d03e190f9807d0056302f58339eaa2f435901bb85f362f9d031422ce90de48d5f0384818e1191c15ca0c50864938d31a720c510fff17be0be59158ca922167c862847ff8be2917fe0c6b07dfabcad5f0c85ec03c62a6b8797cbe1c1ffe0fbb3ad919ab5e2d046e47fda66bd2d1e87064707a357c0d640d7a06f3a73182a00bd21158c19ab178b2bcad5ede2f4057b381f99157623ad11d72f6985cf0bd955ece07e6455d88eb453969b9213dc76ba5e9e0578335f2f4903f32bd3c335e89ee02f601e311e5e9ae74d7b012b0195c04ba466b833bc1a0c0d560338a62d40ca8051a465398d083832383d1abe06b206bd0379d78d42aed218c3ffc1f760fbf0eb62a97915740560153007da859f218a1158c19ab178b22ffc5e56af2f431321c191c1e8d5f0359035e81bce2f1a166787e687fda17b00f18af2a1e5f2a301dfd1a5304f706b5542140cae0683035585abc98b50697a14690ca80a1f033885969133c5dde08dc8b3b459d2245958dc2cf9206642ea08dc8b3e431423ff81ffe0b06058383b381f1e07e847eb83f7c1f6e8ac602ce24540379411b9167c862847ff03ffc16b40b5b02d702d7816fc05aa176422bf8160c0b0702c201c941c9c0e8f03a481d941ed407c603f423f581fbc0fb74563016710de48de7437a2357c0d640d6606af037680d94070205fba17b017d40b8f02e4017241e4ea7b50787a1f890ae4aece442d8219809843bda0af807f1534801f51535c107259070ffe07ff8abf90aec2e2d03f901fd01c9e072803a503a581d9e07b603e403f3c0fb8a8ed07ff0b8e817ac2e50575882be87d54150008dc8a2a42cf218a11ffc2e78455d02afc1f8c9da611d6890bc185405a956678296c1dee8a86429a014d85d168d5f06bd01be40e120e1a031c217d0192e859402e6212010968050803d523cfd13cc76a20800840147ff011301ad606c8070301c180c488c174271026190980884f0437210580f28840a4224a23187ff0a298312c2e6b077ba30a80c48ae6056678357c1f8c8dff05f50bf7859f230a80c48ae6046af837fc1c0c0bf7460ba172409c4130208dc8a2a4314235e80e120e1a031c217d0192e8bf742ca01c01090086b002840381c60bc18a11ffc0feb572229a401f8c8bea055f82fdd1bfe8d5f0384a9dc87ff03ea90ac4189616b60b17c1dee8ffe03ca2a6b94fd43ff84c1cb8d231a618b50303027ac310462581ffc0866043383bdd1f54987158bf0b3e431423ffc5c12886f070f81c481c6e071e039121c981cac0e5e05630625817ac2e110723aa14c5c2a885b043301c515ae4130a5c260af70e41057c13480731831422fa817ee8dff46af81ba00e12107d20c10fff16f1a11441c3c0e67073d81d000e888748074d01d44158c1896153b8b7b017ac2ded4314215f01d4ea69016b1874682be0ea7831421d1917d40bf7542691c8857b8e86859f218a110b608660735a13094cae05c905eb2d7087ff8b6910e480e8e03b201f140fd20fdb07db22b18312c0bd616b60b75109a83c9a15ee0fa74433810010802859e56db81f8515762db14657019581a1e069902d4ab6e00ef4ad7402602130908380415441f8102914bc054642be0634c3f8413d96db4b58c31442aec5b628cae034c88eb917441980113e84491e4d08c6200d04004697a34d90ca8065a06638196408d888c608150b3e431423ffc5afe0fba07df01c841d0e076103d901f085b0a07da45f50158017ee8dff43812357c1acc0d7a06e381ba00e120e1a037a015385642063842c8842c864bc3ffc3c52207e47ff8219c4d208816158c189615cf82f585aca896e16ba0130910b62c8642f627b5859f218a14cae05c9031c22fdd1bfe8d5f5743062846af21ac51abe06b206ff83858c17418a15ac48bea57b92d605aa908660eed08660433ac8382cf2313d31d618b502d4a1881187e851a4603019103184b32559902c86569fa1c680e780eb707ad81ef01ece8abb16a3815f07bf427b80ba422e84657019816a0c2db84bb4227d08923c6e080088db42cf23ffc5a448a4f0294014a81c740e7e040383e1d15760a864343234391a1e86540655832b8199e0cbb03488198039200450443fa1208090815aa5a3e2d1242be2cb482002203c1d3e0745455d8b4600af83a9a13dc05ec039b239bd35aa8449588b05ec1672a27b80ba42cf2167f01f940f0c87924d6aa32b81a0c0d560c5a81469143e05100b2d282c4133c12ea0b3c8c4f455d88eb4485e0546567a22fe817f622d5187d059e519729748200216791254092b076323aad09708671467321950195c0ccf03301c9082002167959ae892a049583b191d5c8abb0224813d8113e97890971059e455dabd882be03fe8599e3f3a16de1512198ea202432a034bd1d741679157623ad1217816a5475c985e598c84d404d58ee6964322bdd64b4255c087c040a4803219650ca8065a0338834d831d66c12181c08b7056ba23690d228cab0cc9040042cf210181cb60730427b06161197c8660432a032b81a5e06a906a7016a531d618b503028620852f82c3c2b4c255c2054331d199c8654032d034bc0d5206a80c75a125849b1dbf83e003ebc1d7e07b0071f81d080af82c890fb30dff46af81c240c7085f4574305ec03c82a6b83c24b14859068bd659050af71ddf06284c388af710802846e451522cf90c5085f405c7817200b9206384260213090e12870a470b21c3108380d5f035801ac80d68041546c38376c1bae0d7f0427017b00aca04a94575a1421397c1005167ca66b48392474012d405c905cb8105517ee841e0380a63cc2a5410010b3cac444527814a00eecac28078f23e1d1576044905432343d2f10227e080088db42cf2b09d12560496038801cc81d6e075447572b0a01d8c8abb02248227d197c8660432a032b8199e067803328267d0a2c0a1f046d21164475caf48314418a15802871a039e01ef01dd48f1b560f0af487b3c10010b3c8abb02248227d197c8660560521950195c05360653834bc1a1e040a42d4a15f014bc0f7e4c69854682cf232f90cc086540657034bc1a1e05a955e98a8695e6a2aec57c8987105eb0100508dc8a2a459f218a157ba85f402e4818e1098084c24384a1c290e18841c06af81ac00d68041546c3836181afe042604272bad83bf039a81c4e23ad1217815f04c163bfe0c508bf746ffa357c0e12ae8a475a242f12ff229a80b5285b40a8b0bea05fba451c1bfe8d5f57992bc857510d7a03848ac84574018e20802846e451522cf90c508bea02fa017240ef284c04261261c40838041542130213817ac06384384a1c290e188d5f035801ad01b0e0d8606bf817b00952850802402164024942fdd1bfe8d5f038482f580c508638458fa56b82c8a56b82cf2313d0c5085a605a702d3c0bc205e205e302f1c18bc0729074b83158569a077c4c388ad7d10b611d007d5a3ca909a82b6d07e3a2fa817ee914708a4837fd0e00870146af81ac00d640d7a036301be40e120e1a036201ad85642063842c8861382ed295660b220a43c26042aec1ffc0449044fa32f90ca80678068b81a5809a48aae4557a287c14d42c6e080284c244c3212a812d404b4024d010551e548f5644a301350143607894268213290cf086540ced09ab04330ad0415ee3eae080088db422481345113684d244ab8287cc3042cf90c50ab1607e3a2fa817ee8dff43812357c1acc0d7a037401c241c3406f41590818e15634059103fca61382ed289ee02e903d590b94055c422203ca912ac04ba4d4704d18237228a90c508640050b816710b2412020c50863842c883098bb4c2aec485e2b1202be07f98200227b80ba4054542a3229a80a6c052e020528b543b4c178746552236908d88cab02b401a90187c84e90c25062847ff8a8b555ec2af1472b03a6854b83eea0c508fff039301d2054b83eda0b3c8fff1569221bc1c3e0712071b81c780e448e5e05630a2b817ac2a760398a391d55a889ab04f70219855ac8abb02e908eb452e885a9424e19b58c9c26ba471741c5150fc9cba55222acd4733839ec0ea2aa36167caac6442d8219854bcaa2f42e4aa478200216791ffe2a9344d58aabd1254092b024b01d85158c2a2f545702f5854ec05f003b823b191d5c89ee022481345351c12e20c508fff15550aa3554b83efa11b68c4f47ff813f813fe07b243de02b18545ea8ae05eb0a9d80be00f7e47b3a17b01e3689ee03c0a112435ce84d24657067a83142a97152f418a11ffe0740152e07c28200a11b91ffe2a521535a114411540456070f01d11158c28ae05eb0673d1d4e86b203770a9d80e8ca7f8074329a4109a81ce20c508bea05fba37fd0e048d5f06b301c240de8063842c88b3a87ff8a9740e420e870eb62a9311574056003ed2a979135623ad11d7252287ffaa31831422b18545e8bd64f790f4e43c8238fc0e8407d943c2213c8d74c2cf910b62a3c151ca172410cca91e1ffe07210743875b1158e3e9a1ffe2a3145630686d312c06b2026101ac40dc2294804338eef8433039ad50509cba1ffe2a2f039083a1c3ad88ac707d3210d00ef0a7e74e5d0ac6080b0bf787ff03ffc0fe407f4072781ca00e940e96076781ed80f900fcf03ee2a6b04e5c0ffe077ba26ac53ac8dff4380a357c0d640d5e038481b841c1e29da07f5a27b85416885b021a0a5207d54a8180bd80ffe03c426ba43ca416791ffc05d214fe22fa81f8c8abb11d68a5d1538c16a61ffc29f902f60788851521679189e87fe07ff03ffc35fe9af61085032b819d60cef068301a801aac1dae0c5a83f190a34a9dd431c814240c608f3f43220656118768b6b179d0628431c230b932c418a1189c8626431f241287ff02198536ca9c0455d02afc1f8ca3ad11d7017b00f1084f611e1232b80cc0066939210a2a47ff012701274078845078f3f82cf23ff852dc85ec05fba1e2117d4049c07e328eb42d4c3ff81f5485621457017b01fd6878843ca227b8d74c385831c43ff809342940077ba26ac10cc0ffe14b18a5b915740562055f83ea91f8ca3ad11d70a5d01fd6a97b14c6a28a9167c862842fa02e3c0c708626450b014241c1c9928129d046e4515218a10bd80c7f031c230980c4c870647072357c0d600d7a0bb4a1b10129c850802ca04808384a357c1b0e07060627213880bd8253a13dc23c244bb232b80ce29cfd48210ffe1457017b017ee8feb42f281e2117d409ee0edfa76b87e3410050c508ffe06ffa1c010e028d5f035801ac81abc0deb038481b100dc20e0f13ea83fad13dc2947420e0a5201f5485d2057b025d9416286412111056252890a2a42542283c4a7c1005152e8a9642989e28859f23ff851da2895148203fad52600faa42b1061c4312c289748e8013090dc285c931f5054007ff0a49c52568abf52510ffe05fba2fa84d203f1a1bfe87004380a357c0d6006b2037401be40e1206c4035b01b28167c862847ff09a401f8c8abf05f50a43d172c0bd60bb4a2c9c31c41005145486284226013092bf0841c0437210a00b988c8f51c30b3e47ff0a2dd15740562055f83ea91f8ca8c642d50901451da0c2a031321c191abe0d5e06f581be40e1227d55475a64a070743ff809a81e5208028a2a43142a36c0984841c020aa10a051bc85f4031c228580a1212a60c5085cc463fa8b8820021005167c862847ff025a80b920b96020aa1e51082c0449063f8227d2ed28cbe458b819503ada8ca7029b040a859f2a2f90e0c8d5f06f582de82d8c26994abe227e167c86284627218990c7c0b7b4a110c270c710b3e53f80a2b80b628deb46f72357c0d640e16513b0b3e43142a298189c8626431f02e3c184c9fca0c5087064707a357c0d640709038082fdd18fe60b60c508dff038302fdd0c4c8c7f2f8511d013c81072842d83ff84c1c0b3e47ff061c4312c04c2443383ea94f208dbf4370a357c0d640deb0380989987ff012d00f54879444f38286c28d4100508dc8b3e431423ffc505027e74437821dc08780e1f0389038dc0e3c07224393039581cbc0e5f040b81038158c189605eb0673d4fe006b2035b0375c0ddc0dee0707815940b62a8415422a216c0984a65702e4818e1228e6d5a0af0a12e09a838ba0c508bea05fba4524156e8dff42c896a582cf28eb4485e0abb02d4a634d30bca0dc0e408e2e426a283f8398a6854d16c27bc0af4283a0236222f93fc41995195c1ae2336b0b3e42260150010dc04c2532b81724172e27d508a482ad81c5c87314723a13513484100508dc8b3e431423ffc089804510455011581c3c0e67073d81d000e888748074d01d440ea4040c040f02b18312c0bd60ce7a1ac80d6c06e10377037b81c1e27ef13f8016c54ff00e864437013094cae05c9031c29f54228e07384753a2ce909a8059113480746859f218a114ee0574461702e3c0c70993a17ef0b7a167d0b3e442d8219c09848e86454ba2a590b7c6c161ffe27c607db03ee81f7c0fbf039083a1c0ec207b203e1075b1158e056007d321f693c5208674f9b0b3e4314231390c4c863e05bd818e1184c16c6167c8fff134801f8116f4943e0b629eb40e0d0b3e431422b1817ac27b3080b040cc0bd20bf742d8a17d00c7087094ccf2357c0de40590167504d404d50780859f218a10bf80bff0300018040e5c075003b703de81f3c07ee07f782d6c0c6827a1442d89e7534149d504e9c278603ec2627d1abe0d5e06bd037ec314a04c253c821b850d640de7038089e2c5fbc1005152c8a97442d014c420ac11b916748b3b448b0690c240411b90bd8274346af835781af406c606d3837684ee404c24365236590d640d6606f381c2016748b3b53ab19af8200a11b94eb20415420b012901e8c89ea13b12245816768de743590383c335e8af64db9046e4286212010dac86b006f3038381674a692335f0401442b821682ba424584d241202080284bc020e09ce00fb0a74d426a0f2f8200a9d0d1abe0d5e06ed01055109c04280ae9040a421f04cc837901c18167499af534802c783f341aa419ac0cee068306340ec2411b923a091ce06af2357c0de40b3a459da24580b20120208dc8b3e431423ff81ffe268142fe02ff817fe060103970397c0ea0075203b703de81f3c07ee07f782d6c0c640fea47dfa2b184d1a270403ec29c1523a0886b06af2357c0d7406d106d581bc8167685ec048b0143111741396314a261a0802846e4226015004d4aa6b502602213c4de08d5f06b581b441b5606f2059da17b0122c050c4272a20dc437410051abc06c606d38371c082a8416041b020dc107426e344d5017b03c649b200fcca6c907fda27bc15ec05ec03c621001096c8f2f44ef222f808d88cc74332a1950195c0ca7035483418081498b5022301469143e595a163c5a3e08dc8aaa055d890bc475a0a9e130583fed335e968f47072383d0d6006b203690373c09ca0554448b19198200a11b90d9286ca435801ac81aec06d2036b0379c167685ec048b0143109ca88371175046e44c321b210d948d9646af81ac81acc0d7a06f381c2016748b3b42f6066bd122c078c4240226a80b2407e6455d890bc475a982e10b6098643652365d0d6406b406f38371816768aa6054b8219c3ec43ff81ffe258d130401fc80fe80e4f039401d281d2c0ecf03db01f201f9e07dc43c4226a84cd60faa530902f580bd299a60ac418714c150b3e431423ff84c9e0fc6455f862580980a657031c22fac17ee8dff46af837ac0b628b9605939769859f21c251c2c8d5f0359037fc1bdc189717ef0b3e431423ff81576242f11d6898594c7406384384a38591abe06b2036401c181bdc260b0260216c51fd68b960c4d0b3e431423ff84c5c85f40647016c51bd6a60b06af83fad0e0c189a0800840147ff0982c1fd6a40502602213c184e062643832357c1abc1769420aa2c5c082c079442248227d3ada8cbe429b1cfe852d854687ff026194b40260b1fd70ffe042d82619312c856204338faa864706268c69a5198c4b047404c343ffc4be08722456306414339e8bd6026021ac81bdc97ee485e0abb05350a86859f218a10bd205b142e482fdd228e0dff459d2357c0e1278ce0802846e459f29731158c19050ce7a13010d6418a646d3037b80e080e0f022a022ac11dc0bd60c4ca18a11bfe870043812357c0d600d66038481b580de80638428622ce9191e04e54313017a460b43ffc1f6c0fba07df01c841d0e074403b081ec80f841d6c43c2a2ae8158e056004d503e994b701f6a3b4c09ea3b51062847ff831fc10ce23ad12912634c0fc09d2e46af835780e1206384eb781904113e8cbe432a0329c0cb8069612d0013014b34261a167c8d965202a359816ee0708189d04004200a3ff80954084f020aa1058081485360212a75b5118c08bf16370a2a459f23ffc142c050a12b5216a84ada85ec07db03ee81f7c0721039103a1c0e88076103d901f083ad88791455d02b1c0ac004d407d321f6910ce23ad12912634c4a1e1f821ffc0fff4acf0c2e2ed30ffe07ff895940bd81f72475a634e1ffe255d52ad872282248227d09a28cbe432a0678856d89569158c73da167c862847ff83ed81f740fbe039083a1c0e88076103d901f083ad88aba0563815801f4c87da52972357c1af40deb0384841710b6286384246016c80c82059e47ff03ffc0f2284d402248219c475a089f42d4a32f914d606540eb6a1a5858dc1b200e0c0986442d83ffc0f2284d4129127698475a24b90c6987e0851523ffc49c4851e051f828d8485e24f603f02167913de0af6121aa8b544840054642db1e35870b21ac8358c2cf90c50a5070627218990c7c0c2a06139887859f218a10e0c8e0f46af81ac81af40deb0384838681bce24e802d8a18e1185405f4058f8c9783142938d0e0c8e0f46af81ac81af4070906f3893a00c708b1f061382fbcbb4c28a90c508640050b86f8059bc769925cc28a91ffe2438526da13c409f823f70ef10b3e47ff876984840243b03bc292e50e0c870846af835981abc0d7a06f5836583d4224a604c32130916f404004200a2cf91ffe05b1425a025a81e9e841544f301058482e05790b22840a859f218a11ffe0c4e4313230a80c2c0c2707a7a2798495005b146f721ac81c2c063843049da987ff81828ed4c2cf91af406c60366036781bd606f903848921c0b62a4964613892510c4c8d9646b307088314217a031c4100514548b3e4613818991c1e86b2036d01499144c0b7a02602213c25b411b914548b3e431423ffc16fc05aa0615090140c4c8e0e4707a1ac00d6406ce0369037e80db40de7029322868488a245d04db091950c620b1f051382cdd098a105c424502f7d4274266a0c508fff031c276a50c1204e44457015e446d4100514548c4f431423ffc139e04b40513013010f228638420e018e4482e0415431829041107e0a7e05f3032b80b988670025924258200a3ffc13cc0f4f425a0130108380415453f02fbc2e6413d91fbc189918566c3a1ffe07e052160167915ec23ad02d4a29ac0a8a86864ed20d0f860d0630916a89080316a09ef0302815e03104297820543ffc36aa8791465f21124f0741aa51aac8d57432a032b80cb40cbe032b019a8c33c3ffc194e8654065f075b844fc309831c41418475c19800cd2619e194e8caa432a032ac197c0cdf044fa5ffc089212c6167c86284364236591abe0d6606f581c240e1005b1431323139184c0c7a0c7108db47ff825b847488576103ea2ae8158e056007d321f69475a23ae11e1232b80cc0066902282227d30ce9c9002240329d195e88eb432a01960120e0482043d8121019b60671067d01a180d20067c068f812e912eca3c942cf22cfc14d6095b11d884a182cf216a516dc0b6f0543a29a80ac815b20800859e432b033981a1e04ba44bb28ed80b5297cb45b781090543c100114d604ae0543a106420542a1d09b20ace137d1d390b3d0d2f434ca34d90ca80cae032d032f80cd2065930cf0a2a47ff88d240fc0a30f450301478147c0a3f11cc22e684616695614548fff11a583e99470a8aba02b001f6945aa22e84ed7032b80f0a8d5611722283c316a0f3a43020620859f218a11ffe207d50ff088c80fb4a36b05fba2fa817d60c7f031c238590d640dee02d8a17a80f0a9af60d7fa32b819de0d0606ab08d80ec2418a11bfe870250d72357c1acc059106bd01c240de820930c7108db459f2313d0c508fff05f502fac0f228510050f818c111d68639031c238590d640dee02d8a17940bd4192b0f0b0ac7057ba07d87ff88c9c46880fa645dd231382cf23ffc46288aba02b001f6945d08cae0330019a430ce8ca7432ca19500cb406710343034d812ec854542a3229ac16de16a60800859e42560255c0b52893b0815059e47ff82e68462685d105cf016a51a5e8699469b21950195c065a065f019a40cb2186703ed215800af881f61ffe0fa6456382becf4f4186846108b9a0c9921748158e0af73d3d08db47ff88b4445a68aba0563815801f4c87da4ed708b5445d08cae0330019a41aac22e442282227d30ce98b502240329d0c4088eb432a030180c08087b066d819c4094225da1a1e05454535814d8be5c236d189e86600334834181aac0450444fa62d40c608448061fa191011d689070a3506a54ed20d4e903ea8aa11524236d14548c4f47ff826b84568879143c2a23780a0c087e0d7b06bfd37de0cae0330033bc0cf40d0606ab05969316a0c3f4310263010a2004ce0318231d84cbc236d14548fff04d701e450f0a9bef0d7b06bfd11d68cae050fa08487ff82c780fb4a23240fd0fff103f228a9167c862847ff815004460223203ed28a59444a8a3710d8a0ce8515218a144be1ea1112aa28dc450e8d5f06e381ba00e120e1a02a7018e117d6418a167c862847ff81b441bfe0bf745f502fac0bca0791431c238590d640d9f06f7016c516f40b7702f501e1535ec1aff4df788808195c08da4330033ac19de067a068303558115c18b50edd030fd0c408f3a4c60226e8cac435e90d7c8d7f46af81ac80d680dff06f701c3040382fde14548b3e431423ffc44828d5f036c837fc0a4c8bf7450d02fa80c94063843c8a38590d640dee02d8a17a9044c11b914548628435c0371c0dd0070902a7018e117d60bf7455ba1c091acc0db6418320e0080120d4194f2228111687a8511541af90d640dee401b0628463f059c83792357c1bd6803614548b3e47ff8881d147405980f50a35ed0d7c8d7e46bfa1ac00d640d66035a01ba41c360dee037301c30208010180ff6015381f4c877843f0226ac3f781f580fb50fff10ff015f03f04593508c211b2198e9bed0ccd0658067384ba846da28a9189e862847ff8186842d28a06051b085fc4316219703bc28711439a0fa650ce81f690b220592031c21c310d680d7f082e212040a14050803c2a3ce935ec1aff449b023ad195c09764675833bc1a0c0d560673a62d40cb0051a46a78144432b08620463b063082ec841011bd68dee46af81ac80df806be070b218a823723ffc437c0fa64820286d46f5c11b90c508fff02a0086740fb4a1b1031c21c251abe0ddf0379086002ce42cf917d621a83d850700438121ac01acc06f0037a2184859f22e380b8c0c97470da1c390d600d66037201ba80a9c156614548fff0ed7076980f0a8a0f3b53101842ed037ad1bdc8d5f03590377c0de406fc035f038584314861218fe18a214548628431c22c9820b8850a17bf046e4314216710c800916162d0a2a431423ffc135409ab03c2a1de1142c050a080c237ad1bdc8d5f03590377c0de406be070b041710c708b26058b059c87ff8789408dc8a2a431423ffc42480778480c217780bb40deb437b237b91f4c8d5f035801ac81ade06c006cd81b440db206f2037e01ae40dd206be06cd01b941c2c052642a7084e40c708c960513819280b389164026284171091407da45efa26693b4c04a23b53046e431423ffc08980bd7063d031f80b388491082e22c780fb49da6046d276a0115c0f3a448ba27390948221e316a30fe167c8c4f47ff825b84204863905eb816e40f0a9af60d7fa32b80cc0067a068303558316a06305081a15003d708b7e1085030fd0c8818c00f23059e4352a353d0ca8065806978339cd68c3ffd03f43ffc40fc8540107221658163c040042cf218a11ffe07da4ed302c7c0b200638446d211b10e12870c445b0357c0d6817874360035fc108c105c420528289170c5ea208008fff106901f6915761da6046d211b108b208b60bc3a2118081490224653a11200ca80cbe113f0bee059f218a14188063843852385d0d600d66037481b980a9c05b90fab9eb8859f21904417e7b0a0a4c849022c90a2a459f22df80b8c20b10bbba82d40a4c976946af86d9851523ffc144c1ec51e9f059e4627a19c519ce8654032c034bc0d520d4f02d4a62d40c608c060c41062046ab18b5820023ffc0fb48abb0ed30236908d888ae045b0245d2f0e887a0423011412f105f2e1454862847ff828580c800a1703c2a167120b885923db907854d7b06bfd37de0cae0330019e81a0c0d560c5a8630061fc2bdc7d343ffc3d6685401031a13c440ea9fe6027b0778859f23ffc3fe81d6c4f50a35e913de09e604f50357c0fc08f4f479d237fc0e0c06264d8722e3c5fbc28a91ffe1ff10ffa080150a441ea146bd235ed0d7c8d7f46af81ac00d6406b4036401bc81bfe0706036f0376c1bdc070c05fba17c0403407e0457b080700ef09e25059f28104405e16c60c508fff0daaa2fa80be80cbe43c8a1f690c708654055d8112418fc068a068b816690a980b17155f0401459f218a11ffe05aa02f402de80c70898642602192417d60c8e042781f6914fe1da60236222f8575426ac0ba480663a742cfa167c862847ff82bd8401a063845f5817d00fb485b14ed7017a83c2c2cf91ffe063905eb817a00f0a85b145bf1bfe851522cf91ffe1d6c4ce7a14780d6406b106cf836980dc20dee0707877910b541e0c0f1387da85152291c0a4275b21ffe0b9a0f9107f983fd21de2167c85d802ea05b187ff87d003fac1f821454901844d7837ad1bdc8d5f035901b640de406be070b07a8416748b3b4cc887a8c293428a90c508fff04b7026ac3f688a3a0f50a35e91af68d7f46af81ac00d6806f2070d81c303f7807da4fdf818e10b220beb3f150628463f02c782cd418a11ffe1dae03c2a7ed817ae18e2163e0bee3f150a2a431423ffc3ea81f6203ed22aec3b4c1dae0ef481e153f0c8a36050b014283f428590058f8647082e43ff81ffe0b3a4379266a11abe064106bd0386820b8848c0fc5217c00f228449044fa32f90ca8068a068b81a580a980b1b155f0b3e464ba16e40b8c7ae21454862847ff87dcc167486f246f52357c0d68070906db8149917ae0638451301e451e9e844904ab178b858f82f5c167c8628431c21c291c2c86b003590376c1bae056502bc016e43d708b8e02e31ec7858f1f6086af8d7a859f22ce90de48d5f06e381ba01bd6054e0935a2cf90b8a0b8e0ab30a2a47ff826b80bf207854ed706bfd0fb48cae058f02ce90de48d5f035c0371c0dd0054e055ba45910888695a167c8fff05dd817600ba8077842d8a26ac1bd68dee46af81ac80de406be070b07a8416748b3b458b87b100fb48abb03c8a1124113e9d6d4330229ac0a6c0cae2f970a2a459f23ffc0a440a370f8381f81177605d802ea027dc0ef085b1479d226ac1bd68dee46af81ac80de406be070b02ce916769ec403ed27698ed4428a91ffe061a0f7781de1203084f904fb037ad1bdc8f4f479d22bd81abe06b2037901af81c2c0b3a459da2c5c0b0c1ec40ec187da859f23ffc12dc09ab0f61a1714171c05c60f6d82ce90de48d5f06e381ba02ed2854e05eb815640f0a9dae0fb50fff0f6b82c783ed4329c205418a11ffe1da60ed701e1517ae0b1f031c21c291c2c86b003590376c1bae056502bc015d1117c11b212ac1e463c0018a2167c85b93d7108db4d7b06bfd11d68cae022c8141810fc0cd7090d0b3e45dfa16c51bec8d5f1bd7062847ff83e993d3c904046f5a37b91abe06b2037901af81c2c1ea1059d22ced37c278ce08dc99950c510a2a44930249c82e428a91ffe1e844278875b1124c09270523841711af486be427b027bc13cc09ea06af81ac80ef087e047a7a3ce90d900dbf038301ac43c646c3a3caa8a2a44930249c0a440a47082e235e90d7c8d7f46af81ac80d6806c806df837fc0e0c06b106f701c3017ee9e29059f23ffc3cc205b142de017a816ee0a9743c2a313823a007e04e738778859f218a11ffe05aa0f19017d0339a079143bc218e10fc08bd739c50a2a459f275b10a42051e0ce7a1ac80d620d9f06d3036e80dc20dee0707877910b54790e1abe06f216770401459f278fc36e62fde1bfe870246af835981af40709037a02ce916769be13c6918b50c410628458f86388200a2cf923a00a97454b22e5c0a7804c1420f041587ff9e25829e041587ff8789109a81e4614548fff0ed3078480ef084f904fb013f01e9e8f3a43f022bd811b4846c422d0116008c0046220450a2a47ff877f83b541f820ca80678134d062845f502fdd1bfe870246af835981af40709037a02ce91676859202c89993831423ffc3b5c078545eb877c4167486f2437a2357c1acc070903811b85831422c5c163e06384384a357c0df80dff36df0a6a057705e8d0890058c3adb0b3e42d8a17a008028b3e431423ffc3af01cf605fba1e150bca0b7a05bb816f013541d7b0edb83e99152e854948e8010a00ef08415441b876e81e748a07049b076fc0fc08c474613815c40c709aaa16751aff4d74832b819d60cef344b0a2a427c026d827343ffc3b3c077847ff8767c0fb49da60ed601f8135ec1d4535ff0a2a47ff827dc1e748579045b88da8663a19950ca80cae06538333c0cc0619e3b2418a21454862847ff813e413ec04fc07a7a3ce90fc08a070ec801f6917d61cbf0c710fff055d81e4508920a1b044fa32f90cc28654032c01aa41a0e18b50a35130344638184014d4046c456fa331d0ca8349a1ffe085b054b9d708314237fd0e048d5f06b301c240de81b560c7108671f4d0fff0224879187ff9d348515218a11ffe1c4a0e2c075111bfe8701438126fa41abe06b206b3035e80e120e0f06db01bd00c708b3a459da32580b220c8f0cc881f690c4c052643f02269c135e09ae03bc21e450f0a88660d7b06bfd35d2978839210fff0e4581de113561cf603c2a21983a3c07e04e949d378a6799cd85cf017442d4c18a13a5c8d5f3a59089f465f219500d140d1702a60556837e01c18cff41c240c709a0436ad1d270d830b3b859f21bc91bce8d5f0359037ac1c1e05b143040c4e82002236d189e8fff0d7b06bfd195c0660033d034181aac18b50e7e273990f2285d20e78218e40c608510028d2141811d6888f044da10f8131e04c804cfa25d912ae0671420521950653c2cf9339e86b206f7016c50bd073c214548b3e44d70673d0d6405ea32b30b3e47ff8738439cc19cf4359037b80b6285ea39c71ae90f230a2a47ff826b80f229ae90f0b0a2a4627a18a11ffe1cbb44d701e450f0a9af60d7fa32b80cc00d0606ab07240316a07da4e5f818e10c820beb02c8818c116748a0e0379214691abe0a1f06e381ba02cb4854e02220ab78384a357c0de40b1e1675046e459f218a11ffe19cf45fba1ac81b4c0dee02d8a17a816f40b7703c2a6bd835fe8cae0330033ac19de067a0683035581ab618b50cc583ce9392007da45f5818e10e12870c46af81ad00de40d7f059d22ced0b24105c448b012244e74236d1576089f422821120b2bc100514548b3e44d786434339e990505fba1ac81b7c0dd70377037b80b628b7a02f402619098091d00427818a138d80b3a43792357c0e12063845f58323814fe05650ae50628432482c780c7085f6438521ac037f410011a5e8699469b21950195c065a06638196408d8840a4210022fcb2d428a91ffe1b4603bc226bc339e86b204f78279813d40e0f03f023d3d361c3cea14548b3e47ff82df80b541bdf431c86fa417ae078544d501e45386a9b4603bc226bc339e8bf74359027bc339a1f8208008401451522cf91ffe1c0c03bc226bc321a19cf4c8282fdd0d640bea02e4867340fb490720261213010fc08fa6442d8107015ec1b55455d81055197c8660441f81950195c0ca70697819941a1e040a4c69823690830151a1ffe1c0203f026d3d0e0c8e0f46af81ac81af40de737c708660d74a174815ec0c4f47ff86b5535a00cae0330019e81a0c0d560c5a818c10f2285100c60030fd0d4a8d4f432a019601a5e0ce736090dff43812357c1acc0d7a037a02ce91676858a02c8105c87ff86f6913de1b910fc1165b0e030a2a431423ffc37668dff4380a1c091abe06b206b3035e80e120e0f06db01bd00c708b3a459da3258191e05910cc8818980fb4852643f02269c135e09ae03bc21e450f0a88660d6aa112435d28cae055d8198044fc28a9167c862847ff86e4c0ef089af0c868641417ee85f005f5017d00b9207da431c21e4520e404c2422481c2509a80fa6442d8357c36aa8abb0379032f916748654058b9b6184d582198dc3c18a133ce1b4f4383238391abe06b00384837e8365818e20c509b840daf0638851523ffc0e128d5f036e036fc0de406fc059d22c5c36de0fa64dba82fdd135c2f7e08028b3e42e401525152c883a14cf0a2a47ff82f7d135c0bf742f802fa836aa87da43c8a32f915760449032a01a281a2e054c155f0a2a42fa02fdd135c0bdf46fd21ac01bcc0b1f16750fff05f501f690f228449055d889f831323139184c0628463d018e117be870946af86fc859f218a11ffe09ee027a013c80fc08f3a47a7a679c365485aa0615818990e0c8e0e4707a357c0d6006b20384837e81bce0b3b4d96031f831c418a10c622f7e08dc8a2a459f218a1361c870647072383d1abe06b00359035e81bd6070903690379c339e85b1459d22ced147c060a0d83018e1164c105c424482de84e742cf90c5086264627218500c12060a310f060a0b630c7e0c510b970b63059e44bb212e9093804ac0b530400432b033980d321ad54c75825d90974893735d504004667a19a535a09aca432a032b80b9c0937033881958097484ae08151ae746571ae2867301a6435aa98eb025604ba8330019a40d1c1ac34447819800cf40d060347035582cb498b5050f9a6682cf233980d3218eb0c0885a982cf219a535948cae024e01a642d4c333d0cd286540657019c40d3218eb12ed08db43ff03ff81ffe165a4475a112410fc687619ee0681356304f2050d8255809748671432a033d819fe04d809d5062845fba2f58348406384d4625d94384c36980e080c16138f06284ce7a2fdd0d640bd602f8036a8351886f246af81c240c708c8e05f58192809dc0ec74757a3ad908920a1b04ab0269909748678432a0671831422ce90c92063842c8199e8c75a63e41a5e8698434ca34d90ca80cab065701968197c0682068d819e40cd20d56032c869201d5e9a6b11b71a2b0c510beb031c21c25333c8d5f02c901bc859d46999143e08eb4b2d221f8d27c236d189e87fe07ff03ffc0a348a0e0283018c111d6888f044da227d131e055e45f304d28246165a87ff864c83f043fed0ba41f62325e1fc21136844934451657132f0400446da21f8087c184a11d7040042189996832505268819817a4d1fc16482fb418a10c920c8e2d1f0b3e4314216c534648d5f06bd01c24201e863846f3a30980d640e0f0c4d0e06038319b68359035980e040bf742f499cd859d22ced0b24059102c40667831c4131026541578111e227e0ffc0ffe07ff832f81a36055e08a106b2035f0379c816c26fd09708cfb465586728314237fd0e028702480b2357c0d640d660398a1c241c1e06f406272189916748b3b464799b786f32379d0d6006b206fd0383c33d2313a0800859e45cf01744086805a94697a34d90ca8065a065f019c40cec0659025c2255c0814843e044da266c264c2cf916ee2f7e08dc8a2a4314226b8339e86b207078313933a28dff4381267211abe0d660285018f81af40709037a012010c708b2616750bf742f519cd86f38649c59dc2cf91bdc0e0f02d8a2e3c313428a90c508dff4380a1c091abe06b206b301c241c1e0db6037a031390a4c8b3a459da325818f618e2182e313a0ffc19381cb507fe07ed217b0787c14c42a4c2cf90c508bfe06270ffb859f217903144357c383428a90c5086f246f52357c0d68070906db818e1142c149a08dc870943862357c0d6806f206bf993c82c48480842f040a82488325820b8858a0c71046e431421900122c06384593105c8627a18a10bca197805fba37fd0e048d5f06b301c240de80b3b42c3031f80c7086410318218100a0a18f211b68fff02f8065b50a080a2b0503823ad130e0791444784d2859f2313d0c508fff028d265600f0a8bd702f50656c0c608604031e21618167686f246af837acc5a43ffc0a201e461bdc16c611b689360265264f426642cf91d7607ba03df0614d0db286da46db236dd1abe06b206b301ad01bd606e10381037a817ee8b3b42f482a980b6285c80a9319370989048042c48b3b8384a357c6ffc17b0715c287cb2bc3bd90ba41f521ddc85d20f830fff03bc217487d341de90ba43e9e1dd485d20f61165a443f013384cbc1ac03624379c32202cea167c8628459da1bc9228e8d5f06f581c24311a18e20c708d7f435a070c8237228a90d7c0dae036d01201092205ec02860526831421c041c2c63ee0c508d5e4358a357c0d6406f206ff83858c7ec18a10d9086ca46af81ac80e120de7038082ce9167698f417ef06b231170eaa43b3062d531d697b91aad0c7e31e506b20dc306490c710afe07b586258314c130a088c269a12bc102a0b3c85ce02e805a982002236d189e8fff0697a1a650ca80cae034201a401aac18b5457f816040ef48569456b217480ba0041814bf0b17091d059e45cd82e7c2d4c100111b68c4f450f828ac0a20165a4475a18c1088c04ce0587021f8081484c944178486846da313d0a3485060507023ad0c60888f06430226d131e134a3002313e0e12188c0c7106b4037c05b182002167917360b9f042f810c80b52840a469b2196832cc626c59f41b291b2e86b2035a0379c1b8c62761b7e06f2054ba2a9859dc405820660bf742f4817242d8c2cf90d9086ca4c3aa357c0d640deb038082fdd0bd205f40b63070117ef0bf745eb02fac31c418e10b628e1643590dee8533022182aa41005167c86284497812601d760ed7076f860b12b98864930eb088f1137062843642357c0e124222167c862846af21ac51ace8d5f035901ad00bd20bd630650400446da2aec2ffe089f4228211200814887b11d7184608030401459f224bc0e68181830590400446da10e00872226e0c8218e208dc8a2a4314214000a02149a14548a260617817d064bc223c08148a6f0232842584c3213090948609a080298400252041583142357930768d5f063f108a859f218a11abc86b146b3a357c0d6406b405bd037fc1c2c06f802d8a2fdd0be818e208028a2a459f212601d5489af09810967082b0a2a4755226bc835428a90c508d7a46bfa357c0d6806f20386016710ca018e208dc86c843652357c0d640d7a06f392b4824e097683182326c141c146a1aac0630464d97c38607061e8627a33fd0d008654065581a940d540c3f464d1073822317fa855d8223844fc16790d320d4e2f7507fe0675819e81a8c5dda11b6859e4627a1ff81ffe0b3f0537030782fb08cae0330019a419d6067a0350035581ab6165a044da23ad130e0bcf02420241c09a2899f42f8828b80c608c070c790c4f47ff0343c0d28069c06a7015110b888c3f461f217c4193605662ec9040042cf2195819cc06990205225d9127616a6180e1882191c18e20b3c8ccf4334a1950195c06a5034c85ea461f432b834cc10010cac0670068781a642f5c04b24205229b80a5c15120b3c8a6f02580151114b616a60c0a16a6194e92ed432a032680d4a30fe15760a6a0bcd22238113e85454330232b8687c41b4338c100111b68abb0535015150d0c8d0f432a032b8194e0ccf03300102911d6887b08a11777444fa3399195c198208008abb02e905ddd0ce28ce6433a21950195c065a0653819800d12040a444fa10882a2c174825d45968130e099f4268a14405f3c28a90c5085120513812d90c708d8e4358070a831421c241c34591a16748d5f0de5056e4318216390d548cab1a5d0401442d821ac106e174b4515218a1228e0bf742ce237fd0b100d5f036301c241c34063845138325d0c30591214548b3e431421ff81fec072c03b603dd81f3407ec03fb03eb92e0e059c4379237991bd48d5f035801ad00d8c0deb0384838680da406d606db85c840b628bda05bb82f6c0c708a2702bc81499192e971642862279809ca89da1eaf046e451522cf90c508b9705cb0157109200526464b831fc31c428a9167c86284b46816c517b40b7705ed818e1144e0c974b222149913b404e50a190b3e431421ff80b0c058802bc859d82d1a16ab03fe25bb00b628deb437b237b91bde903346af81ac00d640d66036881b641c360e1603680516c31c4100111b687fe02d905b581eae96a3098185b850ca80cc72d01040042cf2329c19ec0cff06978102909b005a942310307c4ebc1ff8139e0796426a05ad5088c16ce05ed8f1682002236d0b3c8c4f4b2b0596908d888da46570211c08b20d0f034c8353811d685a9433522e6c0cb4054446ab815a0187c8620460d1073820021029194e8caa432a032ac198e0cc6023625934467418a10af80b3a4b47a1bc9184e0d5f03848638820021679189e8ffe0b26a231c198e86540653833fc1a4c06960697810290b528a6f030882b7d09d886450b1d0b3a4b2e062682002236d167c87fe05cb812d00f2c855c47aba135008880a1b0b3e011b111b48462022c901c8663a59580ca80cea033c0261c4cfc28a9167c862843ff027bc13cc09ea03fe23d5d0f4484b40289059800b6286f646f721ac00d640e1b070b018e10c28325e0c14057c059d231391bce86b21c1f08db4330019a4b27c21f8475c236d198e8665432a032b8199e06600475a21f844dc100111b688da423621164116c08c620390c970c71046208d90b3e45cb04b68237228a9167c862843ff0559113f40500028101c701cf4073e03ae03d781ed607b907bba3dec11de0c6708a3845242b6485860afda13c409f209f6027e01e950f348f7f445b830380af416070b058585017ee961146ffa51a81abe06b806f5850cc85d417780f62886727f70bf74380a1ac80d9404c1442d93fb824d026fd140e05ec0f050cfa467da33f90ca80cab032d034780cc80692046ba2b59118e15922bc495ef0ae80100517ee8dff4380a357c0d640d5e03650483426141005167c946a04bd02fdd1bfe8d5f06af01ae01bd604154a19812982d8c10052ba2946a0aec02fdd1bfe8d5f06af010550bd25722080285da080c257000df08415435a0d678ae6240610dec86b0035c917385fba13010e0286b20d950b3e4ae002fdd1bfe8d5f035c037ac286616c61776101844bf037ad1abe0d6a035d01b441c0c0c16055302a9c138e08bb107d0a2a42ce216690a4405760abc22e680bbc0bbb02ed040610f628f7f46f5a219c13de0d5f035d0361c0da20e0602f601e092b04059e460b0271c0f348a070607022dc11b48cc74332233390ca80cab032d033d81a5e0cfb0354026f9137e8c3e426ca24f8183e16a60934157e0254a305895fc12900f348a070607022dc2184236a08028b3e45fba37fd0e028d5f0359035780d700deb0365017a40b629566020aa50cc0984841c0981096a08eb04c28200a28a9167c87fe08e403fd80e580e5a03a703a780ed80f7607cd01fb01fb407f6095d850950954146a0a670538829e604154a7b050cc0b6285b202530550109f2052202ce21bc91abe06c6096d04014237228a929e092bc0a9301201124e110e422081bc91bcc8de746af81ac00d6406c6070d01b040d940986441b8245d146c0c97430c04b68200a28a90b3c8b3e43ff035e91af68d5f035801b200da206f2070d826190b38859a442d821ac106e0a3a051f815d81f5c8c974a7182f6c16ee07fc478b2273813de0570030c026a80f44855c47aba22dc088808da4663a4b790ca80462032e034bc084a85380b53046e435c24ae035cc11b91abc94df0d63046e4314253a00900910e43792357c0e1253920c508d7f435a01c3017b418e20af8536e08dc8deb46f72357c0d6406f2035f12b4859f216690de48de746af81ac80d700deb0707850cc0b628bb705bb8c4e8200a11b914548b3e431421ff80b0c058902c4012011af48d7b435f235fd1abe06b0035901ad01ad406ba036401b440db206f2035c8386c0d620d9f06f701c3028660415431c216c5082c064102530521016748a3a051f81488192e94930a1a2216c10d6083707d7215e4184e07fe03fe227bc15b606180981826d8138c1e8a167c87fe02ee016e8176e0fae43fe22bd810ce09ef056d81860260609b604e387a283ff015d80b32146742ee02edc097c0fae43fe2313d10ce09ef0a2da2b6c115c08da4663a19910ca80cab068f01aa40d22056403182301c56b4100510b4042a0ab90401459f22058082c143302d8a12982868885b04bd820dc0af808db451521ff80ff889ef056d84c0c0f44943802932325d141e060c030c015c01e2c8f5742ae226a80888143f046d211b108b20462023004121203423ae198e92de432a0118819ec0cff026c09d78515228d8144c09b6138d1430130d0b3e422602e5c92d428a9167c89f6051b825dc11760c9745cb016c50a640aa7107d04014237218a1278a122642bb04fb10b0c058902c4012011af48d7b435f235fd1abe06b0035901ad00d9006fc070d81ac40e18063849fa8105527f414060260a25185ef41005145487fe042d81070098084f104fb013f00f4487fc456d930385152129809808550051b9062851521ff823ac04c24278827d809f807a2499307fc8200a11b9145493de0240235e90d7c8d5f035901b200de406b102ce21488907c100514548927088721bc91bcc8de7490ba357c0d6006b204fb014781abc0d76036081b100d9411ef4200a2cf923a6041548eb02de8260c28a9173412b342bb04d250902092702c4844390de48de646f3a37a91abe06b0035901ad01abc06b806cf0369c1b5e0deb0384838680d820dfa0365036dc26d212bc0200a28a9167c862843ff016c516fc0baf02e302e38175c0fae4924a15710ab287fc450d028d80888136a020aa20fc23ac042904bfa1e59249c84d40320818c4144c0f5744f38219c26ec0917445702f79098c137c432a0331c46d41ff819d4067803508261c17ce134a11b687fe043d0110811368f16465f24b780ca8046c466781180475c1104935428a9167c862843ff0113009e20a37028f04d28192e0638495e016c5175e0b8e07d7215710ab288670222022590ffc083f03cb213500aa205ee048ba3c59115c12de11b5126c167d046e451521ff809008d7a46bda1af91afe8d5f035801ac80d6806ba06c381b200da206f2035c81b501bb60e1b03588367c1bae0dee038604c8909e209f6027e014880f4487fc42ce2161815b60af70981a219c7d74100514548b3e431421ff825ac059c42c3016200c708565097b8105525f205b145bb02edc0b74097f43fe2216c106e09ef056d84c0c0f4484e544e7226d9146c0618192f0c0e045b82369198e8664432a032ac1a3c069102b20ad6859f2113092dc1005167c91d604bfa2dd80b6285c605c70157108522bae189e8ca7432b21950195c06a506ab030f9180e18c20a5c043e020d2226d196c8cab197f0cc74332a1950195c0ca7033004121087c226e08028a2a459f218a114740a3f095f2205823ac097f45bb016c50b8c0b8e064b815710c7084290278026d80bdc0c7a0254a22e827242cf9089849760b722cfa08dc86e84374a357c0d6006f206bd844382404100508dc8a2a459f218a10ffc1259440b049982506048046bd235ed0d7c8d7f46af81ac00d6406b4036401b440de40e1b06f701c300b348b3a42c4028e8147e0638464ba18300b8c05b142ee02dd8176e05ba07d7225fd0ff88867057b020dc13de09ce088a07a2851522cf9124e0589088721104206606f246f32379d1bd48d5f035801ac80d680709070d01b040d940db70935228d8249285c602dc85b18200a479c122e883712ff0a2a459f211300a440b3a481981bc91abe06b802dc816c5171c08960ab904014237249100900910e43792357c1abc0dd606ed11db82148aea828a2277d09b484e002a889178515218a10a4c8c97050b86388200a28a9167c862846bd235ed0d7c8d7f46af81ac00d6406b4036401bc81c3606b106f701c300b348b3a420aa16201474052208eb018e112fe8c9745bb017182d8c100508dc920b090b8443809008d7a46bda1af91abe06b0035901b200dd206b1241f040143792379d1abe06b206af01ba00d9404c2426024758083810560802846e451522cf913ec0522028f02ce9206606f246f32379d1abe06b00359035781af406e806eb037681aec06c1036201b280900858908efa16a823d404c148eb01055088241ae080291e708f204158200a11041076245e080288160254a110808bc245e08028b3e42d8a474c082a8565053d8157108522b9a080284260214055c8200a1298088241b20802886b20dd0d7a435f2357c0d6406c8035890728200a11b91454862842260451c221c114908300457c23000bf746ffa1c051abe06b2035c035e80e120e1a035b01b280dc211a402cd22ce9160c05220240213090818081e0437214e80a928a9f0ab304014237218a10898119002ce22c180b100480431c21030103c089608ca855c860b04e48515215c023140c97451b84c28200a28a90a4404c24260210700802846e42260459115340480440f0225810dc8a8f0ab91018437b237b90d6006b2035c8386c0d7c0e1605eb045cc0b3491720b39055022c904014237228a90c50844c051d0459115340480431c22078192e889602b8055c8200a11300ab28ab7442b08968200a11b9167c862848a0a16140ab28ab7442b02e5c22a4114e17ef08670fa90b3e46ffa357c1bd642ea08981018437b21ac00d72225a0dd0909d0dd306f2437a2357c1acc0deb038110998200a11b914548628488422e680bbc0bbb080c212f812f40deb437b237b91abe06b0035901b440de406b906c701b500dd20e1b035f0385817ac063848870120108a808ab074323a9d221a0b3a451d028fc192e89c60433815e413de060c039d222dc181c08da461f233390cb41aa220f828aa0802846e4455022ac103c43aa0802846e431422fdd1bfe870143812357c0d640d66035c01b181b4e06e806f581c241c341098435b01b281c1e06f40455022ac0818081e085f83a1921c09088451522cf90898089602ae22e5c096c8570027c828984ef428a9167c8628422602ce90b348a3a02910162010dc06384433815e4130c8c97424d02e580b628947025282dec1cdc873a46270281c116e09ea0753a2369181c066444dfa32ac67dc2cf90898089602ae229d80bd216c60ab8842c092505700ab30b3e42f4815400b6285ca0ab3046e431421bc81bfe059c45fba16200aa01018437b237b90d6006b203748386c1c2c0ab742aca18e1092041861abe06b006ff81bd820302fde08dc8a2a46bd037ac0900901804938162417ee859c43812359837a41950197c226e0de4167220fc18a217ac18e220fa15660c508d7b46bfa1ac00d6806e903860156517ac05910c71092702c4859c8200a2098203086f6435801ba4163c4182193618c2080284c042612107010d410560ca833fe09828837122f0401459f21130125e0498040d0207c10dc13060ab28570192f04014237221dc08782ade08dc8fff039101d10240411b90f680e4703a30480831422fac0f1c18e2209a0eee075504100777c2cf90bbc05da03b001f042d8c10010ffc076c07cd040a82f802fa81f0e8abb155d0b3e42ec82ea82d8c28a90ffc0fff04d7026bc0f028eea44cba132509382f3a1bd68dee46af81ac80de406be070b100f82002236d1ffc0ecf03db01f201f9e40720bca05ec04cb878182002236d1ffe076103d901f0811d6840a4334a32b832b42cf91756401e1bfe870246af835981af40709037a011b90c508b3a459da16200b1206384593048082ed05b182002236d194e0ccf020523d6c0f8a23ae

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21735 25830 == neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| pos 87 ||| pos 106 ||| neg 107 ||| neg 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| pos 87 ||| pos 106 ||| neg 107 ||| neg 118) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21735 25830 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b118 : CertH5.Sinz.extAssign p w 118 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b32 b42 b76 b87 b106 b107 b118
