import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 20342374506501) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 21442020368391)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 112709673787525)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 44531361898509))) (.fork (leaf 44531361898505) (.fork (leaf 44533509398543) (leaf 44531361882121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44533509398541) (leaf 44533509398537)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114909770817673))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717087114120544390) (.fork (leaf 13745439023113) (leaf 48929945346069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 88521223397525) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 125736550106432867944038544)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942)))))) (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 101716168319113))))) (.fork (.fork (.fork (leaf 128104984289417) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 130304812884133) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 33538661834789) (.fork (leaf 29140480991253) (leaf 33538661720085)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65424633258007))) (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 101717107859607) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184553)) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 8657575999)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55531042021381) (leaf 97926681115943860034904130)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 56630687883271))) (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486189767) (leaf 113812943986823)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 119310502125765) (leaf 110514274869385)))) (.fork (.fork (leaf 119310502125705) (.fork (leaf 119310502109321) (leaf 137826103698209809360273604))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928820162629)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886822541)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465358) (leaf 114912858267791))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750412305)))))) (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029))))) (.fork (.fork (.fork (leaf 64327672045651) (leaf 64327672045589)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 134704738771093))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 65427317907539) (.fork (leaf 52232641470487) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 65427317907479) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753))) (.fork (leaf 53332287348821) (.fork (leaf 66526963769431) (leaf 53332287348761)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769369) (.fork (leaf 136903762026697) (leaf 142662397308512430458568856)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 1843297)))) (.fork (.fork (leaf 53332690051153) (.fork (leaf 70925010329693) (leaf 53332690018385))) (.fork (leaf 70925010329681) (.fork (leaf 70925010313297) (leaf 70925010280529)))))) (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500754985))) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419347177)))))) (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 139104664461525) (leaf 151125025727869210456785076)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))))) (.fork (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775554745))) (.fork (leaf 141303956299993) (.fork (leaf 136905641107641) (leaf 152334099125940578825339096)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833451) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))))) (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067049149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4211019) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4424081))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424097) (leaf 4489633)) (.fork (leaf 4522401) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423))) (.fork (leaf 4473273) (.fork (leaf 4407743) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4555249)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4522493) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))))) (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xac9e8b1e07ff9571cb6fa84b4039501d201db40edb03bb01de41dee8efb03ba36ca43b8c3ffcab8e5b6f473581d500ee007ba07bb81f401f4e0fab47d781f39b6523e5e1ffe55c72db0a28981ccc075103b701f041f0e0f8b47c783dfdb29e59391ef50fff2b27b6d680ff807f207f79535ad9c5571cacde5b4f45f5039fc0ebc077a03e201fe41facdb290fbd55c72da2a30ac0e880ec603bf01f200ff40fda6d9487e0aae396ced1cf40eb7077701f081fbe07f403f4b6ca47dd5593d09600a1eb66f04b107ff9571cb1705b28443f839380e520732039e039f80e828e87039d239b9b29f6432b45a5a4a07ff96c841f7eda5d42695b028322359bcb632865603a0165c0b4ba84d2b4b95b1742695a5d8243214a9b29e5b07427716c35092c0e6f6b2a962a039cd571cb29e5a5c43a901f01aed23deeab8e594f0787a395c0f0b69020a548fff2d3881d080ec007f82c5401f99539a05712ae39593d19ae5aa12d61a219c3be68434066fa19c519cc86744338019c819ce0cea0687835fc1a36069406a5835781af406860349036281aae0aeb2d6d22f2a5e5414a91ffe564f466b9653c9794a9be4230822fc08bc5ac4263d21e6909b80c5e031603db957f239e7050f81390a36e3d1a638216d21ffe564f466b93e306276d3706d4d03d1909d20f5b4242a16d1190ed5c72b27a335c673a21df26232b7fc173405ce02e6112b50c58064e451b090454a268522067381a180d903029123f55c72b27a335c15be2134211a077ce34343ffcab8e564f466b9653cb518929446cba36790d980d9f07130387c61cb69d2ac9e8cd72688014a91ffe55c72b27a335cb29e5a7b46cb01b9820168a1f07b723d6d9f19654a1c34071207ff9571cac9e8cd72ca793e30a33e4c461eb7048642953593d18de0cd72ca7959bc09dc5a63424b01d00acaa495d42b80739aae39653cb4b8875207c5162503e056926d1f56960b1500fbe2cc68fb7ad24a2f98b1500b6a43223571cb49885f802fd03af81faed9830f33594f2b2ad99287ffda3b87ff9571cb29e58d3078d23c581cae078503c601d28b2181e261cde0fff2d1c23b781dde596c0ef90f0f47ff83efdac9e8cd702751321408700f7b07df165c185ac2da90c888fff2ae3817240c32061a061b030dc194e0caa074503b1c17140ffa47edb65c0ac9e8cd72ca7962a01f9e87e14547815d0b1a6516503c722f98b41084e9079ba3d1d0c0459aa2895966d8b7843cdd0802852a6ca781808b354512b2cdb030a9184c85340302967cc219286e64374a36581b3e06ca06ff0412441542618b3be9df3466fa19c519cc867003390339c0d640694034301a481b1404dc28983593d19ae04e4422f21598b7801005190ed5c72b27a335cb29e0f5e4c280ce7443be59bb041521b291b2e8d96036601bf00e000dcb037a0155909a28a9a02b481419988cb13b42b1223b8895a8b3625e0a18b00c9c8a36975155c72b27a335c132e59510f7104016ca781c591c5e8d9606cd81b281b9e0dfb0415243250864155a0802852a6ca7814e0326087164717238bd1b2c06cc06cd81b280da007010707037ec81c28556454f8fbf510548afe044f012f82125571cb29e0fb74757964e47e35571cac9e8c6f066b9653c9ad6d655056f03c3d0ead1c6a0802d94f07e5a15d0151e181c438b238b91c5e8d9603660366c0d94070106fd84a50158e8556444f1a628274159c0ac9e8cd7975f0401429522da9ac9e896e04b783bd81dfc0592050f0916cab8e564f466b92d95b2a0877242ba02f9893f404da426ca219c977c8ed657190877c5bff1876acf43b9e16d48fff053b817281cd40ea7076f83dd80fa207d407d501f590fb007d90258814a98402564f46378335c0b2458a8a32f04854643b6431144e0514039883a7c1db407ba07c303e38b25804b1b2572934ac9f564f458f014a9ac9e8cd72c8701e1109dc0be6045d164740f7cd91902b84bf2aae39593d19ae467e981d052a6ae39593d18de0cd71982a1ef90a70100f42b8128ce5195593d19af2f860a5485b46c82a2dec0e7c0eba10a5d8948295363fd1cee075a07758ff0ebd3c14a90b68d8f845bf03a180ec2217caf4f04006b27b6344b1e058de440b012c0143d62e20800852a6b27a31bc0812170f025802878b1c20e56427702f98b1c48574b12f567a0e71564f463781349891c14a9ac9e8c6f2bd3a13b8143c04b1188f9593d163c3b1d6b27a335e5ebc10010b68d64f46378205c12d4096b025b01ca01d1c080e05bb85a7809600a1e02953593d18de0cd72c5e2134aa205593d18de0cd72a1acaf78242a3ffcab8e08cf048b8393c1d1e0750075383ad81d760ebf43b101d61b14658a70e930ab6acf556702b27a31bc19aec50a0a54d64f427701648ac9e8c6f066b92cc115bc58954755a2f988cfc0a8f9901567a1d5d05b44643b593d18de0cd72bd3a16f016f40beb02fb02fb817de0c9a03e2016d80b72064603241184c1f948a8f02ba13f0c0962564f42c902878b01a8adf2c04a219c25280f17427516195206a8bdb02f4838690e1c8d9606cd837181bb40dd703908d9fc3cc410010802cb47264413e305e3e582c454d160e90ce00cdf0342035285e22854e4340a1a09109404020214819c819ce082a511f819e419f40d67041d820f80f428462430601215ac9e8cd703cc211290c041907424e022dc0b628b4a0add55c72b27a335c0d0006b00359035ec120e848442c482c3c527685b1446d8b3faae3960a10ce00d46b04355c7066f81a105e22868143390351c0a8a07ac42003571cb01e8402046f012e8090886804340a19c00ce406aa067702bac1074ac484b7b04006bfc0485ab27a31bc19ae4b3261e504004200a1215afa816d412a02155915344c71054f83c5d105484ea021c020ac5e3e07ac6bf8219c00d00090742422724411ec08db202d04004242b571cac9e8cd7066f81a101a540d3b035501ab80818af114575823d80d04ac4802c6243b019ce091f427801a800a3421794298a18e04d9a26ae0802d64f466b82f28206a8bdb186f838691c36870e470f26be81b2c06cc06cd81b381b5e070003830391c0e4c07210382815d89f18063c463ba187018ac0c5e03db34978af5a058443cc21808709408ea421016dd8243219110b4005a10657a65d5120d593d18de0cd72bcc23ddc1f3e0fae025885a70143c579b456f520cab27a31bc9664c47e090a8c876b27a31bc19ae5770459502cac0f840fe70258816480b6286b246b3a19c019ce0cdf06b58347c0d8257792bbe2219ca9b697d2026902f9a4cb5593d18de0cd7a9bf564f466b82a3c0ae84fc32a6da2f98252816d498fd576942589593d19ae0b1f050f13e30c6cc12190b6886446b27a335cad0e8ab60547815d0ad2a56c3458d95a6cad3e85160517028bc09280ca603c2a12c0143c5729443384a5110ec313b51ee01b291b2e8d96036601c580db406f4038e15b1811f657322b9c01ec518bc08f7138b312b40d00cbac433802ede20ec2da9ac9e8c6f028321411178c31aeab8e564f466b8877c988cadff2256a1ec518ac141a0a548b6a6b27a335c9f1856d32b86b3708143e56c643d321ec51c5c8e2f630ea31780d980d9b063b312b40e220dfb030e12eb10aac85d80955050a05cb55bd116d4d64f463781b291b2e8d96036601b980df80716036d0372c0de8071c0864a1559153e0a9e047d82e5918d6050605ff05bc0268d5bbcad4489b74717a4aa8966c2da9ac9e8c6f066b81b991b9c86e946cb01b301b3e06d906f3838dc0e220dfe02ab24aa8153e0a9e047d82e5918d6050605ff01ec5175e8c5e030e0c768200a38691c3e8d9606cf81bf00e2c0d9e02ab22a7c1054d6c628920f268295214e032603c9a16d4d5c72b27a335cad360b1f2b4fa1e1509600a1e2b55a219c252886ca46cf236581b3e06fc070f82aad153c0b9645cb931183d3415613e4806fc46ff236581b3e06ca070d01ba40a54cbbf429c47fbab27a31bc19ae04b1a143564f45f3012c00b240a1e03c2d655ab27a14380962568c6b27a31bc19ae2bd4226407a6aae39593d18de0cd7058fcdc18573012c4ace056772ae39593d18de0cd72b3d03df80f10cc2a45f345f3ab27a31bc19af1736ac9e84d202871571cac9e8c6f066bb154858f564f832221650195c073c075b01dd81dde07c103e801f480fe007f107f503fac0962564f42c90287857140fbb6b27a31bc19ae565503f2215c23a55571cac9e8c6f066b82ad80ae937061ffe04b022e51138c8b905307226b83ffcab8e561442690286cac5e07fc07fd03afc0ec0077c03e303eac0fac07f207f781fe00fd88ffb621522c9888ca8669021c013a9cf9c14a9ab8e4bdb2b0fa3a3c1dbc0770077701de81dec077e03c023ba90ee48b26122dc452a2e71136889b245c9226c109e8087004ea058f83d7d4a08e0b21ffe56102b0032f703b0414a91ffe55c7076f03bd80ef88efe03c023ba973be076642f9013b80a2243d945930772829523ffcab8e55572aef81ff01ff40ebf03e303eac0fac07f207f781fb11ff68f1a428883ffcabc244655141a38fd0e428d9606cd81b981b34070e21c1110a9252950361ffe0b261f7f052a6ae3909e897b645ce226d1173c8b924c84626a03ed81e3cc71b456f04d9da9aa853811dc01f8917cc467e0547918212da9438e15dc058e2aa4a19a40cd40cd6066b8295c14b40a5e052f814c089c645c8298391728ab468e8f03b803bb80ef4077e0a1a04a911b0e86c44338019c80d0006ac035901a28aae485ae05af1535de3643ffcaaae559f626c0fefaab69560597b645ce213d1136897b844d922e48e8b41f6c13e412e904a91a6128d874338110a9ab16b9cf0a5504006ac1215d02d3639da446522f2809aca093414345cb0fd10fff03fe03afc1f5607f21d1684a9153540d874362219c00ce406ac035901a284f68bb8a45ad0f08c7862893a1ffe0ade02d702d78aac007fc07fd03afc0ec007c607d581f581fcd555697b645ce213d1135497b844d922e49173c1f6d55461ffe446b0ff10fff2aa881fc88640f1b284f444da0a1a155281e3c93676a9387e28b4da5e08242a321d1ffe54fe448f02898144e0514051501cc41ccc0e9f03a883b680edc07ba07bb01f041f0c0f8707c5a3e381f1e54ff4637812c4aa4a8ade02b801ef91ef4d52703c22143a5f0c14a909dd48520a54a93425f081e11946604ee2a8a22cdc0f7cca44450f81ec11e968620023812991800e85c20b688b674359235991ace867003390339c1ad60d17069781b04aa048f4b4310013d913d688e689a305b4431e2904c63bc12c62e541215190e8fff2a6ca2ca816560596077583bb81f3e0fde03f923f9ca9ce84b102d8a35991ace86720673835680d8254e61ead04b189b505b4450d0188018ec8af6431e22e6e8f5517541f7497d225c201e292df5119ea9a4852e8bab432076dd0a1a1eb70f1e6984a2b7a97d412c40800848547ff95231081408160467811a008d208d6072783a3c0ea00ea7075b03ae81d760ebf43b081d88100e040622e7231bca92e8ade2056a14a9156c54b003a4a13b8a4283aae15be440e2a50916951afe86c04338019c81a9406ae06a383568816085ac2059c41b85e5882790bcc0d6b435b219c00ce40d460356035fe58d52a59156c5491029521d2509dd28ba97700b6745b321670881c86160a5485b44643a3ffca324545942df02df80c2c0c2e064b03a180e880ec603bf01f200fb00fea03fd02db80b7407fc626ca63651afe86c143380339c19be54642a34b51ad09dd51aa9664169b1e375465259903c6d09d4ad9e09d0ac1e15bc5460078da5a6cd4ec14a909dc1df31546815c01f9cd03e0fc104004295216d11ffe542c440b812d012d4096b025b01ca00e540748076d83b7c0eec077803bc83bdd101c0b7722e4231bca8760ecb427711fe915bc057028860ee68269150dca86a25c4759708672a1822b780a54857007733168e88f414a996f68bca22d1cb4087ff94b0489c65307298a01d800ef807c607d581f581fcc0fef03fc03feda82e8ade1d16877cc1ffe17aa1ce930c4a98b22ad8a81e84e8213eb502c745a1df386c90fff2a060fbfa1c7079aa97dd40a821c43128242a14a916d48fff09ee83c690a2253172990b4cbc4506432b619005ea03f2020451cf907e210d0086814341219c00ce40ce7034201a240d220d270695034ec1ad606bc0344034bc1ab40d7706c781a80792c5370426e14e58a7869294455501b291b3c8d9606cf81b980e200e1f026ca2618a78e0b9642ec0265809980f4647b729219147e08f7022a014c573a2e75a190e864447ff82e5e9d642da9190e864447ff826dd0dcc8dce437421ba51b2c06cc03670367c0d940e1a0388838d81c7c0dfe29d302e59172e0548060302fec175e861c0313146e5cf241001080285b445b5217600b820a9e02e0215590a92082a4425010311ffe0f5b425e536f825c816d12f501f9010228e7c83f1086804340a1a090ce00672067381a100d1206910695034ec1ad606bc0344034bc1ab40d8f03500f258a6c09294443b01b291b2c071a071d14dc112fc102642ec14dbc2e043ffc3cd4321d1ffe0f5b5104211c0188c0658027c227b90c9c8a56028d013c10c603a54a3b104004200b4d24136c86e64374a36581b3e06ca070d037f82554055642a10211c1054884a020626a51117625bd511082d38efa43ffc0f3484dc07adb4cec204c84ca04cb83d191edc8a3f11f1344bc146ce9520b688fff02ec02658099805c047a323db9188c51e3051f944bdd2a438fd0e428d9606cd837180dcc06fc06cd01c382528438e04dbb38c82554155a745a2a6914d5077cc2f4284844342211b80ce0067853910adf75d90fff226807e6a98723b780ee00eef03bd14c329725173c89ab4c2e0ae54c1a88548ae6a60d44d424688f1e8394c426a97194bd489b0446b2213109e88b924bdc07db14be81e3c84eaa58f052a427712cc926ced03e88550401429522da912dc096f039481dc00ef40ef603c034b91a5cc84ee02f9127e826cc14a948b72f6289a03b9e0a548a6e029c14b650e52077003bd03bd80f00851197b144d822359109884f445c925ee03ed8a59807e849b392cc81e3c84ea8b9952c647afb10a917cc4390744d043885d10f5f621534b0887203c7a8cfd1a2e0a5485b44643a3ffc18de522745bd02fa817d60bee039f039fc0ebc077a03e201f500fe00fef42db016e48c260fca6952a134809dc471b456f148503ef414a91e2ea14b29259496510ce1ace0d5b81f799f8605740275148b02da84b4703d62188008e042ec463b21e610d0086814341231580c04067003390339c19be0d2a069781a80a4fe85190298a13d913ee13c208008401693587c990e2c8e2e46cb01b301bb625da041522128085c085b020630e28097407b644f7227e84d3c100516d4900f471fa36581bb40708038b09768329c082a45cb21520d43c14a90c8885260657a18011fb41f799f860574021c06adca45816d425a39447d16ae0b27677e81c2527547c9a0a5485380533029a8080287de67e1815d008701ab72915b48b03e4c87164717238bd1b2c06cc06cd8376c0dec45d6063b231580a2487984301097681054842e042d98ac85e545d7a2eb02d5c0c788bca8d150fff290222b78a41e887f072701ca40e640e6a039e039f80e82d21918918e568295213b80ae007384737340f99f860be6029c04a52345d48309fe00570a2ff052a47ff81dc01eee0fa707d5ac47d09dd47b21ffe51fb439a01dc01f4e0fab638e83e5d9708c47ea3dc4682429523ffc0e520e6a073f01d051cac84ee251992dd117cc39ba09a431239fe10570288f0f9a82da21ac91ace86700673835ac0d82c79a0b688c8747ff819140b3851b9460702e7835008afb42390f5b8200212150b688c8747ff8303ca37a864502ce146e50b628cb705cf02d380a628afb457b2247d0a488472024c811c4161c040c620ea10a0109c118a190e864e42d313f20d3bc12150b3910a20b688b6a4805a1b991b9c86e946cb01b301b3e06ca070d01c480e220dfe28cf92eb10bb005da05cb3465018ec85480603018705d7c2da9172e44ad45cb23158153c0996060d05e483de03e6d0ae5447a16d492aa25710b6a47ff8172418560e87077d83ebc0ff20ffa6232231bca30a4ff00f1d04d228c083f3d0ae12c56156c468267b0b3e30864005b44bd407e4073e41f884340219c00d0806890364945bc18ec85da9fc905b44643a30f81876063825d6219390bb24fc802d30cca8433944c509a407e145f304a510d948d9746cd236580d980d9b06ed01c580de80dd728a226adc9ea69f901cf907e210d02867206ad03d790b6884700310031d9961685da05cd9aad989db3e30a27ecbbb65e58f5e829523cdd0c0419304b78014d00a6c09bb04df28f30135c0f5e42828b7fc3dc52f5c3c7418307a3c146808e40531423035d18295212f8a24889b7429b0373d275464c20c0404be044f026dd25e0138673c61006080085b468602205c12d4096b025b01ca80e900edf03bb0203816ee510c428481438143450401d97077167e194370a1dc8bca091122f9809d404d443472347d0d2086700673833a81a9406aa06c38359c1a0c06c2230f218f118ee8adf02a70321d087009074e16d0c3829532dd12da80adf25a38d741a1c4c63f429c11a2d151e4c710aad0ecb4242ac3d10870068e686a06908242a219c25281a4f657ba1a390d208adf0338033a80d080d4a03550361c1a0c054e286222bb815d61c9123a6a247d146e2cd40ed545ab0ee90aeb23a6a16210d7d428514ee0e6b03aa01f40a158471c07cbb3f0c0a54b11f45f305b508c7ecb47029c0d7418d168a8f2638d0a687cbb3f0c25281a6427e184a5188fd1c701f2ed0a20b6a055685f34afe8200a2da9a0988a7e053f815000e6c0eaa03e902e2c0f988a1e282a2219ca0f45090282a8f0e85f30acb5a0fa0f9e43ca212190c0419304d22a1c59113e0d9606db038181c7e092f54c3230580b542b5e16ae0aee0cc007948295214d00a700cda03370403d1c7e87204390a36580d980d9b038001c280e2c06f4038e01bc8a0aa0f0e45f31418915dc2b2634e50c6b189da8f700f2886020b780b1fd1e9e84f104d70877c0a0a2dff1ecd44c81e9f5051123aa59f2826c2f2817cc0f0e67a64c3395962475a81da142414344470558401005090cd040444381110088c500e1cdf0e9b03d433f0c17cc12948c814dc1457713e9d10ce4fc002953405c1cde0756280d3406c968e2e14429b03368201e8e3f4391236580d9c0dda038b01bb0a044ba6e329d0b6a45cb2884c2de009bb0795225f8a13c2f2a7a9c3c3d159604ea616b0401424333f0ca00a8887022201118a01c4ff61caf0b6a45f312d1c9910500605cb22ff80a91321a0c12ada20b68cff267fba13489ea69ab727fca17680c704bac42e713f8874dc31d90c403a6e0e94ac0a225e12ee0990b3f2625284fee9ea72c0a225e4ed0856593f30356e17a827f3831d90c403c1a0b6885da031c12eb117373f6285d88470156501a010d0286700339034a81a5e04f013dd062c0643a7e4073e41f88432721a050b38067202d8a35680b0c2bda581444bc25dc13c825c641215190ea22103320e78048fc36798cfa8d9f89670486432222cbc0b30059a073d81d70124c0fbb67d883c59581444bc25dc13e7e5c942da92528cd7646cba36790a9006cc06cf8381c1c3f370e9f140fbb25c6b3e7909a42c0a225e12ee015bf3c820a548e6f27b0a2f2898f807560787b2d1c49164f8c03d42188018ec8c5e07b3a287c136e9f37136d0d7f6003a3dc8643b3d2517940be6081aa2f6c0bd20e1a4387236581b360716039093d301e2c4f6546bfa1b010d82867003390339c0d080d8706c78359c9ecc064e4330816980c5821ea42d8a18140c180b3a66d90c3b88650c77431e2316c187d3b860b68cf534ef9a118419be8ce64675a91b00ce00ce7033b035fc1b140d6f975b1ab70d5c831dd0c789aad461d818812024b02809d4169b5e4d0401424322da996e8cf2b444381110088c092e0b6a02b7c968e35d067960395d9e6a8a9e055302e5917fd321a16d4855642a402e59991c8609030002b69266e653a09a53c8e9d764f24478b2b02889784bb80565cf208b6a4ed89605112f09770440e027505a6c5e4caac645e58179889268d6b435b33c2c0b58059c0338019c8886a0d7f06a58357818ec854e97410485427505a6c5e4caac66249a1ad90b580b3a03390247d2d5c068a1110b9d78200a14a919b4066e0807a38fd0e408d96036601c000e140716070381c301c4c4ee6454f01824329c8556455f815249d8a20aa16d48b96510981520975c309a0b68cbac02e0235ad1adc86700673835fc1b15169616ae4b471ae833b19201e8e3f46cb01c20593c4edc356e17a14340219c01ad60d87104f1132835726ab69d047c9a08028486432222d5c9b148ada442f825680bc8866616ad0486429533a9d125616d425a393ac10a700b571ae8265fcf9342d5c9d568d96038402c9dae8438fc201e1fa0674135d08243219119d42859a0b6a133502954121916d486446747a1b291b2e8d9e633eb37081b2c06cc06cf82cbc0b3006e603800381c1c3f3716090c8644673822cbc2da84c7c25a3814a99d02c4de429c064c1761ece731c5f052a45b5338f50a70100f44db226dd1c7e9f3b06cb02e591b8c0bc72719055686cd81c2416ae2c9e0a54ce214537814e014cc0a6a050f8e95c9c7e8e1a470da1c391b2c06cc06cd836bc1b760dc6037e01c200e2c0dbf06e5836dc0e42193006152185117fc0f2f0200a12190c88a9b255e401820199c4e4242a481584105484c2023b0af4c09b489464839475f02ab26986264d38a82da84e3b46cb4e3586e301c5832601aef67191371ce3442d5c1c7e46892581040145b5215200a920b964415213081334136a090c8b6a432221660977e871646cb038189b8d365e090c86446701aa8359c2c12ed626f21b990b300d9623cbcdf68200a12190c888e1a470da1c391b2c06cc06cd81b981c0e072104db226dd201e84be02cc020a9153ee8f29bb24e0066ff8e1aa6fb236581b8c06e6037e026d9136e9f3b0261215263afc1005090c8b6a4322238189bd6854802a482e591054cde35af5048645b5219110ac48ac645ff02e599bc2cc7c42cc4d8a8200a2da9136c89b765e602f1c178c0421899f0b6a438021c050e048d9603660366c1c340dce06fd038b80dc809b644dba7cec09848b9642a4936a42ab415226e1c26dd8ee04d8a172d4dac0a5504864295219119ad68b2f02cc016640b340e7b03ae024980ca007ea47dda2a3c9ad88be626bb136719b56c784429c47cca6d1a365a6cbc14a916d48bc702f0043250a7018521b5e0700038301c680ac4baad05ff4bd9a6bf9365d1b2c070023d6cd89829522da91c0c0e1a26c502e5917fc05624380b1e5d0d98053807174bbf854f476d8200a369c0e000706038d01589158c8bfe0228210823c2c14a90d948d9e63c2236581b3e0538038b0387e5dfc4a5110f6087a0365236581b4e070002b122b190c04114297ae3c5a97ae4c9b268b83c3d0eac07dc4795210050a54860214e9a227c113c236726a88922c9a80882a4433821685c28a39d03370b1fd329c097e44070bca02f7017a847629a88470d21c39475e0c1e06cb0366c473a0dda0723836dc1bae07219a6704014243214a998f84b4712458925025da882a4497a14e008b4239d3e4d2ddc079521215090c852a43010a74d308ea5a1044f8168014760f3e44dd824bd0f5086604a13a251c47e0061c025c8247d0c78851a06bfa8f2c5b79115299b6078943a502a3c990688672687a2f2989dc14a94928313b51ee133f50a6c053803370403d1c7e8d96038b01e050c041a2b461333119172e65d63e4c87164717236580d9806ea071f8371c1bb6070103c0a12190a548c874322218087094092f47832ce74988ca1df05cb912b55bfe168a062b018b01e0e864e452581960195e85aa66ed052a65c6a2f982da84cb426691320c8c7e85388d170b6a43aca2a3c968e0556454d02a78172c8b97265aa77cd117e0cdf4338a33990ce8cbca4338019c819ce0cea25d62343c1abc068606c50355c18b60aeb98f54c461d370867233f32d1c6276a3dc2655060750e4086cc07134ca7838b236580e240e9b45b53311943be0b972256ab7fc172c8c56074f22a780c128f7608028486444381110088c0e57473b239bd151e0be6264322ff80c000b6a65a3865d4172c8a9e056d2381975fe381e47882b1e15bf2e3284f41fba151e4c6d45f305b508cfa05566638935d8373259eddde41215190e858c50b70162911fc091f42d60169a13dc1005090c852a635c8b6aa61a131a884f43c7a98cc8bca25e5077cd89dc16d116d48c874b6a01559968e0a9a054f02e59172e0f066623277cd19be86714673219d19794867003390339c19d44bac46bf835781b140d5702ed02bac18ec858a430f10508242a16d1190eb13b51ee0ce74975885da063b2187863ca864e4338016980d0006b0035912e842d8d2f5e617413a89738169b18680c19d112d09e809d404381ce70f5fa607a5f452faa8be612459308c0ae03f1a650c852a429c019b8201e8e3f4390a36581b3606e6037e01c580e1c09b7497684aa84a70055651aca1528cbad1d265c8412150a548c874513814501454073103a883b680edc0f7607c383e3c8b948f7f463792fb40f7cc5d502b812f841ef4878464dd8cc8d0a70100f637803ced09d2136c4b8eb001c69f4a4d00a54cbe103c2328d5143e07b0462f07df965b0869a50b39df3827504db1421620af4b500d3ea13d0eca85b521726232423aa3c2c3bfa5b2d11e4979ca09e46b5a35bd0ce006760340033ae1dc52f28276ec4ee219a2daa43beb7fe19be8ce64675a19c019ce067606bf836281adf12be0b62a3e10d653a4616d5052a65b2a287c3b6414a90f1c8a1f0f7106b246b3a19c019ce0d6b06c381b0487f4a09e89954b9f763b1a840aad44ca0b8105b447ff817012ea82f3e0b688b9a02e6112b51974858810bd8d8f90b7848482bc058a828712e702d36c4b219be8ce64675a19c019ce067606bf836281ade209e895f44d565c60f16863792e300f1d2e2e143d1a1e0a1d2bc297028a1a074d814a9970a84ee88e14b3288e1052a427702f9a5b152dfd95e0ec7696c48bca1d65acabd89dceb2d53848ce7035921b040ce00d878b4b040145b532a4c96c484b404b7025bc1d1e0ede03b803bb81dde4b6365b2a15ca5b2511383b3527e826d51648773c100516d4cb51453b829f814fe0edf03de01f440fa44b5622c90f9b82b901f310aac86fc64fc0dfba5a62393c0e540e6b073d4687a5a02233c0e900754075bc687870d21c391b2c0d9b038b01c84201e7c9a96728750076d83ddc0f844af024688785a598a16501d6c077603e812cc895e03c5a09a51fea96052cbe09a52a6e965684d2254a83d5a54dc3d38963a8eeb03c5284e90d648d6743380339c1ad60d1f0360810e02df49b2e0800cb0d42054afb86a5835780a8c054e2583cb0b8200216d1156c45925890860b052f204b68b890f0643b54af08643a31d915f6862c20990c87461d818e00c9c85a616354ad6257192bf51d4c30f60f0d4af7257d2c5083a4d1a087596b2af63e1040042da225a812d60ecb421c0a54987a413a88c2a4420466fa339919d686700673819d80d640d8a06b78827a30f416d11dd60f9f03c5284e9882a86b246b3a19c019ce0d6b124ca30fce22c12150a548c87426912a5495368b2a02cb01d681dd6048a109d21ac91acc8d67435a219c00ce40ce706750337c0cf20d5a034101ae40d820cfb255483f1d1f74cab003f4a96a4660a8538045d12aa0201ecc160b688fff0310112c00c788c7642ed0bcf855b4aa0871fa1c851b2c0d9b0373036680e1c12ed1e5d04004ef98241d090888de5389040063a4a1028952c8ab6945d45921d5d0ea607cfc7fa820021215101e04080204821fc088004410247039380e520732073501cf0091049bf455b10fb41cac8e5e4295213481cdcca4442ba119f40a700a1f0b6a01cc194b208c7427481cb11cb686021d87a64c1478807164717236580d980e1a036801c448d19297a0d000d2e06bf8241909ec89fb18ed073a45478e12846ce889e557d0c87467ba19f119f48cfb4338019c819ce0cea06c381ac40d8206b405b322d9d9490865a5be50c87432722cfd198cab26946a48d1473722f980ae844064807a38fd0e428d9606cd81b981b34070e0976872c87bd22f9a32cc219e4f941c858de08d9b038723b18200212151ffe08cf0234011a411ac091703a803ad81d760ebf43b10201c080c090f2504a219c0a548eab450f0241917cc0574233e81a012da806700357118fd58ca053803a731a2d151e0556454d10ec850f012050d0086814341219c00ce40ce7033d019e419f40d6705b322d2c089464ba0dcc967b56710d9606cd838fc1c5e100f02b9241282952321d1ffe49e546158325c0c980e8603a203b180ff407fc427748d187ff926e1179404d802c9126e81ffe49d607fd01d080ec007f8186224a512002c39617cc0e6f020021215938684400220812380e7c08c6467ba33e919f686700673833a81b0e06c1035a493483ab01f841f7448d291a304004242a1020091d25ea1ffe0f8b45f30f7a829523ffc92ae495d24ce126b90ea20f8b47c7813ba4cbd26a10e900754075b81d7891563abe163c280324d1926590ff326860a5484ee92cb0fff077d81fd01ff4c5871f9f0a26076d83ddc0f8407c491590b1e07ff926050e620eda03dd01f041f0e0f8b43df23de98baa087b094a236691b360721080792609166e209916cf33051eff04004242aa00c92f28408024701cf88b241ce292c092944365236691b3c8d9606cd8367c0e2c0721070f9259592d08bea03bc83f7c8b0e3f2e91a285940809110387ff83bdc0fe40fef22c787e687dd03ef88ff4c3120e540e660735839e81cfe48ab0e734955058f493f8243214a90c888fff051301458145c0a2f028c01cc81cce0752076d83ddc0f8407c407c501f190f9204940653013ba45f414a91ffe4933443f839380e780e7e03a0a3a1c09dc467e1cdd0a1e8c3d0fff249403bdc1f160fab03f903fbc61d0176d0c4811a0a343414a909dc48da248f124650b280e7a075b81fd08cfc3eea1ccc075103e083e3c8cfc3dea50064914473f81d780ff323460802848664802221c125c072a0745039bd0ae80a1e0bb6862408d042dac073b22d9d151e0e5a459b018094ec523f50e900efb91a304854243323710ae848e52468a24ac143c176d0c4811a085b58075945b322d9d151e0e97459b01808478816dd444702319129c4cda1d8e12945862a1b2909d20d96079ba3d1d0e2cad8a0eac07e191a30740075f1234d0d948d96038b015c8c0e44a507df42f987df412190c88c7fa428b028b8145e0518076d83ddc0f8807c8024a032988b9e8c6f066b922b1917c8be61ef748aa4433815c81ef69294443b01b291b2c30c546ed01c5809d20f2643cf21808284e902643050c2687bf22c7a2c942c7818de0572243aa1b291b2e8d9e46cb01b301b3e0dc6037301bf00e100716036d01bd00e380e1f11d883ded910c052a45b53221d0a90054905cb31f310a7009b744db213090bc20602184d0b5734a3052a45b522bb8151e0556454d02a7c759688fb06738355815d6473303d8a287c0a0c85e218d7052a45b523ded17cc48494284814e0143e07a643d8b217d1b2c0e1a234101f01151e486246fda366d5aa5209111bc269d777b040146e301b980df807160615264c017fc485204152130809b484329001082b02a4920480aac8a9a1d65b1ccd19ce0d5615d7040145b5228789018881a04158152490548e1a470da36580d9806e6037e01b680de8071c04db21559178e0a9a03d33204811f60c6b1d65a141819ce07b146ab02bae399c1e999024482446ff2367c0dd31fee080085b445b52155915343acb4673833981aac0d5f06b70103115d608f602c62316c0b808b97269b040054dc8a6a808e042ec54b6040c8200a20a9900a86e946cf837f8153f2002080289b6421911ff40df80556454791a083e0436581c34438e1e4d0486432231d25165e059802cd01dd80fa007f007f502498125444d546378335c163c16ce029522da9143c0fbb63a5215d08f6c8538050f83d5d1ed6c7b823e811dc50e00870146cb01b301c340dfa0717015590c288c2a42f0106c854781fa953540470777b040145b521b291b3c9aec46cb0367c0c040bfe06e301b980df80716070f82e590c2885e102f001369478a155a2528aa7935d90fbb63d624a510d948d96234101c000fd48a8f8ee306020ac50401429531e108f0e478f041531e5c158c8421044b826dd0dcc8dce5d2ba36580d98053406d5038181c3406d48ed907004380a36580d980e06070d037381bf44afa0802881a054f815591bf4c757436602ff920a42a3c8d041faa0c52161216d48b570365236791b2c0d9f037301bf00e000708070f826dd136cc77005cb22f1c0aac8aaf45478b27953c856285b522ff8175c158a0c122b5e08028b6a42b122b190c040bfe030701141172c8adb440d010845336117208028dc6038001589158c860205ff010842614100516d486fc46ff236581b3e06ca070d01ba4748e20aa190e864e43161054a2c387e48200216d18e36853c053d029ec0a7c0fa607d702dbc16ec45c946378335c1f2e8be60b4e014a98e3a472f450f81ec9759688f706738357c87643ffc143c465907cd260b02fda86b246b32359d0ce00672067381aa00d720bcf031e2b47d6318321e10ce479e14343d3a163e46362385219a419ac0cd7052b8296814bc0a5f226c117208854943405f302b983be6adca0a54c6e9226c1172084f4442a45f311be10ae816d4233e84a508c7e8a1f03dcaa6f94d3a32af4e2d07e854b58c4842fda86b2433801a108bab13d21c7e872146cb0366c0dcc0d9a0387438c8200216d118de46d244b5025ac096c07780202016e016ee07714911118990ae8467d094a02878537c8ce7069b1168058ca3b5e0b688c87634922fac17dc05b602dc81f798c260be607e5215d02da8467e050f01005090c852a45b531a741fac935d45478155949162494231fab1a0153c0a9f0537814e014cc082a4f9321c591c5c8d96036601b641b7c0e1a036801c040e2212aa05cb2aaf917fc044e05d7a24bd0afc69728bac0fff234b2337d0ce006b806bfac6c87ff877cc52c41f6958d94690455b4587a33891a008ce685098d0f0aee05ab87c991c5e997e3e4946828cc72dac05b322d9d169c4cda537229aa8cb10867050f467c894a25eddcedd19d03120176d16d602d9916ce932418f807a8889b9294a329b19b517cc23b1631125ed8387519648c44900f471fa1c851b2c0d9b0373036680e1c9dfe4ee029be534e8339c19cc1df316d60724416cc933616cf05748c811df30bd0a5ea05346932416cf0fb745f3028788c90100f2324aa6e453541df3217607a9993c8fc6871fa1c851b2c0d9b0373036680e1c12ed1e5716d412458a8a9201e8e3f4390a36581b360dc603732b6682da2321d16fc0616061702db80b7444d946378335c25ee8670066f828783be6296231b30ee64c160c48452f316ee0fc00771170a3186cef9d0f7c31e431dd886e18f219be8ce643380339c0d64068642b50d7f4b502b07829522ad88c0485090537014e00ae004b103ef3181d09a4c3ca622095021e2e8be602c9117ac65a23f5a09620b1e22ff2134987d414a91e2e84ee050f01f7917cc057022f583f598bd8c5f1494a25edd968ccb4509d2100f43d0ab62c3cc4eced5ebc10011ffe0b37085122d9d150e06b246b3a5ea10ce00ce7066f81a080d7206c1020622f3c0c78842602bd0906831e218803d6428780a18295547ff83d6d1dad09ea84f43e5a84f41d920ae1164a88d4fc0a2d36fc0a1fff139a84f41f6a1ffe04b4077bb09e877fc10010b68881704b5025ac0e50040402dc02ddc2fdac4911d65a1ac91acc8ce70338019c80d3006a4035c835380d5045a262d2116a83b547d60242c321d0c400c7644f5a18b2234470ec643c28683b54276c7674287861e9167a11ee0c5e0a030c8747ff82f3c151c063c463ba18b00c9c8b3b032c81571631415668b1e87290747c54a87ff9161c0e820ebf14b58c4842fdab0e889ef457c443f8393c52d631210bf6a1ac90ce00684227a2286872fc14a989fe84d20277114488aea8e878a95456b47270a5ac624217ed4359219c00d0844f4450d0e9ba2b4a39fa2a55157d1cd4296b189085fb50d6486700342113d114343d3e8aac873c14b58c4842fda86b2433801a10561113d28a98873214b58c4842fda86b2433801a1089e88a1a0f4d454507370a5ac624217ed43592287a27b42f98884817fb190b114fd14345f8a8a5817ed62488eb2d0d648d664673819c00ce40d5606af81ae40d080d4e03541134015d60acb02acc4ac8200212150a5484400220822188a36073a6291214e1968c2b98491608c7427481cb11cb6c4dc81c105b4459b82d9d1acc86720354035dc15748a8689dd04004242a11a008d208d602031137c190e8906434021a09517406700673835280d5c0d8706b391086058513cc143c44fa43a4a10e19974a5ac624217ed4359219c00d083b835e2304004242a1100088243f01cad05c042da2231d14b64471594521768187631da0edc0f8b613d07ca8200a3ffc104c44690e850a1a1d35248821c721b992cf6e93284f41fda84f41ffa84f43fda1dde0fe6613d0fee8295309e809dc3c7a0b9c25ea0ae0ebee080286ca0389020a9133417923042321e09a2136a623893b7466fa339919d686700673819d81afe0d8a06b78827a2594321d0d0c8d0e4673819d88874a49961fd21b18c0fc387c81ac31dd623c18f2187d109e18eeb1410c7932510b6905b44643b128018ec863c43160316c0c9c85c0459d817f017361572090a85b44643a3ffc62820c7745cd02f3d63ca8bb6032c816294264410a88f2448a413d0d874363219c00cec06b20687042c8bf6c1215190e8d6b46b7219c019ce06b206bf836280b628b4e02d30247d0c9c8a37061d9119863b41a191a1c8ce7033b035b84932c43a43633141859bad7ba23683c1914343c7a0a1c0a171ebf427a1fef31b52d37427a0e8d0a360c9d169b56c1059c88c743988657427a1ffd040042da235180d5806b206c70a7090b628cba42c302bd90af8883605cf02adc2a3427ad53ae18f20f00b9df21cf8e74e1ecd10e50a548669066b8295c14b40a5e052f81e012868077242f8910f487b2851003b630e2076b42c981dd493b74bc10d6e88210a1b21c80ed6861f818780b688c87462d9c388242a19600b38184742d8a2fdc169c12e4123f0fff220f0fbf8972224685430af687ff90fbc3a0c321d1afe97f40d8317ee16cf04ea0b4dab8fa13d07e2869501a65e29c321d881c064e4316016980b6286b246b3a19c019ce0d6b03608827863bc361d1b1486700673835fc1adc43fa504f23bd8200212150810040902200110487de8c6f066b90fd587ee43ee1cad05b446b70afe924cc15c087e239ba87e00e56473730f7879201ce20a1d0fb684f43a2e0a1cc48e09d408c7467ba33e919f686700673833a81ad60d870360892650d68209e18710c7782b80c858118e88c64433c067863790e98163e43be21e9a1ca61d050e8108028b6a425a025b812de04b8074781db80ee00eee03bd01df8081c0410026c812c00ecc877261db90ee8773c19110dcc8dcf5d0806e8821c015c21ad44edd788d0ec009b20766450d90e901dd4b6641d9f0dcf43742366c0d9c37dd4322238bc0e4206144f890c2a857301dca1d0410e009d417b51ce70ed68258c27a8295214240a22051003b321db182943b5a1ffe427a03a083afc1dee0fab03eb02c7e1c0c13a80870e66e0a5489da8707052a44eba5c383788379d410c295c14b40a5f0a1a04edd34444bb04db50a085b550d0c86d08ade21bca13a084fa84d2050dc37287ff90dc06188c337078d2286c09d40fff20950f5b829523ffc0a120511078d23d6d673a12a4860d30c461b210d8d86b44f7686b509f60a548fff089690d681e3485110ba104a2086b10d3a143604ea57b10fff070d21c391b2c0d9b071d01c84712c0f6e534ea71687ff90a011eb68d960286038fc57b09c3d4274838f982e03d1a0a548fff043390cd41f7e84380ef9ac6d41e3487e64288815c417ce12883d5d052a4537077cd08700fff18da83efd744c07e642b8ba2187ff81fb10b22430f427410c84745a1df3213ea286d5ec50c413be6845e045f8337d0ce28ce64338019c819ce0d0f035901a280d0c0d8a779117a80d674292a14c427d829523ffc860a8509028883c691eb684380bda813a9ce743ffc85cc42ea078d24f746188c2f1456f0e8811b2c0e1a217b03ffc0ae035d00fcd06fe46ff21b381b3e0e3e84fd0fff14d50e8b43be60f5b4238014302424286c08710a5e2f501ace85270867216e22f2827ba8a1b0bda85ea0359c25e24275429287ff90a601e3485b447ff83efd252886ca46cd236791b2c0d9b06cf838e80e420e1f03212321969e40c56030e03db91eb6a995138b223dc08e0339d0bda85ea0538486804340ab814583e0670033901a100d120699035e01a201a5e0d4706ad0f258854a8a56028d028d80a04ba541127069dd0bb8303e0800848542da2904509f0852002908247d25e435d1457da10600ba4151a143617b50bd406b3809d42bd84fc8103ed0d0086814341219c00ce40ce7034201a241a760d8703440345c0d3806a07a170bd705ef8b968373038ea0b941ba60b9414a91ffea73a664e193a0802852a45b52337883fa8a77053f029fc0a800e6a039b03a9c1d540edf07bb01ef00fa207d203ea03ea80fb007d9040f010441716423221009097515cc1f320a54c24a0787217c80a2242561d0a87cc858d89df00f988b2607cf2a6a83be6112d0fc42296c7e042b521f3704d2211a908f10a120f4f43e6308e815568dfb46cd838bc1854c0e215930f9b83e62e855164c0b1b07cf2e8b4535503ee0be21f3219bead8319cd0ade029521f310be2420407872144409dc3a15458d82c980ae00f9b54c18acb048ea886703ca212190a5486446092218080e2c8e2e4d22a36580d98089f06db038dc0e020e160497a69380ac49a72432022cd8193c0c6e47a7a292c0a18339d201b3c6c8269014a9840089db0f29057003ca2d67c7cdc14a916d4864460c02171817d405f802fc817e817ec0cab073f01d001d760ebe03bc83e1c1f4e0fdf03fd017080b880c9f03291077114dc0a6a028883ef90be20612471721b31ce8507690be23efa83708b1b0200a2d5c837e8ade02b8018451f7c8fcb438b238b9164c0d96036601b281c0c0e1703808385834e48aa602a482b6915ae882a422d0b5687df22c981faec0a51d16877cc53947e220a549414030921c591c5c8e2f46cb01b301b3606ca06ef038dc0e020e3606fd81c780c848c8660ca2219c83320fbe494a106680f188fcb450d813a875e439ce1eb50574832b0ade02b803ef91f96b7520f330fbe60c722b780ae00aaf4b3e8fcba0c583f2d26ba18aa163e31b518908a1303be63aae0896831b90f44c10213c2078c9d74a17c482908594039e039ec1d6c075c03bb01f040fa007f007f503fae0b7426dd745c26da0d9c06e84b87415115c502b9873f2859120b3277cd77e2e8b64f68415d60aaa4a5182b417a814e1215c054ec1f9282aa9dea20aca14307abc5ea053848570158487e4878b2286c09d439ce1eaf052a4284814440a200f1647b5a3d5d09d4043876110b6a43223036d18560619030d030d81d0e0e8a03b103b1c1df60f8f07d781fd00ff20b86058f82b988244852a42b803f3d82528509028881e391ebc84ea021c09411ce7419010e3c8d9b071783cdd0a5489db3261052a607c83f3d82020c7f471d238ed0e3c8e3e46cb01b301b3606ce03650371c1c1c0e2f037401bf881c20fdb5d168a6a83be6112d208101e390a2204ee094a026dd3260e82a09d4ab0e164c0fdb60528e8b43be629cb3f110a1b09db9f8882952a13052d640eb063fa1901164c0509028883f6d0f1c8f5e459b84eddd81c14a90e3c8d9b0717877cc755c0f47479ba2758a8c410e1d82c15d1cf641005252809b744db21328b5b41001090ac088440b011a008d2046a046b0245c0918091a03a803ae80ec2080702030243c122c0b1f0643a2b98814840ac42b81029d0d008681456f819c00ce40d4a03570361c1a8e0d5a2058216980b58064e6055215f115ee86210a8d05b4458ba935458b415c07575029d814a07584593093e474b424190a183a6a7486321e0a5485090288814400e92874e448321a010d0286824338019c819ce067a034c8361c0cf20cfa09d984a90087004ea20460ccb905e415c015be044a022b405d8200212150a54c024443f811000882091b0247039380e64073e074302c7c80c60e564288813b815cc4072494a29220396477a880ce406e42b840688463a33dd0ce00d8709520c85854541ce209d2072c472dae930805c14a9143640592029a14400e60843802750118922869c5a15bc0574021c01ce109d4402608c504380295213a808c48cf7467d233ed0ce00ce706750361c0d0406b409520121180648570039c300fd13b61cb23e4ca983038b236581c340e3f0e1e81ce908e0397a190e8b4a02d30854d12a414a9190e8b6745b3216980c9c859c039621ce913b61e0745931c6d867ba555990b41215190ebf60459502cac0b2c0c9b073d03adc1dd607c207cf83f781fce048a0647019240a548b1f1fffa219c0870078a4288813b8800c8ade109d21ac9282077ce3bd4400315150fc78ef9a15c019be904a4275052a42da2fe0915bc39a50be92ff190a120a6e0533029a80a2205101083883503e4ca98303c525be81ed48f56438b238b911ee271646cb01b300d0086814683238180e080e1a0389038fc1c960e0e0388838d80e4806700339033a8578886ae06b5835680d200b26058b22c5d4c1487e945dd011c00b808b9a0af9052a54e48ff0913b63cba7f7e20d41e47878a856f813a80ae017d24f932a60c0e2c8d96070d038fc387a07e9504c881140b628a57052d0fe150ce00cdf069501a641a9406ae06b5835f83f1086814683219c819d406790697835680d7c06901fc783da911ee0b17458b231580c62064042a721870131626a90af90400427c813c0403a88df02be22bdd0a88083704f5062483400121108e03d5a0800852a509d21ac91ace86b443380339c19d40cdf0341033ec4e2c0f6a42880fda80f148a1b0483a121111ec040c441785be8465414a909dc29c9104c81fa5164c17421443a71a42940e25a7ea88a26073301d440a54b0ed4288813b815cc0792524404a51d22410010b68bf03440b825a812d6072a03a403b6c0ef00efa0407016e016ee3f3d4433810e00a548ecb4288813b815cc3a441d9d052a5f9003b2d0a2204ee058f8fcd01dcc85747921048542b80c484225a2716152b25fb51dae8a5b027481ac93922048443b4219c009920684048fa11b851be1dd209a40a1b058f8121561e884ea0347234791a3e869050c2219c00ce40ce70675015c00d080d8706bb81af81b1e06a006b383418254809074e4881211318086f278c8fbe20ae0398d1633aa1302548f78a08028a9f0553020a9113c2b2a163e08ba1f100fbb51cd6075407bb81f397ad807864ba13bb48200a12190a54bea842740297c14b604e902750facc7da08412044381110088a049603a2039d91cae8e5a439725b20164c051109c3093e532600ade19b5873985730fad07d94875203e02f21d54bc1005090c852a5f1f814a97d7614fa43c4a9220164c251145350d1682fa233660f11052a42888e7dd164c079643d029221ef4c1f21f13414a91cfe075e03e203f590f3087a1478ba2c980a221742664d052a42da2fa491cfe075e03e2016d80b720fd6459302b987d340f1742771e86850d8bc7c7d2c24f90f31052a428801ed973541eb27cbc84d2050d8f9847d108ae60295285f073b439ce0f5d052a55ec22b787cfc875203e02f21c1e4c8b2604eda57082952f9e513b627b41ce707909ced0e7385b0c8570074d814a97cd88a6a03d4a1e410f54a0d40593345a9f3403f1949160b264ad91f2654c181c591b2c0e1a071f870f43d541d104f6839ce1cbf048642952f94d092c0e76472ba2c980a2204ee05730823472d414a97c8e875203e401f01790e078553da02c9809dc3e03456f2570857301005090c852a5f130ec7474443e39446b811b00922075943a521445cfc414a97c5c07894593094450a120a6a16c325f4541a8345a0f03052a42888e7dd7c068b2602b80e80054563f1a0a548ec607ed23c6d164c04ee73ef052a42da2321d15dc3c8e1effa16f80c2c0c2e061781860192c0744076302db80b740ae61f008f8281e3684ee1d113e09850db9a9829523c6d0a223e0342b80f2407e749a842fd2ab060a580a5b3f2305b44643af60116f40e7f03af016d80b72064603240f68815cc052a5ef083c5d0a2204ee1ef3a13a40f3087a1488f0e9302528402e79200fca42b80adac08c8ba2b1195052a47ff8134809d40a1b178f87e403ed220450fc422f380d0086815350ab898135684d64338019c80ae00986033d019e41f94a14b0200212190a54911e1d3b87c99481207164717236580d9806d906e5037781c7e0e4b06e381c900f30860203d627844097407b6420621440109404c4021406c002d7287a159e38118911f684a904ab81831572c10011ffe0a5e052f85ea05e3e1f900fb4881143f108bce034021a050ce00672034201ab81afc067906ad01af83e200ae607e52f6101e2eab9344d5a135916bc7ee60a548511027708ee0fe5410010a5485b445730f56d0a780a7b029f039ac0ea80b6f1eb601e1909dc3d6f452f0297d6bccf5981f34a0d47ad504ea050dad79829521e190a22129477bb0c8747ff815c0166e17ed54df242891acc8ce703390356c863c9ed07aac8509052d81431d0441215090c852a45b52321d0c888b570d6705ea03f2029c24fc4215c00d0086814341219c00ce40ce7034201a241a760d6b06c381b240d100d17034e035680d403c961e858ec7479e889270757a1d293e4ca983028881c591c5c8d960366038181c2e0e1a071f81c041c2c0e36039203a6d6a9204701e54016c574d8859c059d0eef9193c064e448fa114408a80b56052381d310a62860c028c815b979888a9e2131048542690e7387a02890e05a7088840b62853142ce051c8242a321d123e8b3a02370f1b10b4c064e451b814c51276888f1d8025bd8200a12190a54bb1d1e72a221c088a0e57439ca3969566c851103010f0c1445a4ed20a54bc9803c42841c41a81f2654c181c591c5c8d960366038180e080e17070d01c481c7e0e4b0380838381c2c0711071b01c9079828a6605350af111e0c8c7e02380f3110c041e06795005b153203a6c820021005090a864445ab83c1908e035491e54016c574d88b3a1ddf23278123e8451022901150128e040c43c122d581056060c0d06882a8242a321d16ae215705a701698123e864e424c0d7450cb00622044702d1c15f685422dbb052a4288bc948230022f9de44f240491612941d220f2b91dc04a515154399c0ea40f7703e201f204f683c824295214240a22078542753b0c82952f1dc0f0a84ea050d83c995b0c89db02b803df94a8c64c20a5484d202770950978a40d960bd401b285384929402b83b8293da016c50d648d6743380339c19be0684621d08671ddc22b7878a28e6703a903ddc0f880b1f1e2c810e03c2c14a90a2204ee1d8e22c9877e21f0213be14060a181e9a0802848642952f074780688d7023601d500ebc0ec6024882c7c08bc08bf021c077cd0e948cdf4338a33990a2204ee0338019c819ce39f8068781ac80d14068606c50ef203acc11b848342da95e301e0744bf01c591c5c8e2f46cb01b301b360e1a071b01c794ce41001084c08fe058701031105c2bde1cd60e7f03a202c7c0a54845e045f810e03be68e57466fa19c519cc85110277019c00ce40ce70f78a343c0d64068a034303628164c3bc81ced052a5dfd015c008703b4f459301e251f8c851176d9052a42c70ef990a12051102880efbc77e284380f0d045e045fbbda82da22de81e2e87b643d624edd11ee04700efe8cdf8295215c008bc08bf021c0ef7477b48fca5db60f17829523e6976d81e1a0b688c874ef9a337d0ce28ce64338019c819ce0d0f035901a280d0c0d8a1de421858185c0c2f773f04854643a4a90777c05b145a701698123e864e423733279ddd0485847b89068373259f94c9c2ce8314a86ba77508e6b03aa03ddddd7c2c980a548ae612a02e6915c1c14a915cc043803c32144409dc3a441e4f05b44643aede50c2c0c2e061781d101d8c0b1f0242a14a908701df3478da337d0ce28ce64288813b80ce00672067381ab01abc068610b70247d42d20fda459333748200216c125e4847902542241910969ea2636a77ce0a548e6703a901e151efc8f264288815d03bd4a83676823b635db9010e076e6058e76db3b530a550b1b021c0edb50f883a2d3be73b6b3be704ee5457052a5d16a39fc0ebc0f1747e52144409dca8b208701df3466fa33990ce00ce7035901a181b140ae61daaa2c6c164c0fd64d15052a5da7a1d480f0a851102773b4482952ed2514dc051103c4aec043c4414a93de284ee03c4ae8843c44399c1efc8574763905b44643aec7d17d60bee02dc8121508681df3458f8337d0ce28ce6433a219c00ce40ce706750353c0d640d4b0354835780d0c0d5710990247d2ed40b4e023c815380b608b16459b8aeb8ef9a2c7d4b5c4f4029542da9746e3b0e44dba38ed1c7c94a0036601b381b8e06fe1d0522eb82ac47c90c984e8812cfc7bf20a54851003d8a1e9973368a57052d268882750ebc9bc8c16442f6aa65e420e4d764d9a5c161b2c06cc038b01c80c0ec164452d61df31d7902cdc0b220b6754b58a1316d6419a819ac0a57052d0297c4ba49b42745a1df30bdab44c858f814a975563aca44338eb8909dc3c3e0fc20eab07bd83eec27ba07e00787a1d580a548511073783ee875a08ade0ef5015c04bbeba501f6f0f97073703de80ee207de4efb0d8a748b052a5d5ea1cd01cd60ea603aa03e7c0fa00fa607d703ebc0f0c84ee7477052a47bd81f840eac0e6f07dd81dc40fbc0f7a07dd039b81d5607e00787a13b970a413a526742a5c112e2b1a09a407de07bd03eec0ee23a8707bd83e5c1cde0fba073703aac0fc03a6d021c013a8561430b5509a0232908c896f604550229c2c6e25bd43380ea3542908b4b534704004242a103142f098ef449ba5dd856f03dec1cde0756073703aac1f2e07e107dd01f8074da0570027503edd143604385e4b0db646dba36e91b2c0d9b06cf81c580e1c0e4652ef06021e5526d10a55048542da2321d0c8885b1459d01670123e864e511081984195e8e3f46cb01c580c2286050cbaa3329172e0c5f0b810b6a43732ad5c6e7c1215449c091f422a1392838b2ace01b2c0e1a4f0106e646e7a36581b360e1a25fb2d7a172d137f456512a4537d23b863eb06804341219c019ce0d8706b384a90c69c217c2b643e5c1ef6077107bd2e1483732373d0dd08d9606cd81b381c340e2f071f216692dc8b6a8673285054dcc2cdc25cc044805b3a893d9b9c3ffc27ba0f1e45f30ffb852f39da95c192b38200a1b980df81ed044dba26d90ab08aaf470fa211c0864443a0c888aab437e237ed0dfc8d9606cd81b381c7e0e2f071f1ee88200a8f142ac43a6c1cbe052a5d01a13b8baec2c7c2eba87a673ff23b82529248b094a0a8a80f52b1b502b82a06954b87ea85931d528295214443de29f08252939ce1eb70d874363219c00cec068006872f1189aea1005151e19e40b800b0782da23ffc0bb2303a44bc32be155e8558454f92e3859d05b1829523ffc0ef88cde0f01057441a90cd6052b829695b9411f0254434a80d3209df13fd05f10ee505710fcd051a123f30c30f3309db0f39052a42da2321d1ffe399b461581858185c0c2f03a203b180efc07d803fd02db80b7407fc5cd08e68c0ffc8cde03f02e6d116360b261cd48fda829522c7c30b439a907ed23cd913b639aa07b7a14419ba47cc138b43ffc3f201f7d4fb48bce9694852a8537311082c906140c6cc2f280fc085f103ff2164830a031de1ffe33771c1603fe80e84076003be01f180fac0fe603fc03fed1f7e8b1f72fd04004242a361d1b1486c643380339c0cec0cf706730343808c892e604652c2bc48fc10010a5485b445b523ffc43be185a19ce81e696c4a395745e502f5817bc2ea7026b2982813568b9647a3225d809740f6e44c30386d1c3c85c04288029280d9806ce04c701bd01bcc040c42788337d0a0886705bbb052a47ff8e4090a680536029c014e445068cdb071fa1c810e428e4646cb01b301b360d9f06ed01bf00e340e3a06ef81bd01b3406f20387036e809e230ad03f32b61972388adf0593018f80fd884700bd40e2f03f202045024223d190d0086814338019c80cf406840344834a819dc0d2f06bb8363c678e38d207b728a28282c100516d48fff16c322b7c6ba0b9070555a2a3c0a92054803f6220a9172c862a1c5e02168085c064147a322efc4e7c100516d48a9f054f0e0b841541001090a85b447ff8b6190ae00adf03f32e2ec0fd884700bd4012110d0086814341219c00ce40ce7066f833bc0d0806890695034ec0d5c0cee0697835dc1b1e06a01c5e0e34809e038d444bb012e80b80840c454d8263811ec26c44216225380b4c6fa20b68b7fa09ad04004242ae30d14ac051a051b0247d300a04781126222ec08a4040c425d0b09441d41215190e8fff1208a5d184442052167df380d5d4f0401429523ffc15dc0b2605478e254710c8a6e04eb043ec57060f464555a15615c660a9f054f03db9105493fe020f0e2591c748e3b46cb01b301b9406f106f381c101c340e0e0278890810aec1ec7160f140d0c89052a451f029984822ab83028d028d81556ad1c454d07245589086804575a19c0355410050a54864447ff8e12c1edc851009ff043ec57060aab42ac22a7c153c082a444f020f870a2386345358e1a91c348d9606ed038e84bb486424603940a85b52d3c9172c8e3b460301b301bb613860a548644453b228ec195e8c670321238e91b2c0db606e5037780de20de70725813c448408c1b5c9f0def437ca36581b360e1a038f34f29c24260a82d08227c565416d14d30a716447b82b7c0d008670066f81a101a9406aa035702bac706c8bb60f0c2153912ec5056090aac4802c62247d0c62051a0f0c225d9b2442e59180c976a0a54b7dc429c829b809d809db1c1222b9879543ca91d9e382003ca381f82f8879c879b81e640f388b1f10ef861681e4c0f2f078fa3a5c1cb42bee15ed8ba9d1e56b80d03cb22c99bfcc16d108e00484434021a055354867003390b8cc19be06910693834a80d780d2f026e013c06aa084ba13449a938200a2da921f62b8312a022a3c33c80aab441522a78107c083b134c2b8cc0f2293fe1bf20d3c9172c8e3b55e2a7818322238691b2c0700071d0a4d82814190a1c7c190a090c852a43222de450a2c0518073381d481dbc07bc07c501f24194c0f96466f03ded0be20ae61bcd03df96f6a07c042c886b3843be0f264c98218080e2c8e2e4717a36580d980d9b070d0371c1bb60dfb1a5509be829522bb8164c2570428801ec516d4b7a242e082ff8189e0c2a438b238bd1b2c0d9b071b81c7818dc31fe163e2698571981e791e4c95184301057ad861c14a9163e339d1b2501f01164c257042880b8143d8c14a916d486445ba6a1718171c0b8f02fc017e40bf40bf6065581d001d7c05c2064f83fdd19bc0fbe42f8818490e2c8e2e4717a36580d980d9b036501c041c2c0e3606fd81c7815cc376c458f815c134c43f2d163e04004200a14a90f32b0c345350dd49164c0fd74d392880808e0054202a48a9e13f2004844415222380d02884a03390103119dcd74a08028c86431522a3c33c859fe0a548b6a43222dc0d0b9005c9030c818680ca80e8a076383ff919bc07e142f88dc2d16360b2610ef861681fb684700bd407e40408a0f37424221a010d0286700339019e80d080689035701af01a5e040042952dc195a142c1f038b238b91c5e8fcf46cb01b301b3606020365036d81bb6071e0320229a80a202ea343dc2138811ee26bf19e38103109c2898b26c90c7f438f2366c1c5e0b1f079ba64c0615a3f3e090c852a43222dad5165e059802cc816681cf6075c077781f481fdc8cde07dda17c415cc0b1f0797a22e80802b6da459301fa94d30a04502b801f9132608602153b01c5954f08d960447022781c0c0462441521144153e15b20802b6c703f5211c00908a9aa42b801f9132608602038b27c9154f08d96041d8381823268a9f042d056c829522bb84ae0851007b5ab8140fc88a8f1b5ea5064c984100526ba99e408c9a1078107605824cbb8ac682952da69201e8cde071fa1c850f000fb603a3036581b360dc6037e01c580e1c07e2586f82b98163e21df0c2d0c46d26ce879c43010d2a82de0b1fe0800848542da2d9f517940b1f10ef8616809ac89ab44bb012e80b80898e02062337d19cc8670067381a000d0c04844483a236c13ce091f44a52411830105a28d444100516d4b4485b18225b812de04b80207010400ee48b1f19ce8b63c1d9eb669459303ba94d30b5b71b2e0ee7934c2d9980ae03b9e6cb80eea4c982acd91c5e889a06cd836981bf6043e26bb0485423808114090886804340a19c00ce40684034403b3d0c042b36521c022380ed2b5d10d788462859b8d6dd4cbc12154d10a65902900247d11b6363404d3a1a391a3c8d1f4348219c00ce40ce70675034a81a5e06a006831752827d013f813d4974c0903040142432d861104e0887022282c7c43be185a0737ad89115bcb61a615a07394b6a07c990e2c8e2e46cb01b301c340dc71a550acd872d41005090cb5b6420a0235c08d8081b040f812440eac8b1f10ef86168673a35b8455b015d02da826985ae601d6508e017a8024221a010d0286824338019c819ce0cdf034201a241a540cee033c81a201a5e0d5a06bb8363c19f406a0074ba1808326087164717236580d980e1a071f8371c1bb6072419fd81001090ab4aa0270a223808c4b5d116222247d169c045202d8a103115de04ba1075051a43ad0b6a42ac22abd0a904d360a548b260ea922a3c26ba8a6a074ba64c11c5c8e2f43660366c1b8e0ddb070703698160e843e462781304c414c2b4757cd1ac643c100516d4b598453f029fc0a82081e020882e1c6b460f9b43e62d698496c0f9e459ba4b7858d81644496a3e7a156c07cc42ba01e5132c419304717a366c1b4c0dfb021f24759a7702b2c6b240b1f16c3215c0795c14a9156c0572153b0891453063110185aab4ac3e4c8b1f038b238b943be185a19ce836580d980e0603820385c1c340e3f06e381c041c1c0711071b01c906954356f4593070f53ae48a6a57410796423805ea0090886804340aa6a90ce00672066f81a100d1206910693834a80d5c06bc06978351c1ab404dc1a83ad5181e3eae331753a13c06aa084ba0d49a31184f7410010b68840c445301310447e85d9490d0b6a45ff018014ce414a90b688b6a4643a19110c18353045fb82ff80c000b964657a176018cc066105278cdd90b80864e45a503118146c89720802848645ab8d4981054a9710c40222d8153e04902097040042da22da9105605490206223d86a280556454f02e59172e0baf42e0215180c3826c450a00afb8200a1215090c8554041d82b29166c05b145a502d380adc891f445b90e08200210053e489f2e1a7901e455c6608f7135f83c7d0818860c0425020a90a92083b0563ac419153c056a10fc18738295214400c849ec7190d04014243214a916d486445a25092206892b4601a522c2f42da806020c9821c591c5c871846cb01b300d9c0dca0375037781c340e3f07258371c1bb60711037d02c7c43be185a1a550d2d914d40a6b0299028ec14740caf4497a30580b54220417278cdd9172c89bb02a4026fd175e889e063d020a9153ec41a08028b6a5777a13850c18089f044f08a041054b3ea0c5a82a7c827c10050b688b6a425c85a686802170268c29e07438b236581bfe0e06070b81568163e339d02b803f1908e017a8024221a010d028670033901a100d120d2f06bb8363c090a85b44643a3ffc68fa05b142d302d380c9c891f451b0188825c884f845cf8bfb8242a321d16ae05ac059d01670123e864e44a38888408f20661112622d5808a20454056da183079fc11c02f500b370242216c50d0086700342093350c444142163eb61a0a548b26127ca29a80a2034534200a5b500c04135d454786790445ac17e62202c0e0f03a95011c5e8d9b038f336582c885ea14de42b981596c2d60f000fb6076501d18117407e245730100516d48b1f10ef861686236936742b802b7c35f416d4106a07c990e2c8e2e4717a36580d980d9b06df01ba81bbc0e060382038681c6e0e3f072581b601b8e0ddb0380838380e2206f619ce81e710c0433e803f725ea008e00484434021a050d04867003390339c0cf406840344834a81a5e0d7706c7833e867f62ea342710cf1c09c284b90d49a2e5c172c84c1454f01524107c155a090a852a4643a19111ffe0519051d89045195ea2210ba301984123e8bfb0979019390c444b920802a60b5d470a8f02bb0ce55090c852a432221808678a051203dca9c595c660680434121e910ce00ce70306019e819f433c705652a4d8347c85a10657a14c8125e85aa045b8cdd90adc8a9e0c6d040157d284868200a14a90c88b3b70657aa4d91476089f044f0ba8d337c082a43060a4f513a41005090c852a460b014986756192a444f82278125e882a42d52cba8243216d116d4857e02d0824bd0b543376463502e59172e0baf42e0212e4b4d4361d1b1486c643380339c0cec0680067324fb8200a12190a5486444eb925da033c83106441522a78107c041e041d816092dd2a93602d0815a80ad205680657a24bd0a50079c4d2f2cdd942a2a5da4503829ac2574164988e419a13270185215cc95c2080084854c008247d0b6484520a0886b28d40878299970cd9910fe072a058fadcb858fb34b8200a2da93c0eaf18038b238b91b2c06cc06ff838180e080e1a071b81b601c1c071102ad015d83c18139005cb22a7815568ada454b021688c9c1001090ab34642200110590ac14a952d6297914260ccbd0a2217421443a528027f0aa5c470d21c3909d20d9606cd81b981c8e072108058a6450ed025061e751a4f5b9304004242a321d08d004690240a2c7d92ec28dc49dc52802016a96327f105b458b32134817cc3305439a03a980f740f9f07d303eb816de0b7603ed25a701f348a1e02b8060b01ffe17ed43592359d0ce00ce7035c82f3c0c788f4e430f2d1f8242a321d636832d1428a028a80e620e66074f81f290f7c857002c90287865ba8867021a077cd19be86714338019c81a7c0d7f068d81a6826d884e903c923ced65c407b0596a8263c11ee27fa0a548a1f02648408450fcc7a62e3a84e9079dacb4c0f60a716462f065d8fbf418b8413431de0a548a1f536d05b44643aca9d17d60bee064d01cf81d7405b602dc83fd91f948592050f015c0090a8fff03d62cab50ce0068006a781ac80d700d7f109902d99179e0b4e063ba247d0b1006864483a339c19cc77ce090a8cdf0342077cc4a0c190d532f04004242a321d650c8b2a0597039dc0eb40c8e03fb25f481f8e969d109d228780d648d6646b3a19c00ce40ce7066f81aa01aee06820ef98241d65148448259d05b447ff82aed25ce2aea64f28509052d828780ec807fe074584d9c0fd08746058f8c6d43be6a8a60b688c875933a1858185c0e8603b082db80b7407fe47e725ac90ae0059203380636519be1df352c504004242a321d64b68468023483ab961b4090642b801a012fe81a0a080084855903221fc088004410745a1ce12e1e0570649f0c7645cd0c778200a12190a548ae6124a08ee0252832160463a13a40e588e5b4f03ac7d562da860c038b238b914de0a6a050f836580d98073046ff838181c3406d0036f023dc18bc055a1911a2d2815ae8adb591022a7c25540aa6045b82bf8105496d5125f0b664359219c0d2441005090c8ad7456da2a7c116e082a4497a11d01136251a4b50321e118c8cf7467d233ed0ce00ce7067501a080d68090745b3a2d99167605880587b1e298f382c7c5b98073903f4214a915cc23b8094a01ea56276a3dc10ef8b7fc0f688a1f0795a781d0e2c8e2f46cb0366ca1749a743120176d16d60a65d3922133616cd1021149290c9858fb1e08e35063c82da235ac52f606aa0575905482da2321d08681df3466fa19c519cc86744338019c819ce0cea069701ae01afe0d4b06af036280d2c0d5705758c6d40fd0a9be456f8c7000c9c862c02d3031dd0b148bb60a9d05b447ff81ea50c3c0a36063b218f10bb40c5e05e7a13c14dbc15c14b5c10010b688c8747ff81ca01d1c0eda077581de01df4040402dc02ddc1dfe969e0773228780ae0182c18908c6282fdaa9be43592359919ce0670033901a900d720d4e06c381aa0151c0bcf02ac818f118ee862c032722cec0cb21572090a8c8747ff84ebd0d648d6646b3a19c00ce40ce703420361c19fc0d47035401ae4151c0bcf031e231dd0c58064e430f02cec0cb2172e02af2241908926296491012940eb90185118548bff0300abd58200216d134c83103188f8c55d12d4096b039405a781dcc8ecb587a215c00870a54a62aa8fde623330fb18a285c302fa20e5603a481e211e360f1e54b58a1303be62dac14a0a2d9949a84cda62463133586d010e1886c16d1190e862c062d81939187417025b428d6b46b7235bd0ce00ce7033b01a01892c13a80870312249b3a4da00ae00fce18680c199413c8d6e46b7a339c0cec06860675af118b87b0ea858fb11b83402a5d83414c3e43c3416d147c6321e43bebb0609d42bed62230e7707f381e292df407f64be905a74620884ea4d42c4160df8967e25ab06825e2304004242a11a00ec207644242213a986845b50555c5fa5577410e186bc1cc41db4078443e521ef90ae004380275177787e5215c187941cd01d4c169c021c013a96bcc10e009d4269e0e7c0eba078ba3fd90b24c3a60e620784421c30d982752bed821c30e687ff828787fdc13a95ebc2da90bd805f0172d0c8745b3a43645b342f6c0c200c1e060f817a4d44416483b241e1109d484c252a406b246b3a19c019ce0d6b0360ab608340234191a0e9a314338033a80cec0d6b034803618413cb68a0b24af5e1ffe3efe08028dc706ed81381137c842109830db646dba36e91b2c0d9b06cf81c580e1c6bca0f98075603f083eec615030a91f6f04520224040c82b805fa44d42284c2e2305704d3f052a455b015c860bc8669029a014d80a700cde066d0403d0fc48e3f439021c851b2c06cc06cd837680e2c0ddf037a01c700de40f2a43010c1d51794209e4b78065381ad68d6f479f28b4558fe8670033b02238097207a84278833dc0d1c0ceb02312269d4bae09860635814147b3cbc9860480f3e430602c7860ce04d644d5a12e4130c04e144e7a227c113c8e9e4344862a5b42a3dc1710035ad0c78867003472e2592ed082a82952bc9518de0cd717cb8c0750a320a6b07952180814740a3b03d42c1211c7e8d96038b0781d184e8bca03060c09079f41219190e864447ff832bd308e8661060b01c591b2c0db606ef037dc1c0c092f42d50c0a01e7cb024504f217981ad68d6e5107a19c019ce0d7606c70362817f6064e459f16fc85b5222dc6046a28b139f0b1e48ad0401445b8273d43fa856e421805528795218085e6a2ffb45e50bce05e4c07dc57a4a1c591c5c8e2f46cb01b301b3606ca06ef038681c960ddb038081bd85f328b6a57cea1830455609cf44c302ef81356986445cb82c790c541005090c852a45b52922c3e4c87164717238bd1b2c06cc06cd837281bbc0e1a071f8392c0dbc0dc706ed81c040dec2f9945378be7509c4060c11558273d130c2fb1104f0bc98135687dc43d421a390d208670067501a101b0e06c217e4024bd113e05a10ca625b7509c284225ed504014242a2da90c888947048fa146827c8afb80657a87f50b5404300503019a1178c1342190e865802d0019395ace8cc7030e063a8200a12191ad686b64338019c819ee068e067b0269d097204e144470227c113c04624497a20a9128e084a08ad0f3e458f091595c52827a2fba2ed30f5104854243214a9147c0532053383ca90c042f3517b487c990e2c8e2e46cb01b300dd40e3f036f0371c1bb6070117ba826ec09c0889f0497a251c5dee868e49f2219c00d08091f428d07a8829522da90c88860c052788a05195e889f10a528f0809c28bae0983052a432222f285e4c07dc579c0bd250e2c8e2e46cb01b300dd406de06e38376c0e02072417a7226ed0c180a4f1140a32bd113e194c50a5216014aa42da909c09427444f02e98260c2da9184e98474306017780b40186445d3018a00cc08e474725236580d9c06ea0377026eca13c2da91c7eaf310e450b6a46db21b7149288d960367037680e2c06ec0613a18300bbc09bb0c3222e98a13c1640e16c1f89448a0f2a4301088b45e20868e4348219c019d40cdf034203419788c38fd0e428d9606cd81c580e1c25cc3c0f0b1f3ea9052a577221c591c5c8e2f46cb01b301b3606ca0375037781c340e3f07258371c0e0206f61772a29bc14cc0a6a028803d9d0f50ae485ddf052a4525829381ece8f3e44dd8261c26c8509e13762ea342702509d1ad6889e025c819c009828b9734d72ede0f51052a4f03a309d17b42edc451d9975858f89ed1769c2f284b9884d64387262cd09720d9b030606500a13c616843be2ec103f1290241e54852a43010ba081eceaec057590183014940a764613a28e81476a6d2413cb8820a548f3e5753a2f28413c1f2643f121c59445a0d961751a14c814740a3b44b5052a4533829ac5d2a0f3e5753a2f28413c1f2643f1288b5751c16d109ac89ab44bb226082da21c591c5c8d96036601ba81b8e09bb0a13a13810972089e0b4d09714260c183031660c27438b238b91b2c06cc036501b641b6c0dde07030376c3148228a04e7a5ae5116c08b711f704004295216d14c148bca104f0925049161f2656c2a1f890e2c8e2e5204888b41b2c06cc06e5037781c0c0e3f072581b600dbc0dc706fb01c040e4827164340219c019be2e33079f218305ca68a6705358629009c284b90b4d0269d0b80898b05cb8ab60206414a95c9e85320c5fa5f08243214a914ec8a3a0497a22dc452e273e08008401424321830455609cf44c30269d097204ba0270a227c113c092f44152251c109404300206287f50cb05142147e98fe090a8d7f46c3219c00cec0cdf03420341c5c50241e43be1ea208f024f7123f0adf4bc705b4426b226ad0ba224225afd05b44643a614043be0c77431e230fc0c3c05c045dd8315c307c193a09a425a902952b7c50a120511050f81f891ece87a8466b8614043be227355652dff82b80a5ac5098299756d60a5f4f29c16d118bc2716447b831d90d008c3f0338017010d5406ae05db02bac8764317863b4a5e84f68048556e722f282486add907dbab7700f50985016dd231dd0c78890e14b7218800c3c0670098b2d1783401a73827483ca94b443cfa190e857014b58a13030582dac05b322d9d49a80c77466310e996e403edd0ae0296b14260b6b0bf6c2ad80ae41f26559c083500e2c8e2f46cb0366c1c340da616da8f2a8338034a8278412150c78a3f0030f0b41c48fc100553b2860212d084bb5113e083b043f221691cec10011acc8d67498785ea00ce40ce714d1833f80d04a1be5afc26ae0b688c8751ee018f118ee8c5b0316017011874064e46c3a36290d8c86700673819d80d000ce64f530ade16c4aa5ac15ccb62a4da6402e0ee2ae1a5b0c8ee642ba07718bf4ab868bf489a855afc19c019ce06b203430362909f416d10c78a6c518ef182a3633099a2193040042da229dc0a780a7a029f02dfc1cd6075403b803ddc1f3e07d007d303e9c1f5c0faf0202ad65830005b3c308c14a95a4807da466f0b55925488d874363219c00cec0680068701211090aacbb5a17052a569883e5d0be22d3f55f901f39164c2d26169403e69151e2bce09aea67902e8411934793a276c0c04208d5116829a92ed412150a54ad3003e722c985890091f4342219c00d0027160793a1ec913b6854a15cc3e5e090aac48048fa1a110ce0b0360a5489de58d509de581d05700bb692e6829522779635c14a919ae2c6903e7242b968ac321d1b0e1c3434db0485448fa89380d088670035801ac8c28cb3b117940f9745f301e19090aacf9110e219c00d082c48123f05700bb689a848b2c321d11b6051a024221a010d048d0743380339c0cec0d8703500361838c0193a190e8f4e446d812110d008d074338019d81b0e0d86031e231dd0c3c70d2190e8f9745730922c58fa857007cd22a3c58902cb956698241d0d008670069501ab81b0e10ec02c6213c00c58064e451b83d390c3c85e659760484434021a050d048d074338019c819ce067603570361c0d6206a006b383618597c85880d36a31d90c3c3d3a0b62858a459f21a8846d8f4e822d1a0d8242a247d0d0886854343234390ce006720673819d80d000d2e069f01ac00d640d7f110aa1a781abc0d2b03630241d11dc0401538b01ec909e02c6803c32887158de05b142c522cd8167e8c560316018e0146c1be844f5a14c509c404b90793a28f80c042c7f1083864c132528716444f03658105498ac454f810b82ab4403d459e916a090a976d13508ad9d560e08ca42422241d19ce0499088aa33fc11cea9a35127216200c3c31da179e18f2581c3e5e583c14aa57e4b1662528b1960ae0284c08c9052a450f8a8a9201e8e3f4390a36581b3606e60387026dd3e6e4326090aac48048fa1a110d0a8670033901ab00d640d5e1625a4c9025e4862c0b150af642d8a30ed127411e439228b4e08770680820021215190e891f5110814c50a322c3502d8a2538262c8462465b0112908322bda08008c87432222cd80b38064e4330832bd0c000660430e0b09108a4040c50b6a6cf40a886a4e0800846255fb01031083285b615bea6f258208534029b014e00a74100f4c3581c851c8c8d9b06cf836681b741343539920d415e59ffd9245a4dd83400121108e03d3a0b688c87466fa339919d686700673819d81afe0d8a06b7882780c788c77461f030ed1e7430f82e0416d109908bb7355d08ef098b0241d25ac893208dc0b3a0242285a857bc937078fc1001090a84080204811000882073e074303a2d1cac8cd7021c0118919ee8cfa43380339c1ad6ab2215be08ab109a04648c62ab868bf489a855b0caf3c322416487cb4100516d4882a4a14a3b4860b9cba82952841d14dcae0e0a5489de106a13438d77a1851182ea6ca0d981c4608028b6a432227c9157401f2e15d802aad0a920548041522e5910b4042e030482b690bc88abe063d83198a044100516d48644454f02a9c153e0b9648c9a20ec107c16e945d7a15a00ad20626063da25d8200a1911151e25c70555a67902ed00caf454f0464d182c1a88441f278195c221fc01fd42b881e2d29d514e80ac1c56ce8ce756c1052a44ed8f2f850d82c7c225a26a154bb0b1f570306fc4b3f134c95b8a19a40cd40cd6066b8295c14b40a5e15bb285303d867fd20a54ab7244ed83cd8896c7b0cfcc414a94d422af015772ada819bcad7e560a121654ba8a1b267f0a9e15b5068621ff070e04dba432525daa8460c045bc2143ca9760a1c9b2e090c864455a9a14580a3007c807bda15d1538c36581b360e1a0717938082b902da90c88ab43430c818680fc2ab444717a366c0e3c2a5d450f014240c803ffa32603cde08028b6a5599a25b80970077e03b929dc01194888e159b0ecf83732a6046e7c1808137e98f73261040145b52ac9514fc07d203ec2b2a8555a1bf1530237ee4ee008ca4447069150c041e52090c86445588aab1456248b2f02cd039ec1fd42a7c552ea287854d20509050d83fb90fd4aa760593253e95662afd9562839bc550e2aed154383c3d4d3e8a170f512a0d1e5f0a1a1eaf0d7f488106c1867ba33ed0ce00cea034201ad016ce98d016cd2af8557caa9750a181eb2558aab0a55da2af00f932a60c0e2c8d96070d038fd577cab0c78bcabb034c8a97655863c6e557e1c3d13b8011911194aac3156b878982952ab80450209cf514b8a768243214a909200498051d0641d0894989a041584c182002a7090d648d664338019c80d0806790c91059e9322863c254ba850c1cbf0c5e03100c76868f81b05365c8278e16ca9750a183a6e1436a97609a42aa215592142552ec100516d48a8f02ab22a78153e12aa05cb220a908488bfe057f8baf82432191154b8851605170146015cc2a7107bf2a13008c8845115380a9b01efc957b0f3d05b44643a1858185c07c805b7016e8551a2a8f03ff22b9954b42c992b848ee025281ef1459303f693f10850c0f5d12f7488112fa8295214240a2207fe43d72614063b414a90fbc0f97153f21424143e077107b3a794c3d443dec1f76a9921194888e153c21808797c30a92bd815920d94a1c946cb018240e2c18524ee008ca444703c990c0465c20c1809ce4be80614867ba33ed0ce00cea035a18e7953101f8152e414a919bc077107cb8a5902eda5c46080085b45516a203816ee07714242aa8c815cc23b8094a0a8a81dcca84c097301191547a29be4bf6a339c0d6486a606ab0357c0ce0054e057581a103002091f42520b168242aa6a8166e0b674359219c00d08091f42520120908e01daa2f940ee64767215d041a8a8365452a7ae0ae820d41506aa1e950302b9847701294150faa8344ee0269d0b88a14303d4c3cad420e1f26438b238b91c5e8d9603660366c1c340dc706e784325136e9f3b0955013090a92155a326087164717a36581b360e1a06e799af820021215509812e60abd811911194844802062212808a4091f54d1a2d2808028ae611dc04a50105492fb470d236580dcc071604dba5460097c3c7e0800848554eeaa13025cc046444652112008188452048fa1a110ce006b22fdb27700465222381e54a9d21f6f23c415950d2f433906c086b5a5f9c6b7415c91abc15c80c048d5e0d1c91021a3f0f1a44ed079a85751f4982860f5e82860f5a82860f5682002241d090888df02062213c97442d9d16cc859c059d224e83430359d0ad42d9d16cc8b4f53670ce64809a16482e709eb82648a39d499c42f912d416a0979419111c34870e46cb0366c0e2c0721081b8c2a834021a090ce00ce706c38359c2548639e0d088d0e4338019d80d6406c609520b6691040b9684cb0182809b296b335dd0b674c4825068286028587a541b9925bc373e0a54864445b3a9350166c10e94330832bd189c0601051d86608322232bd0b40906a1c74871e46cb0366c1c7e0e2f48250b665287068085db05c0828607a883472a5d868fc9730c0ec19c019ce068406c38359d0a2414a9149e0c1752af0c3f030f247082130906866fa33990ce00ce7035901a181b148512143c1f8a2cfc1b9a1afe86c146c3219c019ce067603420359c1a0e294148a129428c3ca42f830941430bf1414a90a3c4d9a0800848543472347d0d2086700673833a80d080d670683084e85282a9424242211a08a14a5005b342d9d42740cd703b217cf845b022dd23bc16d118ee8c764c6c82e68625c16800c005b7614343d2e0a548592050f05c7509d20792479da292850fc292504db2a45d25288ae649110b6a432221b991b9e8d9606cd837781c340712071782e592064860a1483271585b52191151e88d960365037781c34071205cb21828139ea90104db2373d1b360e2f0819218490c020acf0657a31a82f2410050c88968d0415220f809b28dcf46cd838bc0c2486010657a31a8c2f410050da406e604db21365107c087e442d8a3a51b3606f02dcd06f206f516b7871fa1c851b2c0d9b037303668136c92941ef5040145b5231bc4b5228c553eaa38fd0e40872146cb01b301b3606e6037a036680de4070e04db21365107c082a42788216c141c863413e10b96945f09ff0508c283c545a2a1f8510e3eea27fc9c69058d83ee945a41a010d04867006738361c1ace9676080084855446211a008d2046a075d01d84090486804340a1a090ce0067206738361c1a5e0d67095202d9916cea89a13fe0a0f150fc2887511f0c87471fa36580dcc04d942d3012e40c9c8e9a432e019684f7c9ff05078a87e1e55286d13fe0a0f150fc2881459305d0825101ef142ba096652c24a1c91b2c0e1a4f81052a4322225f817fe04d946e7a366c1c5e06124306030582db864de0dcc04d944bf0f2a8c93063d8206410050a548b6a471fa1c810e429c6906cb01b301b3606d2037301c580de806f20387026d909b284f11401820f810fc885b0507214110c680a4a05cb22ea812fc0c2a4a57815c9402433dd19f68670067501a101b0e92e216360c86471d238f91b2c06ce070d01ba0136c97424f810b6a5419826d90dcc86e846cb01b381c340e3e4f83283146cb28208200a2da90d9406f106f383868172c863411e9238f90d9c06e8026ca20f81054885b02788a0e8200a2da90c888dc60373038e81c8e04d94320220f80c680c6705cb232bd1c36870e470f2387d0d980d9b03670367c0de80db706f3036781054885b4f970f3650050f9f23cf0e6e03b881f781f6e8f3e537a957b8200a14a90c888c4e0627832bd18ce05260c2f236580da40dc60373037bc136c84d94ba1020f80984a7e10415221f9204ca48844658652109bc29da08028b6a442f0216c141e86f446f5a1b300d9c0e1b0713853e4826c9f30136c86e64374236580d9c0e1a071f070f47bd45d087bd412190a5484f10261214110c020a3b052585a64330425f83c944e4c32041dc41f2e0e6e07bd01f800fbc0fba0755812c04e148b1b12d4a7a7852b8296814bc0a5f0952250d01b0e86c64338019d80d000d0e3ea904160819278943652365d1b2c06cc036901b980e2c0ddf12f209e6510ce1df353a090d28200a44b44d3a2770138b03d9d4770a70b079523cf92016a71542648216809b2883e10fd275b13bf215c01f6ea5b61e55052a4264829284e5c2ff8c634219c25da3caa4eea9df3466fa33990ce00ce7035901a181b149a2a225a269d138b03d9d4ed23caa19ee8cfb4338033a80d080d87035a21598200a2da920648e2f46cd8373c25daa71f026ca10b80998190b05cb22ffcc67c100115bc26f5139d09d043be6112d138589a741e7ca5c343732373d1b2c0d9b06ef038bc1e54a715422881191118c8a5b0483a121111ec9b4a19be8ce643380339c0d64068606c526ee8433844b44d3a270b079f29c581ece84c9139403ca94e3e04d943732373d1b2c0d9b06ef038bd38ac100108028451042d0119110548a5b041586240967c10010802883e03d4220a90a18084a0c48093e824242858f86c9c3c0c180b6a43092273d17fe5aea0a548644452781830b65413a52ee443ec4ae09386084aa2b781c748e3e46cb01b380dd40dde037402c7c4dc426f5137c852807954219c4bb80f3e53760f2a867ba33ed0ce00cea03420361c0d68057210a20fb783060100516d486124a0e85dd8172c882a44cb020f826cc14a914be0a5b027489a741e548f3e4a502219c120e88ee047b83d9d09920a4a2d73109b0dcd082f081909db1e5508ca497301120b9dc262c098814920b68a09e0b8fa926518ee89ab42e8a25f82da22638153609ab42ed0b1a8242a16d11ffe04ba13052269d2d34098702e022e6809f089ee452b01468146c09fa048fa601434ee8b1a49c921598607c16d1134e89ab42e7017010bb4050144f309df83402440834142c7c4d301ea20d00868243380339c0d0885720800a5040c4809a3d0ce006800483a121111ec93ea0d080d870c24a1a0919ce856e25488566173427ba0800a5d449f2050d04ce686700340034b81a7c26604298a23782548840c43622262c0ce409a74bee21a6813cc826a0800869906c384a9048228531469fa1a810ce40ce7069781a084cc088de047f81031131609a744f309fe82002120508f4040c425d0269d09f827aa080085b4434221a150d0c867003390339c0d00068e069701a6819cc0d2b130525d1835449a6b45db817680974040c423d0120513cc1406166c1982090a8c8744c3898154c26261645ad82d7c4c6009a7434724f910ce0051a051b25fb8200216d112ec04ba0d51217680bb2261c428d028d813ce04f20d40a82690ce0069a4340019c80902867130bf04004a1a014c508188d3e423d19819282093d10a3490460b22047012820121148228680428d019c127449768b73c16d109ac89ab4f08a25d92e5c1215190e8a3f04c3897511356851a051b01a390ce0068403488349c0d320d87048fa13700c9c847804e3a1988281412190a54864445270293c3134092f4657a2d184784197c42a61a66856f181d8bb6996e8896848805b34295cbd9415c03e4c3ede14ae50d2499c05721f6f0401441f020ec270c1001130e08a62df113e40a1a1e11867ba33ed0ce00cea06c381a849ef444405b5433ad098c067606b785c082d003138e1742e5c2e045024d27c100516d489b644dba265809944a9a08008485466f81a10f88c32190c848bc625e706020200a12190ae422450f93296844680a0d4044f82278125e92d7473b0ae747b10cf7467da19c019d40d87035a17f08301015c84680889f044f236789520321d16ce980d16cd040145b5295cd1b2c0e1a09a604fe11c768e3e436601b381c1c0e2b0374026dd21be0baa04152181108440a96211d0401484004d30270c13f84309238ed1c7ca52d436601b380a940c4f038881ba0175e90df254b0e3a129c23138643494341174253e4269012190c8884b10275010e04a9885940597816680e780eb603bb01f040fa007f007f503cbd1f768a1b12a981f910c041930454789054717415c0163e112d0bf6a5f252f0c845226ef1cd147bda95091b2c0e1a0e4721c610d9c06e2037d12918370037bc948c1561152c91ee4a6a8f16425883cbd4a4c92941f770b6a4373038a8a1b494c54a22929407bd9cd18e68a1e15096225261e4d0b6a4845a2e591c7c85e1036701ba04db42da929400c864321294411c348d96037301c58136c89b74615218510bc204be030101814204c884a29eb0d2b034c141383c29cd18f84a4b94976c19c0c03c1b291b3c8d9606cf81c581c740e1f272d06b252068d67852b829682548943406c3a1b190ce00676034003438c24c2378206414a913b68236080084844c3009078200293a10ce0067e034001a381a7c048444d3a14c513ce041a11cf04854342034a80d32091f423c04ecd13be985a11f1213c84d3c4d0d24bc93610d688cea067da4ce9268815c0280885121774153a16ce8b66459d93168342219c019ee05702af724bc434021a050ce0067206c3835681b1e04854643a1698169c064e448fa4b9108dc0ab715f7048542422241d08dc44fa0d6885122f506bc2164c052a432222b98155686fc46fd237ed0dfc8d9603660366c0d9c0e3f0707038ac1c5e0e3e124ea29b813b60c864627032bd0c086a260c888c2a430a25bfc81cc35b80d8292264916249412419f6586db236dd1b748d9606cd8367c0e2c070e0723181d86cd25ed888f4827831e436692f6c605a1ffe09c6523884e486d5a36b91b2c0d9f0365038fc0e32100f43ab04014557a4d7d153e400a08029085090d040145b5229f814fe155a148c303a0b688c8746b58361d1e74321d19be8ce643380339c1a7c06b00359035fc1b14063c463ba30e8187c064e50d4033182d8c276c767c14a90a6c100f4ca489be8200216d1190e9c08121d0862809ac89ab44c5013100b808d6b46b7a19c00cec0d0f06bd835fc19d6063c4206212e8083404180625a32d80cb4093b441f0400521605b4829521830484c0c27438b238b91b2c06cc06ef0376c13968532137d21a2026b226ad0ba2097702621a838295214d0201e96ee13970d6b43381add8200a14150a0c8430133f092f421804ae832229049195e8e2e430001b300e02158a187c71163e2a19120a629434069f21a810ce00ce7034201a08c24c1be943ca86ce02f401c60f93416d1190e8b6b062b8193938888d8746c521b190ce00ce7033b01a0019cc5eae090c852a42990292c0cc08b46125f05b44643a1a110d0c8d0e43380339c0cec0d7f06b701b1818ee863c430f23cf851fa3bc833801aa80d5c0aeb162d04cc0bc90d8651eca19d8683c7244e2fc8b30457423b10c0ea38fd30a48b0e0a548cde02f90640861f8193918ae170243be3d7a147e2273513581b0521640ce72681084709850700516a07018200a1138168c0946442316dd862d8c778298a50d00d4093653ca70d9e488f2367c1c3e8ec60802885f042d04da85b5217a915741005090c870e470fa366c1b3e0db706cf239f8200a12190e428e4646cd8367c1b340dba041521168497c1005090c852a45b5219110e2c8e2e438c236580d9806ce036501b441b6c06ea0703038681c7e0ddb037d020a9125e89bb080788dfd0c120c1605cb232bd12fc5a560802852a432228dd514d60532051d832bd43fa85aa32e30486429522da9137c897e095082e590aa2056e44ad8255809580a7644d788668200a12190a54860c11aca1c591b2c06ca06db037781054892f422d01328bccc30990bd4621e0a54a340429a014d8201ea2d1471fa1c810e428e464306036580d980d9b06cf862cc1bb40ddf06cd036e809c2a2e6095089cf919988af545648c274615236580e1c860c02f7037681b36197546eba0948200a14a916d48644438b238b91b2c06cc0365036d80dd40dde06fb838181c340e3f036f0376c1bec0701039208b7845d822fb430608c2009c284be04bf04a8410548b964c882273d0bd40a660527865ec195e8aca4330265f10b001532090c852a4322214c814740a3b04e7a24bd195e84ca04cb016a80aa415ba08028b6a4322226ec447493b404dfa32bd097c097e060b016a810548b9642a8856e8200a8b981376223a44dfa1168b5b41005090c852a445b022dc1054892f425f222e8200a14a914ce0a6b027021385137684be095081830c54c36580d980e2e457b100f5156a1c89137686ce0dd90e1a43872387d1b2c0d9b06cf836ac1b6e0d9e4567072147232366c1b3e0d9a06dd22b3870d038fc201e8aca0e2c871946cb0367c0d940db606d706060fb2c2da9184e8c2a42ef017b85cb414a90a6c652e0802848645b521911116e08b60497a20a9113e04e142600211c172c8ac750a502b58195e866846350319828941005090c852a4322228e81476092f4657a87f50b542204021817d485e3856e8200a2da9133604ce041522e59180c660a0a54a2230c890486429521911149c0a4f0497a36d91b748d9606cf81c581c8c16c9184f099b139f05b44643a18f118ee8c3f030f031680c5c70ce0b6886844343219c019ce0d7f06b7018f118ee8c3f031705c084c505c085dd85c08330864e83340caf82ce0501c2d8c12190c888db6071f8895143f224be0c888e3f0725832bd18ce6bee2d441aca090aa248190f0485434201a240950247e0b4c0b4e21cb1c3c123f0db650e7a36580bd07cf20cd085aa125f0400466f8349c081884c409c90486429521c591c5c8d960366036d80dd40ddb0497a26ec14741382147413861bb48ddb46cb01b301c340e2e10dfa1824613c26ad430c135a19b6066c195f048544a501298129e21ae0b6306800347035fc442a8484426b213d031e419f80d005c0616d4864445ff01800b76412151ad68d6e43380339c1a7c0686210f06444657a18a818cc19020b544e1e32ea6a22090c864445ab81288197e2d1e0c888dbe071f812b90b5432be0a54860c05278292843d48bda0f9321c591b2c0dca03750377809a009ba34cb0b6a432222e59351096db0e1d0def437d236580d9c0e1a038c21bf86b5a35b91ade86700673819d80d00068606759849859d093b8820a18511c34905b06cb036acfb2c36d91b6e8d9606cd81c580e1c86fe16d486ca46cf236581b3e0716070f82e5917b40bfe18550b6a4f9322f685cb41215190e8fff02d8a252c123e846e046d8126818940531433202fecbfe419682d8c1215190e85ac059d0167029f8247e090a8c87432722cfd198e093a0a6304854643a1a391a3c8d1f4348219c00ce40ce706750361c0d6206a006b381b080c788c77461d01939198c0cc702d8a14c512742cfe190e9ae54d85a1914e294829420044140643c5c210d1c8d1f43380339c0d080d8706b3a13684ed8f36833901a04483c236d0b8412150cf00cf70975a119119cc88aa067397d68f860484849b0b3f823c9c8f846f8121115f4909c0d030b3a0237057c83390671864327c243214337d19cc8670067381ac81b140b6750a00b6686c38359d0acc362816ce8b664242a321d0b4c0b4e227306580c9d0510411b052a44dfa13851376853230b7052a44ed8798830002d18565412151194846444479fa68242a321d25485f8619ce5a5a090a90b6190f12a405b3a4a90227a2d9a090a8c87459502cac2d844a9032242d9e19ee9556327f044902cf0abb8242a321d123c0a2605138145014540a2b073303a7c0ea20eda03dd01f041f0c0f8707c703e3c09120c8f03250827d412a052a50762842c0f948cde103d83de90ae80b1f1080079a4421821061eff0b263ce30cd7104f214c5282435ae2db21bf2408a1f8843412339c0d40203f0a63052a42da2337d0ce28ceb4338019c80cec0cf7069f01a501ade0531504f019a4417c1aa245db81764138e835a0a5485b4458f882bc0f948cde07bd215d0418620d2466fa33ad0ce00676067b81a381a7c0d6f04d5a14c50b80898a079da13b1034c367920447d0a414020b9026b226ad41928d6b433801a001a7c82ce080085b442e022638081884ba1e97052a505f219c019be207b4177068e0697201e822508ca9058013591a3e86904673833a80d400d060298a7b0c3f103dfe12ec3d2e19ae0531469f21a810ce00ce706b58347c0d82209d2e3f09074242210a8083410320830103240f614aa412e1efa275a16d20b689ac642e8863c8f2a85b483592810c6b3c15c0411c8a171e9709bb27690400467b81a3808c88428135720881ef51f130e3681851206495b9299d207a467da33a80d42053143348335c163e0ae61022814a91efe9e8344ed879282952232908c8879244470112008a209db057302c7c40ce8cdf4338034f80a628669066b87b0c407e3dfe0800840c4425022981e76860c102fa19a4b8ec10050a548b6a4322260582a30882a438b238b91b2c06cc06ff838181c340e3f06ed8156815b48adb454f02e5917fe04c00c83a13850b545b7219ee8cfa43380339c19be06823f112039466fa19c00d00048442380f4b8fc421a010d0286824683219c00ce40ce7067501a640d5c0d7e033c834bc1ace0690100021c591b2c0dff07030803d156c201d446f83d2d097427aa2e7e3d2e080085b442062112811ec08ca4231216b80850042904d5a27f8163485da0c65040043df21568166e057002d82232908c88b4a02240114408188adb44530183079dc185118549c730f251afa0fa4a36ad1b5c8d9606cf838681c7e07192581052a42da23ffc3e6a1f9842de02dec1cfe075e03e2016d80b720ff647eb27e402f501f690fc422f380d0086814341234190ce006720673833a80d0806ae06bf019e41ab406be067d01a40223c1fca4288014440f6c8f174f0887ac820027f0525280f1744d5a13593f66040c425d07ac8fd203c5d135684d64fd2a1001156c1fab0fd981031106e04ba046f8189057dc10011316042a0214021580c64046442d70b1a820022ce816bc08ca420c044a8455091f8f880fca8fcf87c401f9499300f311f7f21a507164717a36581b360e1a06e784bb43cc416d1190e9f6345bf018580c300fda4fc4a121519be8ce643380339c0d0006863eb11f84020021211120e88df259d06814339034bc0f5c847009ed0d962e1308f70a0104004fb621a010d028d064338019c819d406ae06ad01a40135684d64d9e8103111ec08560b1917a14242273b4483c1ae10d74867006751ac98200a7d3c24341215286812a446c3a1b190ce006760340034383ea8877442422241d08f2046e123f04004242a1211120e88f6314f1870046721199115e04580870882a8200a121930e012b6046721199360424be0d948d9a46cb0366c0e2c0721258107163e4d040142a4025fc3de4155a080293d616d504004242a11a01d7407613e171e184a08068085b52191117fc060005cb218a8195e8c6618ff06144e388c2a8200a2da90e2c8e2f46cb0366c0d940e1a06fd81561155e854802a482e590aa020aa0c28903818551eef0c89060020d3192708190b3702b8060042d8423dc483c5d3027b44a91262012123dea2daa16d486ca46cf26bb11b2c0d9f038b038e81c3e0614464327bcc32142da9190c86424f69a37ed1b360e2f030a230a9177e5e6a086420aa0c889ee3470d21c391b2c0d9b038b038e80e4206144615232190c848cbb20d30b6a4f68236581c7e1ed8438f238f91b3606ce071781bf8862432190c8490810f69a506430a42da90ab09ec9155f0b6a437e038e80ab08aaf464321909175605e2172d0b6a43222319c0c6842661ffe0aee0f5481ff00e820ebf077b83e2c1f560fef0952250d01b0e86c64338019d80d000d0e0ef983ffc30923d6e2e841df146cb03868269872423d068734073583a980ea807ba07bb81f401f4c0fae03ed24a91164c0d874363219c00cec0680068707a180f0c84380242a14a93d1a851003d9278647a74744538da11e7430a230a90ae01c711f35052a4ba101444e88c12150a548c874f1d2289814540731074f83b680f820f8607c701f29164c1e3f0f38a14443cd21e1238da06144a67238e91b2c0e1a071f840c83c9414a90b68851003d823d2d3c9e1e53434021a051a0c86700339033a80d320d6b069781a402e7e1e1142e021768176e27fe080084844483a2378c2fc16d119be86714675a19c00ce406760347034b80d340d6f0b9f81701098c09ab42ed09ff82952219c3a228511021c078482da2781516f6073e073f83ae80ebc07c403f8016d80b720ff64593078a83ae41e070f31048542952219c2e840f174e68a14400f6c87ac4c2d0786119be8ce643380339c0d0006860e82048487ff87845179c86b8435d219c019d46156080089ab426b2262c0974103216d486444a7c831fd1996507a0c289c73185504004242a77ed08d0046903b084a911b0e8670034009068eafa219c3bca0e8b077f81ff8286877ce08f212a2080084343ad30401437301bf0136c85584557a10c896c41b291b3c8d9606cf8387c86941911164c1dcc439e039ec0eb8077607f5019403ae41434030a230a93b9e1dd346cb076a82d363c5a0d940e1a0845a4d10e48414a90a2213b71e2d04004242a76f910fe04410221039380e640e860eb904a910d888672034a1cc48295219113b3a8e6703a903b6c0f9006510a1a075c83b62851109db87858ed785a6c3c2c185118549daa46cb01b28e6fc100516d486e6037e038a8136e89b649ae82abd175405e1021904098302473450a5485b44643a14400a221d8645bf01858185c0618078da1eb91ede93b7466fa19c50ce00672069701a6813d689a613ff040042da24a9128680d87436221b190ce00672033b01a001a5c0d7b0345034383ae0896a025b016e0299e1daa0e2c96e83973040049db83c1d1e0c9d680483211e8086c103208008485447f0237811b6040c448fa212c169c12a23a808e4e03a403b182548943406c3a1b190ce0067603400343830923a6e0c888b570e3681851185494ce471d238ed1b2c06cc070d038fc1c1c0e160960053e4160c8cbe0b4905b44643a737916fc06160617018601d0c07c807f502db80b7407fe4593074690d0086814338019c819be0684034c834bc3a401c6d030a253391c748d96070d038fc20643cda0a54851007b7a1eb90a00972509ed052a4e808241d09089d11428883c6d0f5c9ced3a111c6d030a253391c748e3e46cb01b381c3406fe26bd04854295214401ede8907446d811e048fc4a09080084854483a121139da1ce0466fa19c00cf00cf70d35a10680f5c88db048fa129024e0846242b81914820023ffc0d08868643380339c0d1c06b80d35a3398179c041a0bab840c8c2487ae870d1c8e895224f9028680d874363219c00cec0cf70340034383992887f03951cce8e3681851399a533a3092397e1c748d96070d038fc820c1001090a9cb3422001104231419110c288c2a4302827281cb6872c460b8180417fe17bf195f07164717a36581b360e1a06fd9c908e3fa71f838de852a428801444164c17080e3c04478393804004200a7259151e12e00cf2020a91056040c4c248241d08f43d2a1c348d96038b0185118549c710c248241d090887a942b81115823c8907896d040185a70b17830a2422d1c74871e471f236581b3606ce071f81b840df206fe09af24d0c2522410638f887760c248f578e37a2c9838ee8edb0c2487a68e3681851299c970b1c75060105ff9975830002ff8cbac3bfc30923d7e20e81386485e98b382ed05c0859313fe85b5238fd0e428d9606cd81c580e1c106c18551c2f0a6304004242a35fd1b0c8670033b0337c0d080d07048fa1211120e88da259d05b44643a1a390d2086700675035ac1b0e06c20327218f118ee8c3a062d85c08643a19391b0e867006bd835fc189618f2164c4256169c16c618ee863c461d9c3482e0235b919ce0d8a0316064e82e0219391adc8ce71b150cc718ef06000cc1040042da2321d37281c0842df01858185e0e8603b082db80b7418d94d72835fd0d8086c1426b226ad0ce0067206738337c0d080679068b8356819f406a006b386ce9367a0b3a059b810310894042808c504004242a16d137e28816023402358100e1be4436021b090ce40cea068b8351c1ab40690026b26f9415f4857c42e902cdc2a341001090a9be2422001104100c1be44360a339cd504321d0c9c8524281f0c3e2f37063c461f1b6082da26e0037b286700347035fc13568c7745dd9b2f8643a337c0d080d6b06c386ec037a0063c4dcb181e8200216d10d8086c14361219c819ce0cea033c8356819f40d670348016c509ac89ab4ddb01031131c04280d8d81701187c05d2057da645023141001190e841a041b82bed187641420800848542da2321d1674059c048fa1939148e1b96436021b050d8486720673833a80d3806a00348014c509ac89ab428e225d809741ac70b810c77462b9b2f8643a3be82e10868e468f2347d0d20867003390339c19d40d87034e01a801ace06c2063ba18f118760620368704004242a16d1190e853c029f03eb8080a0b6f0db0235fd0d8086c14361219c00ce40ce7067501a101b0e0d1706ad01a800d2004d644bda188015f48af6449b0279c0b386c76190e8c77431e230ec0c401b4e04bd813590d1c8d1e468fa19c00ce40ce706c381a700d400d6736870c87468b2345d0d18867003390339c1b0e0d3f06b3034e80c9c8cc70663014c50b628b3a0a390400420d020dc57d41001090a85b142be22bd9106c097b42390279c123e894f0a63048542da2321d0c789b19461f030ec0c400b3a02e0235ad1adc86700673834dc1a7c068606c5174a848fa5d1c32742cdc356e05b44643a31dd0c788c3e061d817011ad68d6e43380339c0d640d8a086c05b18643a1a390d20867006750361c0d84064e462b8c77844b822b8415414a90988098b03d0a29283db43058334436d9217c0db746dd2366c1b3e070e07231aef872312c0822a091f82b80b67881a92c0837503778b6bc1b291b3c8d9606cf81c581c3e1035185505b4434721a410ce00cea06b581b0831b21702080085b4434001a38308a9ab10483a121109ac85c04215010681ade840c433b0ceb834721a410ce00cea066f81a101a0c5e86131c10320b688f8607c704db11a7c86a043380339c1ad60d1f036081701355c26ae187c063c46bfa36190ce00676066f81a10d3d416d11afe184545dd8c7782da26a750ce0068006bf863640b808d6e46b7a339c0cec6a7e0b688fff2ead0cfa08c50686067597a182da2337c0d080d6b0bd0a17011a0e98d9433b0d86846f94ae82da269ad0ce00cdf0342035ac2f4285c046832653cb4d43058308c62d85b542d5c0ae81a6134a1056934e5040c4bf5863c8d3c84858242a1a101a4e091f4291011504e54341cbd0c1a10210c0c8746c381b241994193a11dc241e090c8b5702b122b1d09422d1e08009a6a0b690fff2eb70a7a029f01ee81f3e415234a8121a0c18139a14360a1e1e3d0a9f1055040145ab82178d28c15a00c6c19a2080285624565220ec0aac856a02b4011f8257423ad127c04a02dbb0b270ab10b27155716f92e11064445ab82b1d0ac4889f032f0b47835501ab815d62c5e08028b6a42a001f6432a896e94b3d8700829521c591b2c06ca06db01ba81c0c0e1a071f8392c201e19c245339a0c8340234190ce00cea06b581a40b8fc14a91eae19e1429d0299c32609816038b238b91c5e8d9603660366c1b6c06ea070301c101c340e3f072581b601b8e0ddb07070373c1bf619af03d522a3c33f06832153e15ba0802848645b52191109c084e14c95226ed0b4005a10657a24bd0c1805aa0255015b932da0a9f05cb2130041541005090c8644444f0227c105488ea0497a12a812ac0576054f815b90aac856c4b45230580ac00caf431405848200a4d7510bc2aae0a5487aa4bf102a3c096019ae0c98260580e2c8e2e4717a1c611b2c06cc06cd81b381b6c06ea0382038681c7e06d806e38376c1c1c0dcf037d029d9335e19c242bb19be8322264a932ce05a0195f0486429521911113c089f0475024bd0a500a4e0657a26ec0b4009be42c2218a0260c4a50976c10050a5485340807a38fd0e4087214391236580d980d9b0367037680df80716037a036680de406ec02788660d113c082a454f8155910ce1294042d810b81e0c8504027503d292de008f704dd83ce9120e89be44c3834190972194f134f195009c104c009c30670272f19304717a366c0e122c9e113e251a0c88889f05a30659c657c5b9438144b5834cc2da90c888c16030496ec8218856e8270263dc615447e8c454121916d484aa04ab015b90bc419a22dc8195a4366037581bb661b208028b6a453f015001f368602044d02ba8b74c14a90c8886f80717029d9199e184a08028b6a453f01500563c5bc04ddc33a8348415c80c12309a113e5b6a09c0900f484d8dda832221b291b348d9606cd81c580e42102b0c250dd713770cf7467da19c019d40684035a04a6c5b344df038b41b991b9c8d96036601ba81bb609bb137d060202ba0c2a8242a2329118c84e931170574054781808af74223c48fc100109089919041788c682002121508c888ca44178223c123e84a404a715d98242a1211120e88da0252091f8242a1264225433e81ace43f2090c892f422c98e585b32167882141005107e087e48c8082a8295264011b2c0dda038b013850a6c184a090c852a46db038fc125e900f051d0184909c292ef1c5d04004242a1211120e98490427970e842784828242a2d9d16cc849c087ca11290d0886700cf10b674c6a8b668243214a916d486ca06db037781c34092f495082e59149c060a139f05b44643a1858185c31da1674059c300b0b6742ce0586832742ce882142da90e2c8e2e46cb01b301c34071105cb225f8189e2ebe19be8ce643380339c0d0c49c2126c247e090c852a4322214c8149c0a4f0497a32bd0b42426a31662e5a116c099e139f0e1a4387236581b36071603908403c613c1bc41bce04f10a1109cf445b082a82062236808f2247e08028486444f0227c1054892f445b025580adc8432139f048642952191114ec96e40527032bd125e8b4603130660866fa33990ce00ce70343187c84a704568910045952bae2d9a16d48c2746132403d0bdc5bae1134060209c304864295236d82dac61e60d0006b20c168b678200a1b280dd40dde0415226e8a0c41ba81bbc09ba139d04864295212c812cc24be137613820a548dab436b236580d9c0e3f037d185385b5217d1172c967e0e2908da023d040c83788379c09e214160c18273e0d1c86904338033a819be06840683184988078a7686cb0dab859f85b186bfa36190ce00676066f81a101a0e04844b92890783222403cae9410010d000d160347012111354841a12f7040046c3a36290d8c86700673819d80d000d160347033981a1c04844483a26a90834172512f7114216cd0d7f4c0606c18643a2cdc16ce86b246b3a19c019ce0d870360831dd0c788c57061d864e8807904185b5219110bf005f9184d0401443b93d28365236691b3c8d9606cd8367c0e2c0721070f9032859d90af83380339c1ace0b6745b321678167604854643a1a101b0e42d2090a88ca423221124129c247e1974193a190e8d6b46b7219c019ce06b206c517f083380339c1b0e0d6705b3a2d991676414216ce90eb16cd0cdf43380d7f866fa33990ce00ce7067b81ac80d0c43f6143c3d7e16ce8b6642cf02cec85a416483f143ffc0d1c06b804d3a26ad12ec2f3a0d0c247e0ae03ede0cd08a0709a105701f8f05700f1116b40e2d0cd7052f81f280ffc0ff62c731798275f04004bb6823290890040c466fa33990ce00ce7034311fc85b5238fd0e428d9606cd81c580e1c10360c290d9a4a63100f852b8296814be12a44a1a0361d0d8c8670033b01a001a1c5e86166e0b6743592359d0ce00ce7066f81a100d0404004242a1211120e846e046f97218310097b85d38b96852709cf8200212150d6486b44338033a819be0684067d8232908c884480224822a8114e091f476d01ee8206412150d6486b446b5219c019d406760342033ec0d4408ca42248247d0f088a1b26d905922e3b0401429521911085c085a0b46a1399149e16c913750cfb4a80033a8a30422a80b504d8e08028b6a457302aad10bc1193420f02a780aec0b9645d38b07850d8143078341a380d70169a05e704d6821509ab82e022f391ad686700d71051a046d814c5090289ea44fb04f08340a19c8697c247d0c9c851c0523853184bb05cfd134e84fa09e1052a428884a2094a416d112ec09eb45cd04d6820021215190e864e4a1a0361d0d8c840c4338019d819ee0d0e0b5a84648242a16d111ce859e024c81579151c85d005cd863c82002121511bc08db0206223bc48fc16d12d42135a1d3e07ba09b6234f90d4086a143380339c19d40cdf0341033ec09089287120f05921d1708c6424c88e782c90f1e86cb038681c7e440e080085b444b596f482da226ad134e85ce12f708e70909041e10550644465f032ec2c0c1878146c32ea09d41e2a09d43b2e081884ba134f0464445396948200216d112d409a71d97060c02b90c2686efa1b30390432bd172c93d40e4315ed158f0d960d95082a4306168d86cd8e0f82952305c149e0612453b21c610d9c1bea0ae42b2a147632be0c00531e0b42251a1b2c0e1a25c109ba13970a4e125f089b084906fc46cb038681c7e100f25c113791c5d0fff07f323c5917cc3eee0c248601195f052a4322238691c36870e46cb01b301b360dda06ef81c8427680caf460b940e84cb0b9683788379c09e21412097c20aa08a4247e1b2c377a1b2c1b9a1ffe06b806bf82f3c31d41001090a85b4421401148123e86844343219c019ce068e06b713ac833806848b4d169f8a08169b82f305c082c90eff82c907f682c907da89a304008b4c05b482d1092f826b22edc4d3c3628952428ec4df41001090a88ca423221120089208aa202d0401442d010b84e7c10050a54864443060305813760caf451d84ed1137c883b0983162b10550d961c350a9f215b06fc484d900f8200214a9190e8fff03c283c691e1c078c03c701d980f028e5603c201e180f140ecb078b83c6c1e2c074904ed857400f108602058f85935086c040c466fa33990ce00ce7033c033dc0d640d8a095202d9d16cc96510965902a8242a2438129c044a118f04004242a58a82c720b6743592359d0d68963743380339c19d40cdf0341033ec081888ca4232220bc0948120a14bc1127254904004242a1ac90d68867006750337c0d080cfb02062247d111e232a113c2b1e090a8c87459b05865167c049c0465233dd19f6867006750361c0d6812a4032722c7c0b4c2d9a080084854295257a90ce00678067b81a000d6408ca4232222380894882f0afc0121109048509052f0287809480b66478f233780b4c12f20937015c80f128f0f461522c9821004e1a0a54859102c903c3d0f128f1e42ba02a3c0be20cde0565230a90e0286cc1c5d04004242a337c0d080d8702062247d25480b1f0200212152bac08ca4232243e4105e04a405b32120926ca359e19f68cea035a02d385b3432bd182c309e1e1e84854ad6856e0163e15c14338033dc0d6408ca4232216c10890044904a7102a82002337c1b0e040c49520112016ce935c1195109b1c750400421b0103119be8ce643380339c0d640d8a095202c7c5b3c14a9166e0b3b02cf01e252b2e07824ab3a3378201e8f1e471fa1c850b240a1e06cb0366c2ab286fc0387040d415cc551208008c8749bd856010ce00cf70359055ed086c040c4815219c519cc845403390339c279c068a06c5019390b5204a842400b668242a321d0d080d87085a157884652119108904e9e090a8c87434201a241a34069106938361c123e84dc032721150095093b944e5211e00c0c13222a6e0ae60a8c21c591c5e8d9606cd838681bf615440aa90545d0a120b1f0aaa233dd2a00867006c392a4820025424242c100116360b26078f2335c143c10eb05b3254000d6488ca43380112019be103208008867021b04d7921d6040c458d82c9819be8f1e43380335c0d642d9a08008c87432224f74206a8f1e470d21c390b240a1e06cb0366c0e2c0721030602b98184e86010657a19840c9c8d8746c521b190ce00ce7033b033981a1c040c421b1270830613958200212150c180ae6030a24b54270c135f478f2219c19ae0592050f054001194846442240103120548cdf4252019c00d00241e19f6933e067501ad05b3412a1148e193a09d41e0616d486444627831388164121516d48c874a628528d144c0a27028a028a8145607c107c70323c299c8e3a471f236580d9c0e1a0374026dd219284b904c30265c0bc204ca03d822e591e768a1605cb8271d1e968d274338034b81af60c4713d7064446432190921168c4e066581c39195e8d9b0e430b6a4322252d5294006424845a332c177e0e1a470da36580d9806e6038e04325132e31ba29568e3e436701ba0219284ca02748f1f841d2121127a233ba190c908b4627838691b2c0dc60373013084dbc1911292e949a471d238f91b2c06ce036503868a1e4190921168ccb28771491470d236581b8c06e6071d142c85b52422d1c748e3b438f238f91b2c06cc06cd81b381b6c0dee071f81b601c1c06f9071781ba0136e90c944cb8178409940b96462782ea8175c0c2a456f0305828800f36079703a580e580798076703c9c090c86444793032bd0cb0144602c2a1688125e89470a2f8790835a0b6783c8a1001090a850a0a2801031086c14510465233dd27dc8670028d01a1048fc1120795c1215190e8ce6467381a181b14091f4327214680a4250d2090c852a447521240127e049e213b0486432222cbc0b3216060dd04bb61c348d96037304325132e509a0c088baa136f0cdf4673219c019ce0d3e06c513de870d0373c976c26dd190c8c4f09850baa09850bfe175f0602137d0b6a470d2386d1b2c06cc071d01c700c848bbf18dd0c4f05ff8321927a6184a259838be080289ce442f89cb84c589a784ed8799827809eb83380d3e8206219c066fc28d8298c293c4e7432190c848c4e06338caf86738d1f83300caf865d235990ce4363e1b0e935a43380112019ee13a708c90e3f4390a36581b360e3a0387139a85b5232190c8490954627838fd172c8d9605e301b98864c321d19ee8cfb4338033a81b0e06a10952019390a4214c60d1c8d1f43380339c1b0e06a00952053187ff84f641e3485f11e1f0fff02f902f9c7dfc265c09984a9a1b361c3a27541c7a087220aa0ce41a0613b604ee0f030400452b84a911b0e86c446c52362d0ce006720673833a819ee069406730349808c888c74224013700818884e138d0691069393918200221ac10de1032276214aa130e0a3f13fd0601051d84e085b3216a09d4c17989bec1701179626ae1b3638be16ce910416cd04004242a1150114c040c466fa33990ce00ce7067b81a1811948449123f0b6a432124e5064341a642814422c30a42b9830a4313c0c682e5a11f412a209b8271a090c854a05ff8313c175e85814583a1300094023aa18cc19a20e2c8e2f46cb0366c1c7e071e212b0c2a430a22ff8823c2f2c2e043658725c1488148c43a60d9807240cc10400435921ad10ce00cea066f833ec118e84644224021a820641215190e8a27028a053182c9015c03f4416883304339c341412e44d3c16d1190e85f605f70ace857304d405b5415d0959c33ed19d41ad208008d8746c5219c019ce0cf706730231d119488a6268b05584557a1528153c2e5a0df886fe46cb01b381c7e0e3e212b086a0437040c881f8e3e8200a10f0087420aa0d4014c6267014aa19ee8cfa43380339c0d080682228509db0f0312ee0e2d04854643a169821d6132e433801a101b0e44e6090a8c87434001ac01afe0907424221620126c10d318ed04854643a167016741316048fa4bc90d088cc6033801a001afe048442bc8c768242a321d129605a90483a1939213c1a020800848543592359d0d6886700673833a819be06840341033ec120e848444a58247d11b4049924930e3f07179032857312c987ff81ae40d824bd21ffe06b806bf82f3c31cc17585cb4121525c4321e1b9c86cc1bb70d961c0d10c9495089b7820021031114e044a118d0b9e17f50449119512ca1c5f0a37197505491055059c059d10e5837e237ed1b2c0d9b071f838bc9604156121ae0a961055045a105506700d0106fc46fda36581b360e3f071790418483a23d8206415591b3637ee167c41421b36373e21a48d960703038fc20828e2f46cd8373c1bf64afa185490460c290b6a4864a26dd256492aa02f081559175c2e5a0a548966022608ce854785588200a4325136e92aa02ab215b9108e085f1055040145b522a78153e0b9644bf882a8643a19a819ac193a08028b6a44bf012f8172c899a10550cf7467da19c019d40d87035a044f45b3c100510f408761055048642952191116ae05160517012480928096714ed0b2621f70400446521191105e084f081904014295230ac0e880ec603bf01f200fb00fea03fd01ff91e368fda4288821e810ec0b26087d882a867b81a0089042f28244012470933849a119ae490e2444498a0be20be6091103c7919ae125a4342234390ce006760359035fc0d8c48ce080084854920845080908890745b3a252c0d6486b4448fa19c019d408da024c8337c19f6040c442788c6850f0490d0be20be61e3d0f0f42f907e2834021a091a0e86700673819d81b0e0cfa06b38361824668a5b052f043e45b3c321d24580f0f43ef01f800be412260fc50c8742f882f981e3c8f17078d8335c0c788c77486c8b678765a2f983b8c10010b688a1b0275047e823f88670066f8482d0d048d064673833a819f40690023222329135684d64214010608f441001090a85b442422241d22ca894b067d2247d19ce08da068f826ad12d6042a08190cf7034011658200216d10d08868643380339c19ee068003470339808c888ca42422241d135684d6442b8107012d6103208008fff053b81cd01cd60ea603aa01dc01eee07d007d303e9c1f568fae07d7810140960112d08df2472416ce8b66480801e19228e86844338019e019ee0680233506b246b3a1ad10ce00ce7067501a100d040cfb0808045943c3410050a5491a905b321ac91ace86b443380339c19d406840341033ec22ca078647cba13b810f4087608b184434415410051f2e918c4342219c00cf00cf7034001ac816ce919a03c3221e810ec1002231d0485450d813a8090888ca449b043ac225410051054843e4365236583694100522a014aa0802918303c3221e810ec082a46cf2367c1c3e45ee228e0b6746b3a1ad119ce0cea0341033ec8b2c10050a54915405b3a359d0d688ce7067501a0819f6116308b281e1909dc087a041521b291b348d9606cd81c580e42440e143604ea22410401429523378201e87da4390a28781b3604844483a3668222a882a4275021e83c3410050a54914703c3213b810f4082a4365236691b2c0d9b038b01c848974286c09d41142487ca42583414121509088907449b0252c48fc1215190e85a805a78247d167c193a0d948d9a46cf236581b360d9f038b01c841c3e100f22070c8743350335814bc0a5f03272361d0d8c8670033b033dc0d000d0e024224454483c1b291b348d9e46cb0366c1b3e071603908387c820c121508c888ca42520126448fc2f680bd02e5a200020aa0d948d9a46cf236581b360d9f038b01c841c3e440e169e43a615cc41060ce00ce70342033e81ace0b67487c8b6686cf2408887b4121508c890f0119506ca46cd236581b360e3a0390909584a70127048fc19c00d5c2c5a18bc1632169c05a60242a321d0b3c0b3b048fa19391a1c86760d8d0896125f0498125f040145b5243250864099a084b8aae832d0331832742da9155e855842a81097832d0b3f85b521b980e2c0c2a430a24325136e8baa02f08b968295213b84db435dc15ec865917f50aaf42ac21851185485e002ea0b9686cb0716838b238bd1b2c0d9b070d038fc0e3c42061674059c048fa16a43274121512bc095f123f0b4f0c9d09db1e4f040142ba018450e2c8e2f46cb0366c0d940dfb0415215242ac42cdc16ce855c48240d6683380d8782948a7683390d5a86cb0e3f862706608657a18985cb415285cb4339c67d42da90c888c86432123138189e105c195f06444627032f82c2c2da9190c8642462790648298a148848fc24bd10548db746cd8d9a883586448322238690e1c8d9606cd81c581c7407210309232190c848c4e20d30644438b238bd1b2c0d9b070d038fc0e3c418e17fc2e5a0c84906806658caf85b5232190c84862605df8b96864324180197632be16d48c86432122e9c18cc2e5a1b6c8db746cb0366c0e2c070e081f0c2a8643a1ab81b0e058a42d3064e85cb215202ab417905cb4167032742d582b7419c035942a7c2ab419c8354418245cb42da90c888bfe0300102c85a7091f8615240f830a41b3837f4182416d4864445cb217f8182c32be182c0600195f060a172d0b6a45ed817a45cb42da90c888c2a430a22ffc0c020b9643040caf8200212150f0c078a202d040145b5212f812fc400e1b3e387e08028e3f4390a36581b3606e606cd026dd136c84be04cb882a82062247d19cc8ce70d0d059407ef900f85f30f9782952191119b4066e195f040145b5226dd136c84be04bf01328132c0b9644152387d1b3e367a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19342 23437 == neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19342 23437 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = false) (b90 : f 90 = false) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 65, 72, 87, 97, 152, 180, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| pos 76 ||| pos 90 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b43 b48 b76 b90 b103 b107
