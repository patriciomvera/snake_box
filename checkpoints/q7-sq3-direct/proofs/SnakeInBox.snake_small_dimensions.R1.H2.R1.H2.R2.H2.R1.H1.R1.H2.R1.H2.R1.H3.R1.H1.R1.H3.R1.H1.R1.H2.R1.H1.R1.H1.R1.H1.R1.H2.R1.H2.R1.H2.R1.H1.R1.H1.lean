import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180))))) (.fork (.fork (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 114908697043081)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 114910844559497) (leaf 120900256599719085723467916))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 100615985488007) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 31337759301653)))))) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107160603)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 126945623549545180858433668)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 26940786663461) (.fork (leaf 57727112241161) (leaf 57728185999397)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128105521160329)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130303739125901)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 134702859460773)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 30239992635415) (leaf 65424633258023))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))))) (.fork (.fork (.fork (.fork (leaf 47834057990151) (leaf 56630687883271)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (leaf 57729796874311) (.fork (leaf 57729796874309) (leaf 57730333745221))))) (.fork (.fork (.fork (leaf 57729796874249) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107668906121))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59928551710789)) (.fork (leaf 42336231399437) (.fork (leaf 51132458688525) (leaf 51132727140421)))) (.fork (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 51132727140365))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823)))) (.fork (.fork (leaf 44535523139599) (.fork (leaf 61028197523471) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491847) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 64327135158341)) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 64327672045589)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 65427317923927) (leaf 52232775720983))) (.fork (leaf 52232641470535) (.fork (leaf 65426781003847) (leaf 47834326425623)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142661511833270045606740120))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 143871470702081848601379020)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862863) (leaf 123710025097375)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 123709622460577)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 57731273269289))) (.fork (leaf 57731139051561) (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840))))) (.fork (.fork (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))) (.fork (leaf 132507057823917) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773452495)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554793) (leaf 136905775325369))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 136904835801273)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615723)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 114852675792886373586534460) (leaf 2089087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023825015) (leaf 70927023825007)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (leaf 4309255)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4325687) (leaf 4358455)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4292929) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4260199) (leaf 4227433)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4571565) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4424125) (.fork (leaf 4489663) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4588013) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))))) (.fork (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcb50e8539029d044a556d8d9bb44bd91418727487fe2d43a14e40a74112955b6366ed12f645062c169a0aad179483d0aec52152b0c1697d140e0a6f029c166ed16545a7a2d1f519787ff168b412f6050e2d3681fe01c7c0751077d01f080fa40fdb26b38ecb83ff06ad0b4d0d82d2cc58ecf87ff968b41c9e072a072f01cc00e700e0f26b38729852721ff81ffc0fff2d16968c4b47a0e4f0395039780e6007340735a39bd0e700e0f2cf206b01b3ca8af6059501cc9b47e897b059d01ca59ace8a5e02940295c0b324e0b1ccf5a2f25c5d9eaad17968c4b46c51976cf2160b4b3d76796b45a5a2f2d18825ec089968ae1ffc58310ea50ffe2cf48efb87ff165083fcc293918bc8ffe2ced932e4b3768b2a0425821ac086812944352235391a940d4f06d381ae81c0c12402cffb2d90b05a057a03fc038f80ea20efa03e101f481fb607ee07dda3b2d0fc8cd674507814181eb48f6a670623179b3b60a460c90863c852721ff81ffc0ffa072383aac0f0007c603eb01fc81fde8ecf47dfb359d35808599052f014a014ae4d801faf485a059d492183ff03ffc0f02d82d1cad0c9bb3770fff2ced829d814de0539049d9483d1cdc0b67b3b30ffe2cc50fa683ff03ffcb394d942049d9161509340937072b0397c1cd40e6f65c5a243d0be566f20ffc0ffe07ff83fbd0ff20efb07c301fb81cd6d197424c824d8121e9955298c91e483ff03ff8b35a0fee07f7a1fe40ea40efb07c303e980fdc2b6c28cba287ac14c1ff8b05658312ca116628b30c8a0705371483da42a1ab42ccfb60b41fcd666e1ffe583f0394a73b65c5c1ff8b05a194947fd0391c1d56078003c081f181f1c07d603fd1662c1d9e850e2c970790850f485a83ff03ffc1f5cd82d0e6307fe07ff965fc1cac0e5f0735039bac9f41ff8b05a0ffa072383aac0f00078103e303e380fac07f207f301fe81fec59650767b216912f604e6094a221ac0d548fbf46ab0377c90b764f6149c87fe021a021a82104879047dfa1a911a9cd9314282828381a940d4f029703db90f5c8da706e581ba40d740e062c77164591fae8aee05431651cb1de851c8d3107fe04e50271c0f38d6891e9507fe07ff83fedb05a1ce6b05239beae6c8a4e45b7a1ff8141e050603d723db9924c0c5b462d230f978bc1ff812f6456e45551644d17942aed464d834991a568a1f064f832ac19fe0caa0b3a042090ffc06a446a7235281a9e06e90703164598e4a57fd1faf07fe0d600cd283f341ff8b1ba07ae450d0326c0ffc58ee07eba212c10ae108243522352d1a9c8d4a03530353c0d6c0da706e581ba41ad606ba070302cacb1de847e045b8147008ec88da4c9c829dd1394089a19a5205fac1a090f845d830fc21048b6f435221aa11a9406a906e301bc80dfc06e21810b01c50bbc0be742e892a0864d8287cb15c885f084121a911a968d4e4354235280d4c0d4f0354836b81b8c0d7b038301ae81c0c06e202bf16318b180243e0ac0045c02d402c590b14861e0a930b6f462f21580b15e84940475824a80c78d7fd6c5a02c5d0ba2152616de8c4e030f032591777019a32b2317a0ffc0fd7454316138a41e85760d60215e4b10c0f6e45958456119fe8d065e7c0327c19561ff8464f034980cdc16740cd503d290a44108243522352d1a9c8d4a03530353c1b4e0d7b035d0381814ee8a3a0487a11a8cac413d8b0c01ff844258215c210486a446a5a35391a9406a606a781ad81b4e0dcb0374835ac1af606e8035d038180ffc0b2b0ea783d29b0ce090f4292065612126092a0b69047e051d0236814ee8476452501230ca1c2939138c094a2c2ba59d108540c9e464f8335d090c100179f01f994d3a1610812cc0409443f811608d4c1ff809c009ca03ce2f3e01656584308ac081f44124084b41ad0b2b22cb05760d6022a6855b41ff81ffe0e56072f81cc41cd40e6e0737a1ce40c9c0a1fb0530c5e4849841282da41ff81ffe075643942273c15f5483e56be25e6a41f57126b9a95cf5b046ab5f12f34d7287ff95e8109c005340535844a5139e04e404e5827381c9e072a072f01cc00e680736039c0383c1cb4872c65eb81ca518bcd7fd2be215fcd0c7885a8022e15fb915ec557a02da232382b388d4f06af01af2308c31790d488d4e46a50353c0dfc0e06062da18f10c3c58d618bcd7c4031e35fb515ec56713cc157eb2bf2090f862f21ae10d748d4a06a795f55191c5672080285b02beaa35280dc0409542bf0187818b68dfe4da921a98106c054806e38b17852723ffc0d6c06e9037f016d160420c5a462da16201cb686210625028381294072e451f5690852722db916de8fff0380a38190e088d4a06a7835580d6c06fe0377056711aec3021062da18841cb6861e0425848b4141c094a0517017250e648bae062581cb9147c37972b482abb416fc85fc715b0a4e47ff9483d96c80afa0d5a015e015ec0e4f0395039780e600738070781cc98a9257582bbd95801a624c5350523024ac0e5c958d46a501ba40dfc05b458108316d1cb685880282157780e528b2e97c30fff053315d6d3c1e07294527231791ffe574a05970396d97c28c3f2986ac0850a0c06fe46ff21cb91a9406a6038081c14209c40954378018f132bc9b5244af018300a90175a3570cb8b2aee4921852723ffc08fc05a82ba2b5d08ac00851c072db5d283570cb8b050715682490c29391ffe097b0f0795cdc394c31790c789f8f80db0c5e4647819282b3890c40b690ffe07ff838fc1cd6ab6c2af25197850782cba6b3c17c821c68bdb02f8837690ddc8d4a06a781ba41c0c572915b65197862f35c84a3ec85b6429a0ad7c0b5015d00c790fff25b21586097160c1b0d5c22be80af0492162c12393c0e540730039c0383eaee43ffcac4688db2b731483d0aec4b642b0c15be50be405f128cba6ae115f41ab40d60215e08b048e4f0395039780e600738070795780733c3ff81ffe56f40735a10d28cbc3ffc15f41ab40d6022bd80af00e4f0395039780e60073807078399dabc61cca1ffe04e00535844a556be2b6c44e781390139609ce072781ca81cbc0730039a01cd80e700e0f0733a39690e58d6482b4ba15e08c061e606b3882d7c08028a4e45b7a31791ffe063c4380a1c091c0c8d4a03530353c0dd20de606f701bf884968d6b06a7056710b6c8c5b4246018603c92084b0916811d98bfa860e43992211810540bbf054302cac11b4c10e027b0396d12940a0e05170695955da8d2646952327c0ca80cee033b1b6f87ff83999ace88576057b01cc9150d5a2608ecc5fd442581180105452be4882afb9852722a5c16562ada08ac233fd0d008d065e7c2327c0ca20cab02940295c193c0cde0673834980ce4066e0b3a452e8f30359c486cf221608028b6f462f215800b600c8e03240567118b48d4f037f237f90e0086ba06eb01bd00df00d4a035303558121e85b64307235a80d8206cc036801b001b3c0d6f02460792417fcb77c023b22dfc5fec084602750236912ef3ada149c8fff05e50306c21c685f10f30237690ddc873245ab035281a9e0a860374838181656334a04258399940588aee1ea522a5c0a500a570507033fd0d009e47464f819441a1e069e065d8346c1a5d149e1ffe561e44e78273897ae1ca6a41ed6182b0b217c8a32ecb8b92430ffe12f30e3f852723ffcabfe9ab40d6022be815ec0e4f0395039780e600738070781cc91cce872965eba2cbc12f64d25452f014a2aefd4d6a9f2429391ffc0fff03fc038f80ea20efa03e101f481fb60e6b68cbb32d50fd48ecb44bd82cbc9a4a8a0f028303d691ed4c926062d2316d18940c4b821d4549252945490f0786ae11657527e14af382eab60c53523c90a4e47ff957150a0a0a0e03972396d1176444a061f91140888855ca45330291c13cec54a027e0476853ba1470121ed4aa02350476862f35681ab4655b6422e114d42b1a8d4a037481bf80b688588031e2316da94a381aab588d4a035c156c10b50557a0b69090f629a812508a9411da18bc86b60374811d90b68849402d4101b48a6a18f218bc892b03251f8faab6211f80b50045c2abd016d13f1e8401462f232380c90159c4af4a353c147406f4037c156111a940dc6037f031698bfa90e3420e037790b1486a9a98b06e006ed015f821c60c5a460f237f93c9206a606e38b168200a2dbd0ac006e94375235280d4c06e006d78371c0afc058a458b2107091841005149c8c5e47ff95404aa1e551a46a501ad81b1c06d206d3837180dfc0476453ba11801096084622fea20a808340837020e154e51bb686ee46ef21a981a9e06a9036101b280e0c06ba06c5838180dc4090f431e215f808d40b174397230fc1476d4a1064b218840c4804bcaa4d0a4e45b7a31791ffe10e3062da31690c3c062102e4a312c178c062405df81cb90c788702435301b28137e0e5a451f025985f7289f7464f819e919ae06510af92349d576c10050dc00dda02bf0438ca958c095420e01878162ebd3c18b70b660cec010050d6c0dc6023b224a88bfa890f420e01ae90b148d4f0370857e8200a2dbd18bc8fff0453022e811760e5b6a6222d98209c8d4a06d3836b81b8c06fe053ba1458a99a8618030f1534421c605c962a483169175c0bc6020a23238177e083a031e3528c0e0489df43530212c19dc8cef43650327c0ca209bf064f034980cd82ff71cb506ee48562353c0b6046da0ac00c5b4871a2f6c1bbc85490354816250dc415faa98005b44374a352aa56410050b1054ac46a501bf818b690e346eda1bb91bbe86a606a7835581af606ba070301aa8121e841442349958835c06d48487c1ad98a948d4a06ed1150604ac353c0ddc438e0800930516dd060c0607c06e859d14d24149c8c5e47ff8287ca89e8bca0871a30680bd40dda46eda1bb91a9406a606a78369c0dd206fe036101b280e0c06ba07031519514cc54360487a247c2092884b0a8287ebd19fe868046832327c0ca20cab0693032b80cdc547142828657c3974100518bc8fff0cd5039690c7885b00caf016d13ba8884608fc89bf852723ffc14eed45a0487a29180a48084b0397239690a0a753e149c8fff023f064ec18aed3414282828380e5c8e5b4523c10ea2a494f3823c8454a2a18a11f8a86c53e469a0a1005149c8fff0282828380e5c8e5b445b811d9108c04fc04ff0105118b4883715ad0dfe852723ffc0a38535c45070e5b8200a2dbd1ffe090f69f094fd114cc54170397211a808ecd3d1041b01051108e541946a50359c0dfc08bf462d2316d189610ac2b4306cc03681c75862f213d82b0a0a4e45b7a31791ffe0c5a462da18840c7887014381235280d4c0de606f701b281bf40626454b82eb8178c0bbf060f27925134c09bb072d228f810961d4f5a212233c111c69ee08028fff042594f91148c0524024a01cb91cb484764ea7a20d817960414441d02a5da214317914ee90421b4f0a4e47ff81414141c072e472da11a8148c047669e8829dd2bd28daa46258353c821c6c9209e004f21c07c52c852723ffca63253ba039723128148e159c4af4a31691a9e5375437f21af8141c0d4a072da1470a61a846a22670a4e462f21414a6b6535a69baa18840c480646064702a5ca6b8090f69d52353c10974e8a16de85600377037fc0b928c5b45d301878d02c1001149c8b6f47ff836581b9c0dd6037a01be00b688c1e4849a2bf833ce5382062da7925174c058804d31025508ec8d4a0230117f533bc09be0415010251cb4888e051f1a7b85b7a1bf91bfc8d4a035301b80812a9b5246e3815f8174c0ba7045d0b178200a567118b48d4f037f237f91b9c0dd60703038381a9406a6037814d70121e9962604aa41380c1805b44da92424d106e041c030f05d6823f53418525d341853ba369d0da88daa46d5a35280d4c0d4f0354837680e020de706ff81be4a5760c5b4f24959383312331d193e0ca6067f819480d282aed3f5f08ee47ff8212ca5288bca1576a2f2c1a4c8d27434a234a91a568c9f0328832980ca80cab066b833b80cb00d1e0663819d8195452ff072db4c34a6248488047db4b5da63c531a062f2563cace43ffca63415e9452552a08310d2d685b7a1ae10d748d4a06a7858f80ddc56a6121e86b848f2235288a6a7e560a380a370487a1ae10d7491e446a50353c2c7c0de606f701bf80ddc195b2b270b6f44eb94b4d1a940da7037f0316918b68621030c14b850a2c52e9696b041250910090f435d247911a9e06240b1f372a87ff81cb909d20c4a1a12047903ff08a3a121f08ee462f23ffc14ee8c8f08f20243d091008fb696b14a8439742a5c0b5808ce164f08ee462f23ffc0d7006cc0368037680e02090f42750122011f6d2ae0397314348a201ff8451d14aeda57c15631cb50a4e42710259826042dbd18bc8a774af4a36a91b568d4f0354837fc0df2063c431204520ac9c293918bcd2a24533028e83ff0863c44e302528189404c04259406f87ff94a6c1cb4888f054b8d10912ce539e0a4415e9454b816b00c42344242330b278477231791ffe1ffe4a8287ebd19fe868046832327c0ca20cab06578198819d40679068b01a381a4c069e065d833bc1a360d2e0337066a81cb4d237072db48f0121e8488051d023eda4a08d4a0352037680de2070108719499c0e5c8522229415e98200a293916dc8b6f6284228fc8a1a082a02a202619082884b204b58109016fc85ca02e4a18180bc88621054b816b0119c4442149c8b6e47ff8369c14ee85220397314218a1a082a0262226198bfa852c04b58229808b80b7e44efa30dc733c1ae11a940dee037f058a08f24275c146e04e829168243d0d708d4a06d3829dd1494479211dc8c5e47ff8122011f68a9702d61487c0e5c8522053ba57a51b4e8c4a20850a4e431731421147e08ce02a20164509f48afb4623c51483ff03ff81ffe0ff647f722be873742dbd18bc87fe07ff03ffca3ec8b8a05c58171818ec0c77072303aa81fec8fee473721938211a8dee46a501a904c2a0f1f62830420876743ff81ffe51d7453b029bc899451e303fc81d481df60f8607d301fb81cd6d1975871a65090932093699a707fe07ff824ec093409370394039581cbe07310735039bd0e727de2a0bc518728cbb4628a320d194032714700a3968ee707bb924a43c443ffca38c51c343a5146f4398c3ffc1cf651bd1cad49292492239fa8dec1df00fa249291e37040168ceb46dd104e4fad0435518c8200a2dbda340853c053f015041c5c074803ba01ee80fa00faa03ec820680b82078a443503e5da3420b3a2359843b239ec2cea7e5d3eb424d0859ca31951962490b14180f144fad249b518ca5bad18f876b3141875b410050820041124948e1f83ff518d87ff03bee7fbc1e067f4c1dd892523c5a16de8b8e05c7c92a8200a2dbd0ffc0ffe07ff825eca240853c053f815000b900e2e038c01d200e94077403dd03ddc0fa007d107d323eb90fb207da02e081cc50c9c5123021a029390ec2cd25452f014a014ae0a0f028301ea90f6285f20425821ac1f2ed14e46f721be51a9406a9036f01c041bae493b462f216640f9ccd80081b8f9a8308a1841a2764eb828a08243da28407ce66c003e699560918fa24947b9210906b846bb235281aac06e9038241df82cc81f399b000f9a460701820a2488d4a06d383798a256512e451b995b862f229dd148c552e18bc8560028e018f117fc895b0443a9a88380ce498503814389ace1d86080287fe07ff03ffca1e28410021d01218121c070843850386c1c540e2f071d838fd0e4407244727023fc120c2f6643270357d0d6086b246b3235280d4c06a906ab0373c1bb4070106f38375c0df410ea155c0c20c83beb5bf038d335c9140e050e25940e1783ff03ffca0d0506e683c0393c0e50072a072b039781cbe0730039a039a80e6c0e6f439c01ce41c1e49250399341f0a1749e0f45b7a31790d488d4b46a721aa91a9406a606a7835581b4e06e906f3037b80dec0e0606ef843a85f0433de0308a184125b4195b45bf830590c90064905b5229dd091c4616149c8fff0394b349514bc0528052b8283c0a0c05f2072da1cb9109650aa07333360251741005a1208c3e04af1426d1a942ab846f7a1be10d4c0d4f06cf035680d880dffa12d04014356036180d9c06fe026323159108e09fb021b220d827a542291a940de606f701845556e656e16de8dda03788aae10b9286f8425d0181418960d4f1669035680d88259e086d0fff05038143896501ca616de8c5e43ff141bd171e0c2b030b01d6495da3feea00d27ba1ffc07f9077d83e180fdc195561c70ffe07ff840451c0c8d4f06a70326c0ea40efb094a0e6b8200a1ff81ffe0b2a27fdb4015a0a28827038701e051e0e0e564327500683ff141301ff60fae064dc9ee8200a2dbd1ffe064e281da29f814fe071803a503ddc0fa207da0398b40f499a83e5e08680b2e0ec30fff2814a1218121c070847270bd991abe86b246b3235280d520d5606ed01c041bae06fa087541df87ff940640e500e5f073501ce4924a0732459701ca50a1c05f20ceb8778d24da38c00b6d0b6f462f3401918560616072583abc0eb2078203e401f600fe80ff7021a01da57fa888db25942281e493d3eb67d943ff81ffe07f9071f83e981cd684340765b32e4165d32d61ffc4fc727fb12dd48ace1e3a1ffe4fe9432713fb50e30074a07bb81f449fcc1cc61ffe4929072ba387e7e541ff81ff60fae90dd040145b7b3f290a780a7e02a0838b80e90077403dd01f401f5407d903ed020680b82078a628301d858d66086a07cbb1cf50dd28d4a035c0243d143f3ae29252079227d6cfb78200a1ff81ffc0fff041381c381df687814783839591dac864e27d6914180eec886a1d6d4929078d81e201e2c8e7e926d492526601330c1d2e077699750aaa27d2214400e8c0ee603e013e9492523c3e93e133de9f3a8749077503dd81f3e261524948789a7cb211380e780745074f0985492521cfa08028b6f672421278094204a204a30251c1c340e7b077383bdc0ef80efe0783010300b8405c4278d22ca89e7a4f67279693ae09df4cf7b46a54f1d86e793ddc0b6c85a89e3d0a4e42b001ba91bae86a60354836bc1bce06f902a493da41d6ccf2e428447fc88b98434678f53cb418bcceb827a60243d0d7086b946bb235280d4c0d5606af8369c0dd20dee036501bd80e080b6b61158226d9e9e0c1f43240c16862f226a820f218f2110e0a3a04d5a36391b1e86c846a501a981aae0dcf036a01ba81bde0dea27190b6ba797b3cb49d7046120487a221c147409ab46c72363d1a9406a6038081ba99a553cb679652dd075b42cba49bd3ae08d6acf1d46a501c04669486ea46eba1a980d520de7037c89779181c7e5216561de61abe06e9084a85b68527339801dacc506075b2212c143e0b3a275c13b899de405b645b5a2d7820fe8d4f06cf81bf01bfe4ef803b6227189df485a802460123813cc0ede43100283818b68bca436b090f581686b8a35aa31791236048e031e24e984d5c1ba50dd48dd746a501a980d5206b803808363c1bce06f90487b3b91110e654a32b61c4b18bd0a4e4777a2bb89d668505050701dc11dbcced04374a1ba91a9406a6035c03678121e851c045b89e6862f215800b6c8b6b675da35280d9c0da706d7015249d7c235d4324041fd1a9e06e11bfa015fa35f428dc13cc88bb847b06d006e793ad82d94247c08fd24d218bc864a06470500a73c016d916d6cea946f721be51a9406a906d58dfd0827431799d068bca102faf02c3f5e8cff46832327c19560d260337066a81db6ce92060fa19200c78870160cd035281b1c3ca384970c5e460b93a140c78c22942d801b250d948d4a03530369c0d7237f4121f070243531ecf83083077d0e02870260cd035280d4c31c146d3837980dd138ce18bc86e946eb2375d1a940d4f035481b240e020dff037c939ad1795231618bcbc0b0fd7a33fd1a0c8c9f0655834980cdc19aa21150edb821a029391d6ccb284503829780a500a5702f9122451b0c86c446a50353c0e020dd6037c0184183be859903bcb39249c163bbe22ce317a9c848709038a038e84c2a49291c3d4e0a249481e441e3c076a078d03c6c0f100e7e271aa2ca824d00b2e92434e2d446dce2e823f0317922e685b2451d10798d46271685273248596508a07052f014a014ae0a0f02830675c3f881f770ccc01e191e1ccb0003c622a189c282aa81ac583c5d9b009158519492dd862f22f2821c686ee46a78381810962b6f0c98890f8425cd80820022db912f64ddf449f024fc09400e7a03b903bd893e01bab266703b5d969e4df612f3897a14bb44dcc0c210a4e4286014280edc8edf451704a510d488d4e46a50353c1bdc0e060308a184117ec0bff096d03b6909c20a3e0267243544db5375d9bb6923d05970e768597010d01d7e0eca4c2b4a8e26e7a3a380f820434075fb2d81140f35da9b9a8e9f4c2b4dae4c2b4db505b7a4a51085806a446a5a35391a9406a606a7836181bcc06c207030656d25b40b7f02ea013195546897a423f136ca679c1ba10d4c0d4b2529090f4523010c00858aa9208028450022901d50102e08fe024113694086839da149c88db25a6a281c14bc0528052b8283c1d0c85f20ccc0675c9b1ccd8f26ca8aadd7bac37b91bde8d4a035301c040dcd17ae0b32d90a1d34884b26c001d390b3247fa461f91110604289e7427a228dc12bc182d3f1f0400447722a18733c8cff434021a09193e0651032a49a692f392d3c95c62b3d99eb040143ff03ffc08200486048701c211c8c07246265066617b342dbd0ffc0ffe07ff9356517160e4607fb23fb91cdc864e057d1249496f63efa080287fe07ff03ffc9a964d25441301d490eac8728432702be8924a4c181d2f040143ff03ff81ffe04100208821ec090c090e0384238fd0e4888ff0483113284bcc064e044da357d0d6086b246b3235280d4c06a906ab0373c1bb4070106f38375c0df410ea20efac08c22d235bf25ba071a83ff03ff81ffe4d0f660c01fd81fde8efb07c303e980fdc0e6b4caa934450aec057a03f2332b8143c4cb998e54b4d453b30e387ff03ffc9a0e0efb07d3039ad996acc1d20230c9b03ff03ffc9a040fae99a30fff266b9330099864cfb4ca482bd839943ffc924a0776265d073292f392d3c375625da999b0b6f462f297684bd08610660e84a51085806a446a5a1aa91a9406a606ab01b481b4e0de6037401bd81bbe195b496d02dfc182caaa34324811f822ac29de1ffe073144358f9785f343788487a571c377439bd1276194993dd33de252912944218010b00d488d4b59ef035280d4c0de60374327387ff839a999763eea0ffc0fff07c72397d1ef49949924b19494c2b07fe07ff0326819363fbe0ffc0ffe07ff83fbd1cd68fbb42be304e820022db9152e08ca264f127cd569e34d81ea522a1c0a880a86260e02df908128c4733bd08ee45b7218b925ba84290427032790ca086524653a32a9193e065106530195019560cba065f033fc0d0c0ccf066b019e81a3c0cc7069f819d80d180d2b13199301011cc99de457d8311c188c260305bf218e1116c8a8705a702fdc09122b5a11dc8b6e47ff03da9924c4c1b457f02a5c983a4c3b496ea10a4193c865043292329d193e0651065301950199606680677033fc1a740d1e0663819d80d182633027482bec989008fb662322a1c22b0cc3c05cd02e5c1eb4845413bd05ac04630591852723ff898780f5a422a028bc13b484ee44abadca430e5307c62f4100111dc8b6e462f23ff893e6ab4f1a6c02a1c0a883d4a45bf330700bb00409464f2194933bc8c9f065302318197c0cc71319823ed11d4845407ad230fc8a50315a4bb2381a08c9298a1ffc07ea454349f483ff03ffc97c20ffb03ab01e041f1c0fae07f301fe81cdec85a449d825ec96c09ac0450f0326c9804084b98070a8696e54c0097fb485b4810929483ff0166496023f5e16de8c5e43ff12fc01edcc926062d2316d18960c4a24f9a2a1880c23f5e08008b6e454b8d360119449f35ea52a460150e054405430abe43048840942ec19de87ff8193896e80728072b0397c0e620e6a039b01ce65eac3ffc8a0c395e971485760d6032e2d0be44b95042592f1d0d288d2b4653032ac198e0caa69a34bae432923298198e263304752229856320fff24f9a7c7c7968054217de8399d1cb68599061f8c0850dfc8dfe46a501a980dc00dc725414ba90ca8233fd193e066269a3040045b72d3450cc48cc64663a327c0ca20ca6067f834781a2e4b960204a2a680ab48a87054312df45bf415124f9c32f90cc28c9f032a032781a2c068e069301a0825bb2e1e8a0c6ae296c08a6f029cb777820022db915dc195064f9a2a1c0a880a8605bf2102515f60464521f07fe07ff03ffc1fec8fee65ba0e6e87ff4b3a849d82bea5b0423b9149c8b6e48ac2232811cc88ae0455013a011f6b72742d6028fc0bb127ca1ffc0fff03fb22be839b41ff81ffc0fff25a6a1c880ea80efe07c503ea80fe007fa47fb81fd90e6c89cf0327098565a7460bc6afd141878f41ff81ffc4b334808a38191a9e0d4e25a1a3e990c9c3eba1ffc0fff259ca19381c7e0752077d839ad252845060f1d07fe07ff81c900eac0781242e0e6f83ff03ff81ffe4b2807fd83eb81fec0fef4737b216909cd27ba1ffc0fff257d914181e360788073f0387c1cae8f1f03c5044a40f1c8792076b01e44165c4b07450b83c3910960400589086a6115dc0a971a6c127cd11942c5802ae21510523124d633ae084b189083c5d9600078c454349f38d1b216640b6ca06342d447fd84bd8273816de8c5e47ff92a3895d68b8e05c7830ac0c2c0e4e03ac81ce5143c05f294190fff2571238ac1d1c0ee707bb8397d143c183a24810b6f47ff92b71171605c607234a668200a2dbd18bc8ffe07ff92a9914fe0540038c01d281f4c85c10398a28780be40b2e2542b2ab0958686e946eba35280d520701037c9168862f32af51bdc8d4a036f01c0481bc18450c208c0e062f241080ac00d5f06e5837985c940c5e4aa5a7e40cadcc7050b6cc1df448d932182cc91ee48c2405b645b5a16a17d3431791ffc4a94477da28780be4489146c321b111a940d4f0380837580df0061060efa2ca822cf2a16165c4a85456b817c861c6884b5ec90ffe07ff81c780ea0077c03e881fb91cd4aad83299040147ff929ed082004110384239181c9c2f66450f199885b7a31791ffc0fff250e129ad171c0b8f0615818580eb207f9439ca3f69143c0599924f0b6f47ff92991171605c6075509854737417c8143d29865230abe61ffc4a5643a503e990f9c859923dc82dad0b6c85a823ef47228200a31791ffc4a47420901d490904074e4d1b216643f1e8648064701841230e56721ffc0fff252081fe01df630ce1cd7040145b7b28a80c20ca304251025180b8825e243bca36190b320d4a23fd31ee4833449380b6d0fff130a8399d0b322063423f484d87ff837b90df08d4a06a781c040d8825e212f38399d0b321a365031a16c12ef43ffc15fc0a86250b927d07335285593e83a6a16de8c5e450f017c894168b8e05c7830ac0c2c492618ad0c5e47ff127d91df68eff12f1236191b0e86c446a501a981a9e0701037301ac41bac06f80308218f10c90109716d5261547cd2212c69b0e67a8048096f09f11bab17c1129483ff03ffc1ff40e47039203aac0eac078003c081f181f1c07d603f903f980ff40e6f6437210d01d9ec94b459502878080088ee452721ff80ac00599059b83f5d1f7e8a86042584a510860042c03522352d1a9c86aa46a501a981a9e0d5606ad8357c1b0c0da70374837d80dfc06d906df01ae81b740e0606ef82afc90b6499b03f32e67919fe868043412d361193e0651032a029780a500a57064f01988199c0666033086b5811f688c602d6011c98a429682149c87fe24c4a283c0a0c07ae47b73262c098c9027425d030f8154e0c56623e813f92c84256c3270833e92ac34d8062f240d816de8b6a45a5125ec098c9c76062f311f415ce9161121f0b6f462f325c916fe0bab05538315915ce864620ff0b6e45b7a1ff80b928bae05bf3258c1edcc965055ba41fd152c060915cf0b6e45cbc95e862f2312c18ac9f844278993083ff02328522c0b0e445701eb912b61095419f0d26434a234ad193e0ca60655832f8198e0caa131984b75b8e42878252886a446a7235281a9e0da7037481ae81c0c05b645b5acd286fe8090f448fc93482db22dad66940a1e805b0a1f1d6d3f54683f2af908130b6f462f23ffc92408b8e05c7830ac0c2c0739649381e498a0c46548baf0c574c1786fe85552fde87ff8395d8a0d21ae8bae3ade08028b6f47ff921a890eac8b3429e029f814fe054002a0817201c5c074803ba01ee80fa00faa03ec82068103e05c105c381cc50f9cc8e1449582d7c12540f9a647d01e298a0c0761443503e5d8e7a9a080dd308ee4527217c80868437803b0a3e5d671e084b05430e67919fe868043412d361193e0651032a0297814ae0c9e0331019980cc21ad611f70c5e45b5a1ba50dd48dd646eba1bb11a9406a606a781aa41aac06c1036481b781bd607010357037dc1bfe06b2037c81b5888fa48b4053bb23110be441780c21078a628301d850ac0089b48caa11151354046a0269028dc849084bc04dd0188032f4315e9124317a08028b6f462f23ffc0ac0488505b5a1ba51bac99d746a50353c093c04a204a3038680e780eea077f03c180b880e5643bca35e80d9206d806db81b780e0206c4055f92244912095bf0c7905f24bc50ed6628303ad910d4119544dd011a81db687704d2892210777d1ad0827429391dacc506028283ad910d4084b03bb22bb8150c0b2b054b815693a9eaddb19ff07fe07ff81e041f5c0e6f643731ad0c1741ff80f20c85a2320c5d783ff03ffc15fc47de242681e041cdec85905b5a1ba524340d4a0767a1a902529216a0be065460ffd213a18bc892b02d8018f10ffc0e0646a7877101a9c0ecf494a114183c842dbd18bc8fff241b0395833ae1fc40d1b216d90b60104e431e235281c0c8dee06a781bb82b3890e31c49a18410c228bbf22910401452722dbd18bc856023ff225ec8a0c47fd05b5a68d90dd286ea46eba1bb18f72849e025081288128c0947070d03b981dfc040c075b235280d4c06a906ab02f281af406c9036801c040d5c0d8f035901be40dac084b031e256fc14ee84964235026e811368770476da1115135405050271013288472307e8ff495b78fed47b963fb99d785b5a68d98f7285f21dad040145b7a317912560b5f02d80413914ee863c46a5038191ab60d5f06f70353c6726889b495481bb82b1209aa0e4e2967c0944172608028b6f43ff03ffc0a780a7e053f815000a8205c8071701d200ee807ba03e803ea81f5c87d9040d0207c170e073163d801e290be447b905b5a24ac2b6e104e453ba35281abe0dee180fa226d135418460dd28dd646eba35281a9e06a90380837fc0df31e0a18bc897b22831175d10d40f97639ea1ba50dd48dd646eba1bb11a9406a606a781aa41aac06c1036481b780e02070506e38379c1adc0dff037c81b5888fa0f9a45770212c8f048bca23c40162911d6104e031e256fc8cac3179209c063c4adf91da08f0229de82f21842152e040045b731d4119ae866e63b12327c19560c9e0657834981a5e0d06055b2f529150e0544058d82c6816fcb7180204a108915b62eea149c8a0e028281ea90f628c4a80e30b6e466ba19b9193e0cab068b01a381a4c0d06057d82ad9150e0b7e48caa118008d40594462387b1a3a38315d192c85880607811d90f40846a0af907b1862f2191818940c1f4d2721ec5097809a60af9026ec3d0416d916d68b4a05ab0287c8e388bca1576a49b41a4c8d2b464f832ac19fe0caa0b3a11cac8d6c3e6a15ae47224495011d98e4607ce454302cadccf41621532c3179121e86b846a507e3d1bdc48768d6c0f9a457711b148e0c090f435c21ae51a9406a606af8369c1bcc0dee0374031790b6491734adf8192014eec642183f091f0495816c012540a9704258293916dcc6c7457f056dc209c8a7746a5014581abe06b606f701bf83938bf80180fa226d08ec84b203d5226a8087c08a602c4046cc183e8c5745ff818848da08c9f06658335c19fe098744c3240a514be094f048b041e9198c8cc74328832980d30069405dd0b7e8200232781a1e0d160347010250ae28afb041d85948d03a3528d96c2939141c07aa635f224ac125411ab7f01090f435c235281abe0dc606e58425d1176682616be4612121f0d4a8497047e0244029391096086a07cbb1a45140e0a0e028281ea90f62851c234f016d916d6891b234f87e2c21fe226e8d2e86e94376235281aac0701036b064e453bc31790b6c8b6b448d82d78264218f2143e467d4374a1ba91bae86ec46a501a980d520d5603808379c0d6406f9036b0f39c18bc863c4d2721924f44c100118bc8fff02db22dad169405a8048d812380f9c8a86098da35280e02334a031e27e2c1f34b7f446470192016560aee054b8e6791b548610460fa1a011a9e0bca05fb019441bfe3cf80882232d81a360c574220a186084a42dbd18bc87fe07ff9190518560616072701d641ff68739432702ce8143e10824352235280dfc315e1354226e0ffc0fff2319a10e8090c090e03842386c1c5e072443930bd990c9c19a372c307fe2317a19380eac781a1ffe46292312a3a381cbe8a1f24d30fff03a8039a9243465320ffc0fff22f60393c0e50072a072f01cc00e6807360737a1ce01c1e45825d6722aa81794460642cd460f9e050c5e82b00b1752cdd18352c481ba618bc8b6b450f8438d40c686ee42d8158f87ff8399d165717e20d6c8d6e46a50353c0e020dd666950401435601ad810dc884608ed0b3a050f8438d33ae1f770ef1a7f101bb485b646a501ad87186e31a8bb317a218bc856002d52f29884121a911a9c8d4a06a78369c0dd206ba070302ce8143e334a02db22dad6fe915a60ffc35e20ead07fe07ff81d681d9e8eca075f81d840ed2076003b403af80e74076603b20385c1cec0729470b019388b048afa05550eb391794084b22d011694149c90e346ed21bb91a940d4f06ad8357c1b4e06ba0487a247c8b4e8a070507014141d76875e4523029dd146ece4e8b0ead0365d90c5e45950438d1bb491f10ddd459722c522ca816560ec742d40438d0b6c918f1bb50a4e4503828380a0a0ebb43af2438d3f88051c0377229dd1a9e0a4720ff4587444384c74871c293966681d721ffe093a049d872983ff03ffc8af20ecf43b481d890e52864e057b3f5583ff03ffc8ae20e6f439c81cc90c9c0af67e2f07fe0ca4915b410d43efe0c9c0b3a043501f849344243d125677120ffc0ffe07ff81fd81fde87f803fc838f81c7e075103a903be80f840f8603e903e981fb607ee0735a3b2d09380c9a07ff09c5d0aec057c02bd03eed8a861f92225c563618bc86a446a7235281a9e0e068a2d4532050fc54088719645862f242090d488d4e4355235281a9e0d5607030377c21c7145a18bc8a4b064795c98595031792aca8c7f303d1e4742d6451f862f21b400e0205014625063c83172223c328c05714b392180a2894111808cc249e0800888f0ca3067042ce4afe20204a17f010fe13460c78963e2c6b0c460b39218e116965c46149c89c605173797820022538769e0409454d15e4820025798204c29390ffc0ffe07ff8236c0a1044c6453b029bc0a7244ca227201fd81fdc0fef43fc01fe41c7c075103a903be81df607c207c301f481f4c0fdb03f7039ad093209360487a7ddd1ffd115a0ffc0fff049d81268126e0e4f039401ca81cac0e5e072f81cc00e620734073501cd81cdc0e6f439c01ce41c1e090f4fbba2bd80e64885681870ffe07ff81c21127638fe080287fe07ff03ffc89668410020881218121c0708471fa39180e488e4e12f30ad7c5ecc864e0cd1bace8200223b90ffc0ffe07ff911b1080a04060407021d810ee087a023e0383d0e120e1a038a038b81c740e3e439001c841c8e8e4a07258273c0c9c0afa1cf722f281096447c45951123c1576398c0e330b370314816640e3299d7038e2b40c150c0e365ea522bb819fe8680464f819441a1e0d0e1cc7b9c685af857482f88438d0e328dda437722cb81a940d4f03748381816d6b34a05ab038d9738c90767a9507fe07ff03ffc87fc07f607f703fbd0ff007f903a881d481df40efb03e103e180fa40fa607ed81fb81cd6ab6c221ea15d80af8057a07dda1f9110ad017e1b4e8daa46a50353c1bb40dff887d06b8435d235281a9e06fe0377443e8367236791a9406a606ed037f821c6c0861ffc440207ff11005886e0b2e886b0bca064d30e3852723ff80ac01678464d0286c33301f770fe20c38d21c68dda46eda1bb91bbc8d4a03530353c0d5206ce06df036e81b360abf1a6c0f5280fc8c41703f5230fe207c3ff8760a0a8621c202add1e8e8a9603040aeaa20203d1d09c41a251fc103da96000079a451b8a6a5148c29de821012a97f01085607dda32680be2c38e18bc87fe07ff90eb10b3c05a205a302d1c0b480e9e03a803bd80ef807c007cf81f440fe007f107f323fa81fd6048107352193815f409cf0ca621ba50dd48dd646eba35280d4c0d4f035481a900dbc0dda035a036bc1b8e0dff037c90f4510ac9312149c8b6f61db04a7c1f7490e3030821845877607e94597909301f8e9a41030283d190b9284e202ff01e65497cb7fe55db0401581090edd106c22fa714e162a16540b3702cc83ee90fd2c24c1d8283f1d87081a411e8d040145b7a1ff81ffe4366429e029f814fe054003a401d280ee807ba07bb81f401f540fab07d721f640fb4081a040f81cc50c9c0afa04e78212c87168b2a059b816641f2ec3890f9d437921bf0f97a1260ec141f34c38103d0303d4569e3cb4335506080c9f2bd0836f42cb881ea34d81ea5105d07cd417c418bc855e436d236d91a940d4f035c01c041bac06f802db22dad5f82360459a5018410c90047e3f1f0c5e43ff03ffc84f88510028a028a814560745074701dc81dce0f7603e083e281f160f8e43e481f2809000907031c8397d56ce064e057d10cdd16544347442b02cdc7bd42cdc0b320f7a47bfb03d4569e429b1e5a10930760a19aa03df23cfd0c10432161268610a18c9092d1efe8d4a035201b24253e0f7a442b02cbc84983b0503df30c8024808a1b050b81ea10f60c321079fab894af9418204df415800da886d64353035580dcc06ec847d42ae45ff8212c85f08bca060b90c340f5090e3450d837693418490213ae05f10871a2f6c1ef48dda46a5035fc1b1c0da709202285c0f60c080079fa18200f7c9f99079521359858612c285c4c2f5207a8f7a894fa10c40d488d4b4355235280d4c0d560374837b80dd00ddf05b5a18450b648b6f4302817250bfcc07e149cc2c4494fa10c40d4886aa46a5035581b1c0da706f70377c24808a17050d81ec10f50c2c54271057c9147c0966066ba327c19bc0ce704db226390994c07e242c3cfe85823dea080288862bcf08ee45970d3607a9407be430403cfd3e3c1f270f8f898cc62da88fb44752b16008a8124043d4301786d550a008536061046f721be51a9406a9035201b241b56129f092023de9165c40f5050b81ec1344a09be1e7f056005e5017c41ef48b2e1a6c0f52821c685ea03df237691bb686ee46a501a981a9e0da7036501b641b7c0dba092022afc142e1e9003d82689479fc21581ef485f109d206108200a2dbd0ffc0fff20b6a1278094204a204a301cf01cf60ee6077503bdc1dfc0eff03c0a3c181e0e040c040f017080b880e5655b18193815f4084b2113a2ca869b02f90059b816640eec87796126103d4760a3cb40777a66a884160edb43040184109bc95641bdd0aee80c1056006e581ba611f41580183e8def437ca1a980d520d8f03730375c794605aa0b6d0d8e0374826ad110ec706149c8c5e45ff8305c09ac8a6a0533018f10c8c050003b8228f812cc32342be50c5e4872831792ac626ee18bc8560210fa2cb80b2c077643bca17c60d7c158069b02f9020da81de5760a3cb42105907c50e028d4a06c701ba41bcc0dee02db2d8110c22891b02472feb820022939179405f10cd501dd91db68a861ea50eff522ca0ab74777a1025152c0608022b012a0260684c45dbc810f814be2737020ca69f023a507951bae86a9037c81841838e0776607a866a87a940edb43040eef82db22dad16ac41de46a5037b86b82184211dc86c919a503bbd805a8a67050d8285c1dbc877044570232811ce8cbe464f81988199c263320e4023ed804809ba1db7048863830c5e42b001ba50dd48dd646eba35280d4c0d4f035481b601b5e0db6037c815280c20855e48b38554862f2158083328bca157681dd96f383e170308a1841833435c160bca1ba50dd48a67050b835280d4c0d6a06bd0379c08d825de432402ff9092cf39e8324317a18bcc17742f88de707c2e061060c0a1c050e04870446a501a981aac06e9036501bd81aec05b645b5a16a00c90090f45af824ac8a2c317982f28a17162c01dc111943e4608728edb862f2436062d41dd97a940eef57a0a35280e02334a46eb2353c1ab421be0ffc0fff20aaa11381cf4074603a483a7c0ea80eaa03ab21d600eb20728432702be8139e3ace42f883a5d10ac0b2e1aff8bd9074d429390ffc0fff203f8393c0e540e5e039801cd00e6c0e6e0737a1ce00e72064e2085a2158084c30cf4399232790ca086524653a2bd8193e0651065301950197c0ccb0667819e8198e06761319817c4166e39ee45370139013960e5a4396302951ffe05961bf80396d09d041160ace2353c1bac0e0619a5016d916d68e6645a502d588048402620930c5e47ff818848204072e4625831282b0c8b6f462f230f8c9ed0371179440e181ff0a66029201488121e89d6022f09e78527228f812cc13e61ffe40c31cf72138014dc04e404e5839690e58c0f4459730b2852723ffc0e64c0e20733b02f87da63e17072da1cb918b4894a051f02598119406210260246584fbc1659ffdc3ffc16542f90157682cdc39943ffc817a0e5b606190335166e0fff02f8902f873dc8e6742700139013960596818d0fff039922cb8794484e002720272c1cb4872c5fc1300087ff815d815ec1ac0602f873282f8bec0852723ffc81320732457b02cdc0be239ee45370139013960e5a439627c7829369a74066ba19b13e4a0c9f0328819e40ccc409d0733af85c7da60c5a439721884147c0966314308ae1b8a2c4790880d8ce15544090204922bba02fc31790e0215c60c791ac005973ca287ff8139013960e5a439627c7829369a74066ba7c94193e263320400dc5111560b2e4c270b2e344b07fe202e215d832929ab40d6022be810ac0ffa075581e000f8c07d603fd405f850d830fc62bc285c280413244d741c050e088d4a06ab01ba41aec20600b690b6f42e4a2f9d1bb48d4a0de5061e327b0b2f6bfb0b2e6be50d4f06ffb021864d82dbd18bc87fe1edc900d0805c8b2a2028230ac0c2c3fd41ff707fe202483efd1f7c401d59c7af08c62f41ff8808a8ff642f8c01d83ff100e0803a059607eba4a7d0d488d4e46a50353c0dd206ba07032fc1894fa1aa91aac0ddf804107fe03bf01e010f040eeb44e7bf558425c01c862f29779191c104e462d2dfd12a2a37fe52a008aa6e4b0a4e429002318111e249e16de85ec05ef85c984e7bfd383ff0ff4517943fef4270029b8139409c704e781e711e948ffa07fd83aac0f8c07d603f901fe81fec0fbf459b831790ffc24bf05b5affec1faebe17062d232380c788e064869129f82002ec145d483cb41ff90102508ac054504a5ac6585b72119012ceff720ffc3fd907fd83fd81f7e8b37094fa15800d488d4e46a50353c1abe0dcb037481ae81c0c05b657e0909693e8a13011734a14e16de8c5e5fe9a30ac0c2c3f6a0fc33ace5fbd0fbe9f8b2273c7f968e96475383abdfaacff1d0fa807d81faa8f969fe1a18480ff83f550fc104004200afd9c7ef607bc03ee01f780fc20fbe1a11afdf108143f990204a32790ca48c9f06530438d197c0cc706ed237793e3e26330819235280d523cb40475236b81b8c0dee037103edd114c04540919815f80b320b17461f8f568200ac48421c68dda46eda1bb91a9406a606a78357c0dd20de606f7035ec0dd006ba07030fe080f42889b44230fde50a4865623e3c1f2756230da7053ba28dc0a38c07e79dc10067edc3f76253f090f44438246d2ffc1a910d548d4a06ab037b81bbe108d08163ace85b7a31791856061602f882cdc7e3618aa10743f581fb0afd7d0f900ff77ea707bc03ef3f539faea1f11faac10057ea685f41d672f3b481643f7c0fe807dc5d6724ef481642dbd18bcbf3a42590259c12d43f40461581858185e07e143dc21e990a4405f1050b831590a009f970dfd3f1a07df01ec9142e19980954b0818200afcd40fc20fbe1e7734239f992335d69ac336e149c898744c32297c0a523f2544638a43008e88cbe464f833a80cf2f71e16de8c5e5f8d230ac0c2c07b8459b8285c0be2062c49d186fe9f8ba1ed9142e952a0be2eb3a0ffc0ffa07fd83aac0f8c07d603f901fe81fec0fbf45b7a2cdc7e0c85ec05ef84ef42e4c1001149c87fe17c80f9507d7e88c6046503db9142e3ed307ebaec1479682fc41f65a66a87b84040947a5215140a4424bf02db22d287daa07ae5f73023a914b40a5f1000be9a85b7218b9197c8cbf464f819440cc4066a068d834ec211284b84587221f80b700c3a431f295e89bd0253958842dbd18bcbe17062da31690c3c0c4a0625993d820022939760a3cb404c3a261908128a5f02960105852bc9cde7c2ec08608008a4e43ff0a4607ce28cbe465fa19853e3c0c9f0328819501e948c9e0331019a819d40679034701a7819de0d2e066d8271c0812a4bf05b5a2d587d323e5a1f328261d0f5c8f6e5268027180a443dd50f390a4e45b72fa1c16fc84b84254013110a583e8b44558276913be89ef061bafc783ff01eb909d00a1b7d090b6e45db81770593c23b916dc862e43ff025ac16fc854602540ede411f6b72743108311818b486385f0b82fdc1fae8619173f04004527211d111ce9f1f052f812604c66901f4331220b8193edc66149c8cbe4330a327c0ca80cea033c8336c09d00987429484f882002ae040812894e0455869284c3410010ffc040202320a4607c240fd7457d8f85c604207ae5f148f8907c883dba3e3c1f25520d0b6e5f1c2311c16fc894f04c32335d19b68c9f032a019880cc29aa2149cbe2e465f21985193e0654033c8336c13ee8529130f2b57135422c99198c86511a3d0b6f450b8316d18b4861e7c350b6e45b7a1ff812d404b607b722df9142e05ca062d23128189610ac0b9306fe46ffa35281a9e0dd65f2d0a4e43ff0ec1429cc0f4a44e38f7f808e888e7452f898cd115c098752c701eb912d4079c450d828dc52323dba0ffc0cbe465fa327c0ca20cea033c81a381a5e069e06778f79112d4371847b7213a42e740a17029101e717ba88516051b81eb9115c094f13b50a4e43ff0261d130c89c60294814b00f38bdc707b7213a4142e05221ee901eb9146e0a7749d18da785b7218b9524c894f061b02df90c708551031102c9d0c882eea16dc84f844fba13a1188e479e0ffc04e004e50271c0988898743ce23d290968bf8a0ffc0aaa042b0f691139409c704e783fe81d56078003e301f580fe407fa03ce23d29165c30b20f8f069d03e4ad34608008b6e43ff0f649127c093f03bf01e010f043ace45e5026190cdc8cab068302cb87a9431211ddd040045b72f0557ae28a7a053d814f81d1e07b907cf01f500fb03a3745e502cb8156e8cff434021a09193e0651032a019881a1e0d0e0330898cc11d4bd74189087cc847722bb845a0e89e0c5cbd674309031a818d60eae03fe0eb3917940b2e72cb062e5ead217d00c6c0c6e075303fdc759c8bca05970d3607a9431211f95040044772f525113c089f075383abc759c8bca05970239d0cc2865403410c4840e988aee44813d3245e50abb51a4c86944695a327c194c0cab065f0331c19540b2e7a7710a91bfd08ee452727c7c7a688479023d012615a2c4240206adcea11dc862e5e70a1444144c07c403e4018c4759c8b2e1e780f3d10a8810e35890837690ddc8ddf47bda35281a9e0d56057702a5c22b0bc0b06af8369c0dd206ba0355064b819fe8680434123419193e0651032a032ac0cd40cef069b819840cdc3cf607a7a286c1136bcf803ca2d1c5146e088705a5029dd121e892b16d50a4e44e320cd8455825384ed410010812bc0b18908f7b8200a20e821c68dda46efa35281aac0d5f03551b438374a375d1a9406a9035c01ac94d4c23b90c5cbcd4459f816800b420fdf03fa023dc18cc0b2e19f50c4847e343179792c8b2a1e59218e808008a4e55a78d3600b320fda45430ec1422ca3bfd455ba4560152c0fcf5e5a0102533540456025401e9976f204c443040297c2606b12b421f1a7d864f2adfd8ddc2dbd18bcab6f1e5122fbc0bf4108d46f7237bd1a9406a6035c0363c121eab5b451d19238200223b9149c8b6e5e0cab36908040544057706a251574950555af04005e26a1008105405441e338f1c079083ace5c9bace3d21c68dda4377235281a9e06e9035d206185970d360733c3bfd47e7a12a076f23b0b45ab07c55142e0a1b03dc23d7d11941a251dc1a22ac193e3ad775f13c2b1e3623f3d165ce5b618bcbace4871a376952441bba08028b6f462f217e00bf2108d46f721be50df48d4a0354835580d4806b8036f0375c1acc041442db2109011368aea048d83f2d121e891f5ff50b6f462f22cb878303c3645c502fbc0bf4108d55b7837b91bde86f946a501a980d5206b806c78375c121e85b642470648d5adc2dbd783285c005c303f3d78563c2d03dc2285cf8ac68943dc61e9a16be0b6b4374a375d1a9406a90dec21ac8954c438d1bb486ee46a50353c0dd206ba0703016d9210a2dae59b4840045770ab00ae8c1ff81ff40ffb075581f180fac07f203fd03fd87808ef3215dc54160d708d7646a5035580dd2070466930b2a18590b16c77b4bbf842a2012a016dcab4f1a6c02df915362ade77b485441dbc829390ffc34d808ac04689156e8599054d83f5d760a045602622297c09c408ea539b832f9197eab04548b0327c0ca23b8346570163808328acb0b0b040043ff01025193c8652464f83298197c0cc71319811d111d4afc402cc8fd79da6a2cb86164040055b78ee75097c3b2b464f832f80cd00cff03430ee9840e68aee1ddca108456b244c6080088ee45b7210250ca48caa4653032ac198e06840695898cc157c04744475223185f7a20bd1d98101f820022db90a88082e025402add11d485dc17daa633820022db90ffc3b7842010151069b01158055ba1f990bb83b791dc68ac105620901756230a4e44650259876168b561dc1a327c197c0cd715a184748477229391ffe0cb703310333808942633047da28fc493c21f92e4c100176e4883f02108a4305230acf208008a4e45b721ff808128c9e432821949194e8c9f0328832980ca80cbe066b833581a3c0cc70346013114c6604e2023a223a93e3e08ca17e20bfe809708afb03f322edc0bb8059045ab3b0b84a70253c8e14ec0d165c3b2b464f832f80cd00cd703430c2c8080088ee452722db9130e89c6052f823a9105c11310204a1949194c0cc7034207c7c5ff408fb57de82af80914048904ad22a1c0b9c15aa193c0662068b01a381a4c263315768adbc762c0afb05b721ff869b0119e03f32ec2d16ac212f109b269550950866608008b6e45430dc710cc28654034102add0a9c0a9b0cc284098200a2dad0dd29fdb46a501028dec4335d4d3adc8e165c2f9015768261919ae8cdb464f81950193c06620330ab468200223b975ccaaed469321a511a56b230464f83298195608c7023101958198e0caa0204a46d447dc100111dc8986466ba336d193e0654064f019880cc22633188f211c511de08c7236f0a4e465f0335c19dc04c4452f814b008e289ee13b5040045b723ffc746e39ee449f024fc0940070c070d839dc1cf4077103bd0201c0e54893b1a0f83bad756e3ab4459502cb9d50429390a101f9f0eb508ee5d50a2ce80eb48856189083bb90b32077845430e67919fe8682464f819500cc40661131987c7d8d9cea7c24d01d6a11b60856189083bb915dc37a102db22dad16940b560477229391ffe0a971d2a2e9f4733c8cff434123419193e06540655832dc0cc40d0f0330819b83e3e04c0447da13880910044855bf0401452723179150c056102b101de15b5885a814ad8c0b067bc15b708272243d1a94092b02d8037b81136863c4308a1841083409aa04d381c0917fe0414453ba1a98108e0a170365026e81dbe8eda4271028f809809106136d3a471ccf22a180ef085a80827235281abe0dee0308a184117ec0bff69bd0a4e47ff833fd0d048d06464f8195019560cb70687819840cdc22d01ce32130109c4112208008b6e47ff829e814f6053e038b038bc1d1e074903dc83e780e60893b1a0f8e8907cb423ed0912048a159f08ee5cf88e830741c8b3a02cc81d811f368856189081f3115dc399e467fa1a09193e065403310343c0cc22633116831b39bd08dc69d0442939140e0508138b076084772e7bd11b60856189081f3115dc055a467fa1a010d048c9f0328819500cc40d0f0687019844c6622d00567a23a9091223ee16540b2e093407608200223b91ffe39874202810e810ec0877021e021e808f80e0f438481c801c94093b1a0f81c65738439d345970e74d10ac37a102db22dad16ace74a24d0385a738e0e36457702a5c738c8d0f43442327c0ca20cff0693b5ef9681b9c58577107497ba0b48c5a34adc2149c8b2a1cc502ce81c2c885602cc81c71150c399d5576a34991a4e8c9f0328819c419fe06741ccf038d95efa2d0316918b4680e20890f44e30e6911bdc8d4a66a10a4e4308a184117ec22134527899f857725d79cc62d0185a060e36457702a5c22b08cff43402327c0ca20d0f068702b79159e8b5605a50b6a85272adb4388429390a100b3a1c2d062e47ff8e58518d40c6b039303ab80eb00738449d8d07c0fc0b96c45950a5bc72eca71c72eb3974059d0768846d821586242059907e721fb1150c34d822b10a4e5cb12236c0a10085605970a5bc62420fce457734ea89340768852723ffc6e740e4f0394039780e68073603840e52d140e05080394a24e816741fc40ceb87ddc3bc6926d02db2e2f5c3843ffc716a072c58160d0187286849a049b890f9c99a2ca8166e0fff0399216641cce8a861c9c82ce8394c236c10ac2b4f1a6c0abb422b0b36a1ffe126d02db22dad16940b561c6401ca5724ab9280597073287ff8165871e4399e71bcb8e1452723ffc14360a1717240396d0e5c8e665c790399d115c2fe904650e43d619e8c9e4d4ba327c125e0cbe6fd92c58148b0239d197c8c9f0331033380d3c26331c81a11f870b6d81208008a4e43172243d091010494fc7a28fc18fe0927431c211180a300c360204a277d08302c3a16deb79c17cb2bf050c22861046a5038190bfc06da037f0353c0ddc05c942f002efc2bc4157a1ffe0732442b38cc84258e3313f8831211c2e22dbd6f382f9657e0a18450c208d4a0703217f80dfc0d4f062d21bb886b43ffc0e64b1211aff0e669c62a287dc5ec212dc614287c3f88e1c208fce07e121e891f3c590fff050f8e2510b5020634827224a81a940476437f0162062dc2939099409c61c26224b814b43892459538a287ff822ec08b80e5b4487a247d88d4100516de856005d3810702a4c3ffc6f4205b645b5ae2600e5285960733a2cb870a01cca1ffe0a1f0fe20e24c7074399e0b50df4a1ffe384d09368de840b6c8b6b5c3701cc96fce2ed6469321a511a568c9f0653032ac0cac0cc70655098cc0e528a1f0fbb87f1070e20e6742d40818d209c891f0495035283ba8412615fc385c45afb81f87ff8dcf00e52a63343312331d193e0ca6065f0335c19dc065218678c48470a00e675c2d07f106fe8d82633b037ba1ffe0a1b050b8396d0e5c894a04570130113b489ee11cf0b6f462f21581bb4c3ffdc2343ffc6fc40e675c20a2ca86ef00b3a059b81ca50e64b7e75dd5377809368212c70708fff1c1d01658394c3ffc6e78df8e1ffe380e0394adcf05dac8d26434a2327c194c37a1050f8332c198e05b645b5a7ddc3f880b4a1c0fa247c12541049423b21100114cdc960802890f4246012386fe88476453bacd29108c0702470321a981a9e0d6b0ace227f846d43528ac64236c5d4837fe176b22aa86f4205b645b5ae0096256a7371482a4ce84772c4ad197c8c9f6ff706945486232999ca4c4840cc41f770fe20dfd011f6891f121f0c5e423f0123820f27e3e149c8a2e0457098114b5c3ffc14360a17072dabea839743ffc0e64aed648519674859587329bbda2ca86ef0084b07ff8df2c0e648b2e07ff81ca5143e37a102db22dad0b5015b708272352840c6aa680369024ac147629de1ffe379c0308a184117ec373d5bc3a293916de8fff02b00286c142e0e5b439722528145c30fa1bd00de845f2c85b645b5abe945f828d4a02d4047810e0486da06f30232817fc891f0353011c516fe0a8f17dea1b640abc883a0aa92f7d67730c5e48f22b48c0c90ceea1bdc86f946a501aa41baebe5a08008d26434a234ad193e0ca606558335c0ce20cdf06550130112cc096a04c78a4a4204c675c3f881a365031abe591256047e06a5029dd54d006d21477373b0803059904258ddd514de049a049b9f7885b7a31791ffe056009368dd545dacb7570394ac48467720b6b57cb235281bcc0dee037f018450c209e4905ff2d7050c90062a462da2dfc0e048a170353037e83134287c35d648b611dc8a4e469321a51193e0ca606658331c6e7e8a1f0ceb868d940c685b6448f824a8169408fb423b21464088008a6122d0fff17c807298394a48a8916c20dd6c2c1005149c893b1af08d6f1089c0746074f81d50102e08fe02410d78911b605081af7370e837705c9822002d3848b42939147e13ea149c8519122d0cd7466da327c0ca80c9e03310198411d488aa63590b4a0b6d0cd70989040045b7232781a4c9316149c949b44a5028b819ae936f0cd90a4e45b722dbd0c5c8c5e5b16ad8d16c840e9a59dc816d916d68b4a05ab02cb83f1e8e97463f819280c900c8e0308237b91bde86f8437d235280d4c0d4f06ab036280d920dda035701b001b1e0db606ff856711acc30210315229a8142e0e86430c02c3c0c3c074442af212c00b9288ca042582a58175c0bc71b17a833d17ec04ca1b4e2da79129e05cc1b612327c0cc4069e1319818e10a3036c3445581151b2644a5c238c29390cb40cbe066b833b80d0c06a11b5c011c514b4277e149c862e47ff811c011560454022084a110ad4856c1b52225a8230684c0432c214c00a580651063f034f831c41001149c840957dea1941147eda5216dc87fe523b36865b49222ac08a8364c464f8335c2be4d90e0ca20ccf124f0a4e45b72c8c016fc894f02a30d91008e28498052d0d9315c5e277e16dcb67b191802df9129e0b9f434b2327c0cc4069e1319b63f84558115016de8c5e459707e3d1d2e8c7f032501920191c061046f7237bd0df086fa46a501a981a9e0d5606c501b241bb406ae03600363c1b6c0dff0ace235980c548a6a030c02c3c0c3c055e425801725152c0bc71b17a2fd86c988c9f034b0578523a4470a080088ee464f032bc0cc40409447da11188c1c7c78137e1d065efa0b6b45af2fce8317223285f9c8471463f832fd0c70865105fb818681a5c2e7e0b2c1d3a149ca633188f228bd4b34833d29de135a6c56884b62430c5e474d2d7fc1d2eb3b902db22dad16ac3609457f0bf390c900c8e030821be11a9e0db606ff856716042062a450b83a19161e074442af2232810960a96148c02bec0b22868e57ce8d1e82b00d8111bde86a6037305aa82b0018416b8285aa58de0701842b02bb9af942a186bec8bcb02f30abb52ce48a9a55d515050cff22ae931b8c6be5f2034d8054b8abb42ae42ca8166e0599074ba1d3910ac0a8617c80d36062422aed08ac0e9a8fcf8e768200a205810362f6646afa1ac10d6286b246b32bdd052b60d4a03530353c0d520d5606f581c041bce0d5a06ff8375c0df4061143082792425b4197a1ae0ad7081674385e11b6d6f618bc907c16d7059808b9914e9799862a85272d07c6b408b2a1adaa1420165cd08e6b6692680e750a4e49340d671140e0a0e028283aed0ebc99d70fbb87f10333005b65ab4a28dc14ee8a4605238ae1cfe2cd5006a8235990fcf83af80ecc076467610a4e4503814b814ae0a0e02828d5280ec4875e475da675c3eee19981abe2b3c05a3435690487a2da90a38334b45af0352844200d7f0367037980c229e4961190ec645770212c6a940ec643af23aed33ae1aeb0fbb87f103330356402db2d5a5146e0a7745230291cfe2c10051136891b020d0a6e8487c8349152e0a8602ad233fd0d008c9f0328832780ce43556451b829dd148cc6c60802875c444da1068537431334487a2fd80a38091b0308a7e2c5b5442090d488d4e46a50353c0dd20dee07030454084fc7e7c39d4100111dc8a4e45b72236c0a103423442b0c4846a52889e044f83a980e9888e74577032f90cc28c9f032a034980d042aed29fd0b6e43172d34117d40beb02fb018d818dc0fca45770293969d80f365a82a1ba51bae99d746a501aa414360a17038081be41eb68f6b4308a1841642c8a2e096d016640f488fd6451f02328115cbece69ea0fd645430ba9069f8056852ff22a6869b0156a0d0c8d0e464f81944193c0662065fb1ac82cc816d916d685a80827235281ab60d5f19c9b2ae94ad8d019a7442a5c69b01572152e34d802ad22a181fac859902db22dad16940b5602b72343d11368c9f021f01a182b4c33fd0d048c9f032a032780cc406611319b16d8477218b96832851105130289c11ec0631063383ded15dc344142650a56c605833de1a030d229696eaaed469321664193e0f7e467fb3b28a8287ebd19fe8680434123419193e0651032a032ac196e066a0687834980d380d370330819b833540a971a50816647bf4100108028a4e45b721ff81ffe0a861a3922d2816d48b56044da10680828883a0204a112008ac057144752301d14be0bb6130f05b645b5a2d2868cc0f7e454302a5c0ab48cff434021a091a0c8c9f03288195019560c9e0335034981a6e066103370abb4152e089b4200a2db90ffc043e020d0441108288bfb441d016e00b9cad0a08028b6f462f216a0121e904e454b816c012560d4a044da18f11bdc043e020d01c091c0c8611420a21a981a9e0bf604d3817f810740847036501bb8137405c9479f22eb8240434420c9705414cd54cbdc20041001149c879452dba271855da8bcb02f3034991a568c9f0655819c419dc0d3a06550a4a408128a9a0b3922a181efc861c02cc8d0901e9e8a1b1031a11f9534425284edc1ef01d2c07dc03ef33b0821884a7d0d488d4e57c10cf799e9c23b90c5cb3b0459f02cfc0b4005a1023d023dc0c600c661a0607e7c3b24236c68028b2e03ee2a48c0b2c1fa20dd28dd746a501aa40df2c20e0ffc0fff19ee21328109633de094f81f7162420fc6457706abd55da85e606932327c0cb40686069b02fec159c856942a20441857706abd55da8d264693a34ad193e06510655833fc1a3c0caa676906a455bdb2eb852721e61138c33cd421884a7d0d488d4e57c1035281a9e0dee035d0c9bc6530243e0fb8a407442b0abb51a4c8d27434a234ad193e06510653032ac62420cff068f0331c1954102f457733b485b5a375d0d5206f90308ac85830841001425e97aa152e0a860ab5333946f7237bd0df286fa46a501a980d520d56035201ae01af40701035701b981bae0d6619aea236c6732b34a442582ca9890cce2c0b6c8b6b59c80ce4d5b84331d873410050ac0047e3b1b338d53530b2e02cb0fb78495024accac42ca81096129f19c1aa6a508fc05990827114f9859823b9149c8b6e47db23cb95f2009c618a4ac4810bf80bfa05bf21664175e05d807dbaba9066d808fb4f8fa231850a69dc2149c862e43312331919948c9f0328832ac197c0d4703500c4ad0c70853102951a0b8200a212c2104129f03b12cd216694b352423f0bda42550bc62121e859919a58884116d4848e02462e2285af158d862f240d85b5c3b1915dc334102db22dad56e0847e209d0b2a199e2a6a5123e047e65db0a4e43ae2271996ec18450c208bf605ff87e7d999c27190dacca2065a6891f023f0cb681d8c884b19798cc946426040145b5a41391a94b42e08028b6f462f2a56c610685fe1975835282b6e129f037481d890b6c8b6b457702d280c90092b054b818f1113687024703210f8083409aa04d381a981a9e0414453ba1b280ddc083a0423826e80b928eba45d70480865f28a1703af2c868af94100165d8aaed42f3034ad55f859ca165432e5597584a7c0ec48aee1952075fcedac35390d548d4f06ab038181bbec08e149c875c44e30cb75253e8431035223529937c1d8915dc32a4436b040157ba0aae1556e0d4a044da106980fc29396560af7417c10aae10c102ab7191224a7c1a940eba43ae22ca80ec48d7f03670379809c421b54f248abb51a4cad23064f8243d0ce2089b4200a10f808340917048d0bf8c5b0a2d861d770ec65955b2ad99538401862f2c85991342ca81096040159508bfd1121e840a605f0bcb02f305ba50694ca600ec4b1b1054b82bb840be8bcb02f305be906944a7d10b406a446a5a35390d548d4a03530353c1aac0d5f06f301ba01c0c0ddf1811b27184258c9b9253e8431042d01a911a968d4e43552be081a9406a606a7835581abe0de6037401ae81c0c0ddf18118c9bc121e917314ba889b823f301f8200a293916dc8b6f462f21580640c8b2a05970c60c64483229448f811f80b2c0fb7590b02dad0c90104e4495818f11a94070247032356c1abe06fe03530353c1136b021036501bb808340f565840a1115107408470265017f8134e2fbd04dd072710b9287a1450b82eb80f648a3e04b30232864600b7e44a78130119ae8c9f066f0339cb14c34990d288c9f0653032f8198e263308e331b119098317916d686483f1f040157ba0bdf4181c05b645b5a2d7c1136841a048dafce9576a2abc1a4c907b15ad06e95909a3529841c1ba50dd48dd646a501a981a9e0deb03808379c1bfe12da0f24865e83154c8056404312118d8b0b398592b6f8200a293916dc8b6f462f2158062f6318318d22be40624231c305b5a19200c789f8f4380a1c091c0c891f023f024ac1a9406a606a78c7052b6e0d5b06af81bf80d9406ee18108226d1eac841a0222ac205099405fe04d50269c1074084702e4a29dd5f7a09ba05d70285c526807a145bf21ec9147c096605cd026d90980898e466ba327c66f41ba56364675e0ac005b645b5a16a9209c8d4a1b9708ee464f21949193e0ca6065f0331c4c6619e911f7310a634d295b181629a9820022939125ec6a2080088ee5319823ed11d4a0d04b410d4a18418f2e98d10c4807974100108028c5e54ad8c0b06106a9a946a50369c0dd20b6b4324024ac1136863c4443026a8134e07025840a29dd0d4c083a042381b28137407a14f8f0b16008129f2556230a4e45b7a3179138c04e2079721e850bfcc5be62920f2e54ad8c0b061068d4a06d38372c0dd229a9423f0c5b188fc303c0c0c64f65f24100208008401462f2158015fc05aa05b5219201256089b431e210f8110c09aa04d381c0961028a774353020e8108e0a1b050b8b1600d94040947ab21ec91374094e02a2823280f42a5c914829f2b847722939138c310a18902166433301aeb07dbaba90625408fb43312331d193e0ca6065f019c40ca4312b452d0226d08008401421f0106809a2841444a5820e8204c9cdc23a42db9118c1f1f53e8aa14d0b7004a605cb8173146d42b5d7b24b4a1877416647dbc23b94c6608fb4231047184772293912940a2e0a4da55c119ae866c4d3a07c94193e0651047da33780ce40440329d0a4e450b8286c0f648f5644a5028b861f426a8433121991193e0654066b819c40ce0c3c6197c8cbf4330a327c0ca20654066f019c819b604ce4260225984c7c93383e3e08ee52670964d1296259a08d684c484772ba905f06abaa0ffc0ffe07ff81fd81fdc0fef43fc038f81c7e075103a903be80f8407d207ed839ad619c8a6f024c824d8fbc49c78200429391ffc305142440c30d618c0ecb4284304f87ff010d05fe01e3a1ffc30c009488ecb87ff0236c1096308045550c13d12f60b2e1843a1470616230b354ad9f90902fabe41576c100518bc856017ba0c2551bdc8def46a501a980d980db7036f01c041aee0d9e037302afc6138308142120459c575410050ac00837041b0b1755fec8c3f0b530611555b8aae11a940d7f0367037983c920a1b0200ac221106e083613d72d853e2f0ffe07ad257c527baabb61bb407016047297f08030a4e47ff03eed609c078e421884a7d0d488d4b46a721aa10d54af8206a501a981a9e06a906ab0357c1afe06ce06f3037b80dfc06f607030366c1bbe061143082c08c25b40bf60f248b6140f34997a04e30226d087c091a048b8bfd81eb4afe34966a2ca831543ff8609826150f1d0ffe17ef0fbb8200a31791ffc301e42050212c10ae085a17f803b2d1f76b02f0487a247c165c2ffa17c801f9155da2b714b3c216c412560a1b0fe2029dd146e063c4850301f835c2c0b01a94c07e0d7086ba46bb235281a9e0d5606f701bb80e08061157d40610850d830fc62dc15817844bfc01ffc301a138b8ecb87ff0212c5fe607e4580a2247d7fa43ff80ac02ffa07dda4a7d086206a446a721aa91a940d4f06ab0356c1abe0dee07030377c0c22861057d414ee8200269d04b1c24ce0204a98cc89842cb8569e2aed35132aed335509ea57f509eb9004090f8200abdd05f046d0e149c8ffe0503814204e2c3b2e13562ffa0a12275a08008cee57b7a327c084c042832b512e5149d040045b721298129642961ffe2fda17ea221ac72fc3ff81ffe077c03f7239a9127693121ffe2fd144358e5687ff8bf1910d61ca218bc9f8f431e2bdd05ef0870155bdaab7857d859297cca2878d75c11b811bc08aa4e6f05981030a31790b30a47a080088ee422a022ac80cc1001193c067908c484098663a44bc5bf423b952be08e75751023ed197ca63302d60223d2d6c22b81194239a16de919718bd0b5f121f059817cb216d916d68d4a02d402d7c1bdc4782193e0651065f033193544100510ce085e0829059802db22dad0b50413a08e8ab1133430400469321a511a56a90c464f8329819560464065f0331c19542b110813046111f706a446a7235281a9e0dee4dd306e946eba35280d5206f955710c5e42b002d7978fc158178dc357d1acc8d4a06ab01be955c433b919de8c9f032881988197ea4ba121e8b5f0a3e1bd88200a21ec44dc10051ffe214a16918bd5510f60708444da357d1acc8d4a06ab037680e0206fa419d040147ff8bbfd089c0e7a03a301d241d3e0754040b8103811fc072857922bd010be205f20871a37691a9406ac10df2ab746f7237bd0df08d4a03530353c0e0206e606ad0bcb05e6405b6459b886f862f215800c7885aa45af016645b5c28785e500c5e481b0b6a82b0016a918bc9036346d074057820bc4d143c19985e3b063c578d070182b00bc6055708d4a06ad94ee82b02f16862585c986f7a1a980d5c53ba18bc8560073f2bc181d2e8b3705b5a2d780c78870146a50356c1abe53ba569e2e234b6f0bca02f8817c81d2ea5b71cfd0a4e47ff8b9081c9e072a072f01cc00e680736039c0b9440e58aed3072ba27185dda8bca120bad2887ff8bba40e64ab4f5dad0b6f462f21580166e0b6b45af041fd1a9e063c46db01c051a940de606f707e510c228ae605ff22e9c2af43ffc0e64ae23436b0fff050f017c835d61fc411000399d5d482d73175eabb1508fc0b5f174b0b6a87ff8243d091c05b6459b81cc959b48a865d1f0fff053ba14785d582c8942a102a180e648b3705b5a2d7820fea21006a7818411b6c0ae60abd0fff048f81490148c1049472d21cb91194ba8a149c851952bf040043312331d193e0ca6065f0194811ce88ae022b0a61d12dc10260ac01b2d42d5235280dccaab843530def820021005149c8b6e45b7a31791ffe090f5644a1220091c051c05b52396d16ac0b5e0457018f15268070146a5036181bcc0dee037f07e510c228bff03040656d3c920e5a42e50175018ac84e105bf213190c4205d902ed0211c0828882a172b813715cb48cbe464f832780d1c040942320b278f8f8239d08c868fe149c852a0290023a92092916e197d0c5e47ff815805c900732566d22f29669c11f816be44d618bc8b3702f882dad556e8b5e59ad2615171dab40d166e05f105b5a2d7d5c3cb498121e848816938b83c16d4848e048d816a009182e2e0871ae28864f8cee86ed242b11a940c0e06f3037b8fca4b8884420131c55712aed5557aaea94b7aaed8200a2dbd181c061046f721be11a940d4f036c01c1455728d5a021202a9d10de85e2041b8325914ceaff218bc8b5e15db810052b1a8d4a03560357c1afe06ce06d3837981bdc06fe044da18450c20843e020d024681236091705fb0792417fe06080302821bd0b6c883a02cc8b6145b0c2dac16e58b7a51d1e07b95b79040044772b7685b78889e044f81cf91d2c8ea60757039fd11cea5b7465f245d9576c23b90c5c851102890289c1f0e0f8f03de23c3d0f288f3e5496a96dd4b6aa5ab55db0a4e47cf03f781fce07dc478d21e610f58aab044e3028b812942aed4268a42b8693423b9149cada043c4a3cad0f5289c605170252809a2867143392327c0ca20662065fa0c182002293916dc893e049f812800ed48ed752eea27180ce4916209812d5a45b7218b95ae62d8f16c823098184e06140615016e816ee063203c8a9c444b6e3cea5af6b42216dc862e45f702dd81e6c8f1e47eb23d6d2186b60e143627ae16de85d412bf04004527222b8145c094a16328a554570210265ad02aed053ba31590a3c2b9756b7227e92ccc23b90d28a90c4653023188ba410010f08878655178ae043504102608008a1b050b8b1600812ad5d157681e111e1c878644651a8294862aba811943d9e149c8f1643f001f781e5c89c616942100108028a4e4ac6a35280d580d5f06d3837981bdc06fe044da18450c20843e020d024681236091705fb079240c1006050437a16d91074059907dbab4ac14ee8c5655cba27e84b320f56485d822b812940a2e163290b1850b8a41511941eca499c94e2166ea44216be2d1a459b8b6b835c21ae91aec8d4a06a7835581bdc06ee038220ce8200a11f816be2d1242050adc508481bdf21c705601686235280db00db7036f1bf88200a356c1abe12a8419f0a4e566d23cd91e3c89c6491b040142b00b38459e090e346ed2376d0ddc8d4a03530353c1abe06d906df036e83f200abf0487a2d7cde1c10050ac02ab754ad837b91a9406d806db81b78157e1f900487a2d7c5572842434d706b8435d235281a9e0dee03770438d55bc3ffc56de2c42166a8e6688210dee90a50b34165ccb30955bc25d8154c179218bc856016620aadd21c68ddb437721a981a9e0dbe06dd0381965ec31790ac00dee46a5036dc0dbc0701055f818f1181c0b5e15d70fff03962b2d44b6e395e16dc8b6f462f23ffc0ac00a1e02f906bac3f881f7711000243d1cce848805430b225091c051c05b52396d16bc08ae031e296a80e028d4a06c3037981bdc06fe03082184517fe0bfe4f24817280ba80c5645bf213190c420a9b02590632455bc158014eeac4a02002100516dea210155c218410c228d4a0304018141afe0d860367037980dfc1e49062b2ae5d13f404fe0263220dc094805d4020a212c5107409e744530b19408128c9e549d8652843f810650cac8cae464f819440cc40cbf56230401420d1f9182320a4305230b02e11dc8c9e43292327c194c0cbe066387c7c4c6608fb4475211d108a808ca49a10c0e05af018411bdc8d4a06db81b78157e2bae4c2a2c03078ba817d5814295b161d07ddd4d4c100111dc8a4e45b7218b91ffe0a1b050b83d5d1ecc88ca0d120a43052302b811605810251156094e0473a32f9197e8661464f819440ca80cb70331033380d3c0cae06778336c089426330aba2131126f4087e0294814b016fc88fb4493a277d16b4061a0c71054e567910e346ed21bb91a940d4f06af81ae94d4c852857ac0b6a45b5aaf9833301f7756e10b6f462f237b91bde86f846a501a981a9e06cc036c0563555728d9e06fb837fc148e0c8f0553a275818ac8b7f04f306208200a299c0c520c4f15f0210295b9caf691bdc8d4a038285635181c325a18bc8610460701814e184100516bc2bd20e53958d862f220e8572622000ccc07f103eee1f8303c62226d121e8a861575010f81234048804438245c14ee87844ac6a88401a9406ce06f301bf8576c993c21c70a4e45b7218410c228608030282fd83c920785462b21384572e84f604fd0279c0f0c88ae05170a4f409d22b99055ba2a6c16fc84aa04ed213450cf08ca619cd068052eb116a8293218991b4c8d4f1bf70400450d8285c56f42b7d03c323c3911942b810204a6a080f08aab754ad837b911368d4a04439186864f26a5d193e0cbe3e3f158d55bca35286f7442b0871caadc0c20a5b7030403c9d34483c9a16d686290e219bd88822889b848f811f8ea5c271913ac1ff81ffc0fff07f7a273c735c1ff81ffe0f8e44e78e5f83ff03ffc0f0289cf1cad07fe07ff81c21139e1c924b6e3cde4ae6279a4c6691e55649040045272108008420474452f898cd2358261e1a4c86944695a327c194c0cab065f0331c1954263302002ac44d614297c262429393354098642622ac4825c46ead376423b916dc8fff15600ac9022628cbe4330a7c78193e06540657832dc0d1c0682055ba2a1c150c0b7e457d812d8425e842244930896852722db914be263343312327c19ae0cff04c3a2add096c47ce193c8652464f83298197c0cc71319913184651987957d08ee84772ac104b341f1f047da1989198c9f25064f8194419ae0cd655fb0cbe4330a7c78193e065403350336c0970261a1956054420d7259a41830a8705430609152ca8afb064f8a43d197c0d1e4898a1944198c98ce16dc8bcb02f30b7e8200234990d288d2b464f8329819560cbe0663832a84c66968616d68b560827215c51a94a5f2179605e62ce5182f0dd3192e067fa1a091a0c88ef04978327c0ca80cab12eb019880cd40d0f0330819b8130c9659023a266a809708492024801531016c2bb82a0a0aee0cc1a6a250d0498a241a1056022b7070122d30b6f462f218450c2085fe060701814c9ec96dc3cc434990d288c9f0653032f8198e26334c1f297904258a5ec4c2aaa7e3462226e121e889b4443845cd4bac3ff80e7c0f1e03c723c681c3c078654da21328080088ee452722db935d619d70fbb87f1033300b2e15068a929123e047e153401e31150c295f047da1989198c8cc75531a327c0ca20ca6032b032f80cf406520675813a008c829500204a20a808ac041944752971d0a54089b42ec01768537404f91e1d0599061f868d918b699d80dfd04004200a1989198e8c9f0653032f80ca408e7552b8102510746d0e0802882a022b010510f18884702cc868d94400092b02d8072711a9456ea080084014487a12200a380a77428f0a8c41136843e020d0246c08288b6a42db220e816ac059903c622a18531e040053198a60153aaa62208c8089b4200223b9149c8b6e47ff810f8123605b642cc81e31119408c6054309cdd1e1c88fb452f811b80a44066246632331d52680785464f81944194c0656067f819700ca40409420caa7712e3c1001080288ee452722db91ffe052e052f014a037c8889b421f010680828883a14dd0243d0910051c048d829dd16d485b645238148816ac059903c2a1e31150c29d6446f8231811f6866246632331d193e065106530195819fe065c033a019480812841945cd06091175e05da02ec813710ab48aee089329c745b72115808e48cbe465fa327c0ca2068e0657010651734182442ec01764593c100108128c9e43292327c194c066803388337c52d0194e45fb08840308c158008fc0a460daca111533b0356e0f08a95b051b86bac3eee1fc4053ba2cb853449be4452307e40487c1c051c0e8d4a0354836380d8c44020800840144772226d087c088704430243d0828891f04958291810741a36078721e3152bc08ca047da1989198e8c9f0653032f80ca425a011cf156f197d0cc64663a1944194c067a0675813a027c483044774105110de9cd70d490dee52e12615050d878685b7a317917de25e81e3f040142210246c082891e616d50bff0c210b6e431722de80c689d6a11dc88fb54a8296685b722e682564169848b42db91a2c068e069302df915f6a43e08800a4e424c022a94a4c2dbd18bc8d5f46b3235281aaca4de08c808c614a80a5111154a532080088ee443f8110080cc29395288849802d3023a9122c8cbf432886668477229394e6e88fb452f81989215c267e19d48ceb464f83298197c0cc7525d0dda038081be88ccc339d0ce88c9f0328832f8198c263311d50a4e42708a49d21aa267e1296087f13371092149d08ae0473a4a5827741661488435281a9e06e90703041285b5c2df91a4c8c9f034c8bce829127d3868b2a42868bc34691a368c9f032881988197ea41a24544a7e16dc85d802ec8b26869321a51193e0ca6065f0331c4c6611d2149c8b6e431729f4550a685b802e602e5817340b97146d011d111ce8531052d098cd115c0580033123319198e866446652327c0ca20ca6032a032ac0d0c0689068d01a841a3c0652034281a8050ce28a7463f018e116ae0b27462324d08200223b9149c862e465f232fd0cc08661464f81944194c0654064f032dc0cc40cce0335033a80cf20cfe06838343c0d1c069e06a3032b8196c0cef033e034381a3606a2067d01a2819b6069a1319823ed50ba287e458f0a290161c84560204aa29d088c09274527829580a4265720ffc0ffe07ffa85f8200229390c5c87fe07ff03ffc16960580031c214840c800c4603210249d0bd084e904ef0a2290804041e02230130115de0abe04e3011042b441001149c8fff0204a106510fe0acb0563028d80adc05324271044a8200229390c5c87fe0593aa19d16960580031c21484124e883e02a92223c15b40645452d814c013be05e842740130109f412e2080087fe07ff03ffc161c84560204a154015de0abe159d062e43ff03ff81ffe05ac05ad02bbc157c063845a58ace847722db90c5c87fe07ff03ffc50608aff05830160411ce8cbe465fa1981193e06510653019881a0e068e069301a781a1c068a047da2df90bb005d90593a16b016b40aef055f018e118f42b3a08008a4e45b7218b90ffc0ffe07ff89fc008e888e74f8f814c40a540a5a052f898cd115c045602c0016080cc48cc64663a199119948c9f0328832980ca80cab03340335c0d0c0689034c81a840cb0065c033a034780ca40694034281a8008128b7e42a881760175e05da0593a10890bd284c044ad29fc40c708b57057782af8112c8ace44cb89b685fd0c7e8200223b916dc862e465f232fd193e0651064f032bc0cc4068e069301a781a3608fb45bf217600bb405d90593a249816b40422031c210251696045602a28b0e853ba2168e51c100111dc8b6e431729e310bb027b1465f232fd193e0651064f01988199c068e069301a781a362633047da2df90b980b9702c22988816960409431c2321c190c0927441f059182002293916dc862e43ff011d111ce8a5f1319a11580cc48cc64663a3329193e06510653032ac19ae0d1a034c834780ca4069403500102516fc85cc05cd02e5c0b088b4b031c232180b2285e8421084c082002293916dc87fe13b8011d111ce8a5f1319a11580cc48cc64663a327c0ca20ca6066b81a641a3c0652034a02c99081285d9021082df9173404c00bd108ee45b7218b9197c8cbf464f819440cc4068e069301a781a3608fb4593216490bb20b5a05bf218e10b980b9705a5858485b7218b90ffc0ffe07ff82dec0c240c2606138185018540c6a0635839280e4c0758078301f240fb20fea03fe016e816ee063207fd21fe10e70864e049d8273c15f4271903f029c6d4e389cb2080088ee42320231811f686624663a327c194c0cbe032925a1820021ff84c2a0bce43c8a1a650d348c9f032a032780cc4066112a529afd0850042608132713149d076842ce1280938a81da1143e1aeb21050a4e5388a14204c2a1e464d768aee02ac01558155c0fce5374232f9197e8661464f819440ca80c9e033101a381a36069a137c21ff814360a1705e7a3d794d383dbe080088ee510006bac33ae07ec531881619081288aa047da118459344a511a9c8d4f07031169936909b954c448d4208008ffe136c23319198e86510653034780d2406520204a83400b5c84be11dca6330475288000fd888aa4183040043ff09afd0cc48cc64663a327c0ca20ca6034c819e80ca40bcf450b8286c1ede8f5e534809a88204c285c14360f6f53540f5e8200298540f22885613472285c14360f6f47af29a704d4426a846632331d0ca20ca6033d019484d20102611dca6330475211d108a8046211f7094e04558277911d48cee48b726338200232f9197e8c9f0328832780cf20cef134801025129c08ab13bd08c704b509f68d758675c4c62267707e72995d4caa040045272990008128a9a0898a29684c66866246632327c0ca20cee068f013b908dc2c9a08008a4e47ff02b5c440007ec4543099804cc8892f1319a3319198e86510653034780d24065202d721308200223b911d488aa4c290400465f21985193e0654064f01a080812854e0ab50fce5328232f9193e0c9e0331098cd305c1001149ca6400204a2a68226284981319a1989193e0cba067f81569150c08b6023208e7847721949194c0cc71319823a93e3e08fb445501fb1346c8b56054b91218477282fc5274100510540544020a298880fd8a2000d1b216640b6ca0634423816a0125605b0393b045602c32346d0ca20cbf12cd023b9149c8456047521619125e18ca1a350a1e37c1113146df0400464f01988081288ee5068023a908a823ee08008409454d044c508c80cbe48708b26846308e6854b823280b2285ac352f117316d504004477229390880087f0204a32790ca08652464f81944194c0cbe03440331c11f6892f023a21248092015c2081285444baf06114c178dee83ff03ffc0e108afa0e49040145b7a12840944131a0c78317a149c84d04296099e835d2353c1a9c4a52152e156a080088ee4527233fd0d048c9f032a032780cc406610204a23ed105c4b3a114e1a7d4b35040044772293916dc882e04ab02df91a4c8694464f83298197c0cc712cd023a9125e23ee149c89c6497d08ee452723ffc0cb80cbf0224a24bc092011d2124e8c9f199d06511a4f0a4e469321a51193e0ca6065f0331c11d4892f209308ea422b04098fc98b6f8200a43a8106e131a0888247a3f2c293a16de8d7f03670279913ce8bab12bf08ee52c189639060c29dd0a38243e08008b6e43312331d193e0ca6066b819480d2809874b9d24c58200223b9149c8440028c8126008e888ea422a012281154255352b92335d193e0c9e334306a61b3d040045b7218b9130e95ef041f81025193c865043292329d34e80c9f0328832980ca80671066b0347819be0d3f0346012e1131e0afb054f82edc133e859045fd02d5c31c43ffc1f6c8e9a073323d5d4a9215ef07b32142435d64a7e0ffc0ffe07ff8335d0cd88cda464f81944194c0d07033f034380d140abe0577815a50bf89362080088ee452721ff81ffc0fff056b8946049ee8cd7433623369193e06510653032780cc40d070339019f81a1c068a0204a2af815de20d0047da11000a3224d842fe01298268c29390ffc0ffe07ff821fc129604c4466ba19b119b48c9f0328832980cc40d07068701a440d140abe057787e58080088ee452723ff811f6892f0475220bc08ac05684567a2fe85a7c100111dc8a4e45b72261d2e7424e80204a12d8107e20d005bf211d10d28849822eb08ee43ff03ff81ffe0c9e43292327c194c0cfb034301a24198e0684057782af8418288ee452721100093008ea4245022a8151c2b3e14360a171e9d040045b7232f90cc28c9f032a032781a4c0cdb3f69109116fd0fff03a8039a91f74994c49d186e98555092d4495e8e9e077b01f001f3e07f007f521b5828801d140ee40f7607c501f250dac100111dc8b6e519b22b5c491a880f020401138113c089f075303a9c1d5c08e7465f21985193e065406930336c0d0409874a4d85ce80e848b7e44b5817701d0e8ab7428482a1844003a6e080088ee452722db9485c8a7a053d814f80b7c074903dc83e781f4e07d407d7810100b780ab7467fa1a010d02868246832327c0ca20ca6032a032ac0cc4066a067381a700d3c06720687033e80cc2066e04c3a1311293607a9522e22658132e056a4f8f823ed09308b4611dc8a4e43ff09134486a84400266023ed125e2440023a23018092004620248a4368477229390c5c8bfa04cd018e1488008fb424c023a911540f9b450da2008477229390c5c892f0290811d10a648462024801904136e12e211dc8a4e44cfa29680a320474446308fb8200223b916dca38a120ba24f80940077103bd0131119ae866c466da327c0ca206540331019c80cc220c14527211000a32266e11dc8b6e431728e98480e2404443f8252c0988866c4328819c8133c899b45f5014450dac18b918de0fde436b04004477218b947c2851107c3811e411ec20cd1039a8fac156e8a87054301590159423af50e30327c130e8c9e033103498081284b6208123e804c3a5ce91d0c335d0cd88c9f0328869a50ce405fc20f1040045b7218b9436a85f405f501d500b7223d151d08261d19ae8c9f064f01988469e10260800a3af464f832780cc4040951dea19850ca80cdb03410261d29360ab744b503d6d150c0f6b4284888007eb4100111dc8a4e5068023ed08800519024c0267d08e88672441f819440cd8261e19740cbe0338833fc0ab88ab7456502a1845f2267e11dc8b6e43172289c17dc86d6080088ee452722db90c5c85dc0210881f408128b7e481d032790ca48bea05f70327c194c0cbe03388331c3e3e08fb422020938200223b916dc862e45bd830980c280c6a063581d600ff8234511b72327c197c0cd7067f8346829360f5e450d888000fd88a8602c22169822ca1f1f20330400464f019880812a34f11ad8261d29cc04b204b503d2d1ede86080291026fd0d928d4a06f3037b8d274336d0cdc86540655819841a0c1659055ba3dbd150c0a17110007ec8200223b9149c842002108261d19b6865403308834118c4151012961a59026221fb119ae8cdb464f81950193c06620330859641ede8a1744010b6e431728c5916f40b7b0635031ac1d5c0fce457708ca12344997648df0cff8200223b9149c8a9702ae233fd0d048d06464f8195019560c9e0331019840cdc20c3081308fb424c0474820022db9451622ec117a2335d0cd88cdb43372327c0ca206540655832781976067203308341845ea8aee0fd7a2ae92344093e025002a1845f204ce42b3099b852722968145c051943770eee453b040045b72261d0988949b0b9d024fc12968b2a080088ee452722db914f40a7b029f01ee41f3c07cc455ba2bb819fe868043412327c0ca2065403310343c1a1c06611168023ed088004980567a1228475423b9149c892f023a2124009242b7a08008a4e45b7218b9453a8aee0fdfa65b817d40beb02fb02fb80c6c0c5f1152a108408128c9e43292327c194c0cba065f019c419fe0690066382ae9150c22aa4220082f8822429391ffc229a44cfa14645a7c10010ab88cff464f832781a1e0409420f0adf87bd83f281f8c80b208008b6e43172177008420409503e8327916fc8c9f05f5017d81f948686057705698200223b916dc880f020402278113e0ea603a62239d15dc0cbe4330a327c0ca80d26066d81a08130e973a02ae217705bf4100111dc8b6e43ff03ffc436a8876043b810f010f408fa0707a1c241c3407140717038e80e420e474403011e0436c885610dd087fc16fc8d264693a327c0ca20cbe066b819c419fe0686068d034e80ce804c44a4d812901c4c8a1b0fbb87f1033ae223f454301c710b32220010e6838d9152e1572149c8560055ba4560152c0e36510001c71441ea22805b522d280ad48bf605fd030e80b088b1f023a214a844260c1f48ae0dee852722d7c16bc090f428e029dd0a3c221011098307d0c208bf60871a18a0133e8dda452d0352811d486ce045309eb85ff81820136e1c4a2b1c37ba16d685b645af82d7820fe890f46a7812300a380d9a06cf8567114ee89e644fd09d682cca13885b722a6c43c40ab7467fa3419193e0cab0687819b8130e949b0997825ac176c0e2643892389d143605220fbb87f1014ee851c0487a6d6516ac0b5f02b90e3685b722a180e38859910e68157119fe8d06464f832ac1a2c068e033702bec130e949b05db838990b208a1b05ab1a368577015901c6ca1c60a4d83899143684e2149c866c466da19440ca80cbb033901984133e8a5a0517022d8475417f0094c173a48b3099e8fcf8e169033883344316215e42a2010a810fe094b055ba131119ae866c464f819441a0e0cae068701a441a5c0419447722db90c5ca198459f016840ad485fc054d8b7e855f023b916dc862e47ff02a6c41240b7e42fe02e7d0ad4848a063d8b4f8200223b9149c862e46932349d0d28a07d464f81944194c084f065f0335c0ce20ccf06638337c1a7e09874a7301084107e041e04c782add0ab88a8602b202b28133e8a5a0527814640a34047410690858811f6863845ad092783ff03ffc1dee07d040cd08ee431721ff81ffe212d42cf02cfc0b400e9f077b81f040fa00fdf03f921cd11f8c9f9f03b222158426a850e0dd28dd746a501aa41bb40701037ca0ce906b22a180fd0a136464f8335c293615ef03d621ed10a12206345af9a369099040082cc81fa1150c835a193c068e0204a11900a9c16464244084b05b722ae90ab88a8705bf269a50bb80c9f066b89878425a11e88e8a1305186e470a080088ee45b7282f441ac8a87054302b1c0ac80aca055582df941d28cd743362327c0ca20c9e06578198819bc0d160347034bc0d3c0cbb0333019c81a7606a20204a2bec096c20f8047da1198084489260b230a4e43172146409a2899f44a50263d08b40c3b048b214c418fc06384311018005dd4100111dc8b6e44c3a57bc096c0bb70204a67790ca08ca74328819500cbc0d1e0346011a115f604920b210b6e455ba4604153669b2167405991d8f1299149d056029dd10e322d3040045b7233fd1a0c8c9f0655832781a4c066e0b3a1fb484c3a20fd06047c7c47dc11d1125e82be116c4b3a080088ee4527282b919ae8cdb464f81950193c06620330810253e3e1131424c08fb8200223b9149c8b6e4b9d0261d16fc84b6054d82edc265e0409455ba32790ca48a8602b202b28193e0ca60cef219c4198e0cdf04630263c11f68519133f0b6e4215021fc12960ab7426222a6c19ae866c45bf2327c0ca205fc0683832b81a1c0d2e05cfa2af808328b070ad504004693234ad193e0cab066b832a82ce8040944a584c4820022db910ac0aba42ae22a1c34d28c9f066b8261d0bb8042132c7084b3f7f07f2439a249a03b24675c3eee05b642d4090f8200223b9149c8b6e43ff03ff81ffe1ffe101601e580ed8071103cd21cb10f388f3b0797a24ec139e064e0577054143f5e8cff434123419193e06540655819880cd40d0f0693019840cdc19aa0fd0259643512892f023a223a908c20492024801025105c0986425c21770176c15c6149c87fe07ff03ffc138c1fbf071b83a681dde0f9a07e783f1c0f7c07e447e5839990fcc893b04e7819383fe48a6a0fee87f0133ae1f770487a12380a3805b647aba1664293687e24543069648c0c10050d7086ba46a50353c1abe0d4e3687087f04a5846f4262429391ffc1ff844e307efc35801f920ffc0ffe07ff81e690e588afa0f391ff003889fad852721ff81ffc0fff04e307efc1c6e0eef07cd03f3c1f8e07be03f223f2c1ccc87e64fe027f043fa03d9a123e047e3cc304014374a375d1a9406a9035201ae00d6404144487a110844dc285c33ae1fc4053ba1488148c0a4703d127f150b321a5b0fc51f8f16d70da746d5267506d5c688caf7c7e7c7634100116dc8aee0a8287ebd19fe8d06464f832ac1a4c066e0b9d0261d09888b7e44a59091820024b8c8d1c1ff81ffc0fff03cb01db00f34872c43ce23cec1e5e8aee0a8287e780eb88b3a24d11a894cc1a1a090ca806613e3f157042fe158486a506d0824c113286d38a7788469a4e860fa2eec308c20d848f4221c44dc31790b64863c4c9406e8862f237b90df28d4a03548373c1b5644ae0b32188218bc8b5e0fbd018f10e02870446a5035583d1644d214cc1f6d0487a1ae10d748d7646a50353c1aac0dee037f01bb80e08457e0910158d46a501ab01abe06ce06f3037b808028b6f42b00226d083409170443821bd107404240faca182085442dbd18bc8560031e21c091c0c8e0743530353c0d520dbe0377036ec157e0aea4302817250b941f4148718184517ec0ba602ea1f2f82002293916dc8eba43ae2138834e8040944a58131119ae866e464f832ac1a4c0d0605bf22a6cd2ac27ac3e560f264ab8079e847727c783e3e08fb4663a56880cc48cc7464f8329819ae06943355137c149d0cbe4330a327c0ca80c9e06930336ccd54226d122e27ae149c8b6f462f230ac0c2c0c2e0617818e80b800b8603b4a7abd3d800fcf4f7181e99344a04e203dc27bb10d4c06b906d78371c121e9ef746a5035a80d8206d03dd3056006af84aa40a92089b448b8246c110e058c079da696c7ed435ac0d8406d10f730235c12ee140a08028847042305028200a15800c101ece46a501ab01abe0de606f707b1c11368c1f4487a106817fc89a7035ca21bd0d4c0847036504de8200a15800db00db7036f02afc378064fa0ac00d5f06f3037b811368c1f44438bfe85770541433068cff434123419193e06540655819881a4c0661033705964335407b8429107a68f440243d3d380fcf4577054143ce299834368234191a940cab06d3819b814ee851c051d03d7d29363cee080285600f45a35281ad406c9036801b601b6e06de055f879e50802860804dfa64f910942a9e1abe0da7094e0a778200a1ae10d728d4a03530369c1bcc0dee06b581b280da20a774f3883f3d3ce807a64d1281ee10a02884611af0608060fa6900d274293915dc15050d44a660d125e0cff43412327c0ca806620330811d12cb20460028087b88ea59dff862f22ce816d686e94375237591bae8d4a03530353c0d520dda06f581c041bce0dff0ace21be421c60c5b4f248183922ce65ea16de856021c10400447722bb82a0a0a9708cf233fd0d008d06464f8194419560662066f0339c1a4c06720337023ed338204400204a1510338c094b0b39217f0ca7423b90ffc0fff0f07039b81cde9de345af824a812560e66457705414152e055c467fa1a01193e06510331032b811f69aeb0f078395d167419d702db246aceea47798200c158021049dc44352224ac1a940dcb0374912d83ff03ffc2022864e0703239bd29e23b3e3b6a9df34495877dd210486a446a501ba484fc1ff81ffe0e6e0ef18e6f8200a1ff81ffe1dc40737039bd1ccc8aee0a828778d35d61de4072ba216c0864105212f6778a167468d611dc892a08cf233fd0d008b3a0ceb8327c0ca205b64331032b811f699d80200210051ffe0560035601ad81b9604764453020d810dc85aa441d022ec081295721cb707fe084121a911a968d4e46a501a981a9e0dee08c2a35ec1c0c092a0cac242347fb4100511dc87fe07ff815801d9c0ecf4394a3b1915dc15050d7584a501d6e9d8308cf233fd0d00868246832327c0ca206540655819881a4c06690687019840cdc08fb4cdc26d650b60092a0d03a35281ab60d5f0ec58226d0834111608028d5f06d38226d14ee841a0aa5028dc75dc1490148c0eba4ea7875e87ff8281c14dc05380d4522bb82a0a0a1f076701ca50ffc1ac14d462100111dc8a1f050d83aed233c8cff434023419193e06510655819881a4c069e0657034b80cdc08fb4a4d81d713ab2883a0204a22bcab9410053a248d4a0352037682a30041448718184508344c42149c84e204b3065fccc141ff81ffe08db0d918732839788a0705370299c39f60fcb073321f993a549d3b0cec1d12841d010b01e2e9d35421f06ac044dc74cc142e3d9a080088ca050d83d5d352e04094455855d134f8239e08029d1842160211c108c0f17424b235ed1afc86a6035481c081b2e0a1707b3268900f4492da137f1d1246a5035a81af40496450b846c8200a15800d580d5b06af836380da40dee044da1068088a84144437a35390d5484c502860353c1aac06104308a38181bbe53b20ffc0b5f0e7ba6fb47fb4100539ac1ce54e762106839ba06ac06af8226c0870897b35091bb90dec235280d580dee0437a13148b4c10050ffc0fff0737a73650834089b46afa35281ad40d7a0dce9c178dec2732d1a941ab208028560042301090092c8d7b46bf21a980d5206dc06df9159850f086f8200a1ff81ffe053a0808a19380e028ff60737a1f991a940b5f06af84aa0ddcc3ffc37529c8845af816c01254092b07e583999139e1caa494a2352d1a9c86a606a7835ec1c0c656208029ca00d03a35280d580d5f0954086f8200a369d368e36ae0802840a04238676016de8c5e42b00356c1abe0da706f70226d14ee844544d5013480c228c1f431e22eec0e0486a6036501bd88a2c1005149c8fff0e3c214d0225289cf0272027380a100e6e073323969344a072e4e349b9d8e0b06fb4e3a42f1c553c13a84ffc3ffc38e21b591ccd0401452723ffc38941c60072ba142038ca8d4a0356010e1081410e61ffe1b9d0d4401cb93448396a08029c5a0dd18100518bc856038ab0401462f21580373a8d4a06ad8357c1b4e0dee044da29dd0834044544d506ee422ce307e34ec0b6a4e2024a5108601bab035226ee41a940dee22d3040145b7a31793852840a041b87079373a8d4a06c3037b8385e04c6430821784181c1a640c790bd708752376d37be86a6036c8aa78200a6d491a9406ac06f7010d937de8424060706f7c21d418420802840a0d1b06cb51a940d6a06bd011b024b429391ffe052405258291837da1bee073321cb91cb485060d128395d2b1a8d4a0200a15801b0c0dee0df7a1028106e1bf746eda1bb90d4c0d4f036c836f81b740abf34d710ea08b4a1841098c8702430281a980d8425ea3774317a37c86fb237a63f2e18bc9bcb07b321e89344a0f17494a2563c6a7429390a0c0508078726bac94a415801bb686ee43530353c1b7c0dba22b3040142b001a901b6e06de375d0b6f462f217e00bf2108d4575a37b91a941b7a080285600ddfa35280db00db7036f02afc15d68574430281090553c100518bc8d5f044da10680c78840142b001c091c0c8e0743530353c0d520dbe06a7036ec08288abf02120574894a2408487541ff81ffe0ff60737a1f9916be6e5a1a940d6a06bd06d49092c840a08d90b6f42b0035e80db00db7036f06868d0841005149c87fe0db7213800a68112944e50271c0a10079c47a5268941edc9a5b07eba166436580b6b48caa1eb90dd28dd64423028b82936894a06a50353c19ae866c4d0c837fc193e0651062da33a819de0618027489db852722dbd0ffc05600da103db90a0c1b5942920292c1e949a2503c824a511a968d4e43530353c1b7c06f606dd1a298200a6d350b32114e044da1068366404014352035e808288846092d040145b5a46550dd28dd74423035280d5206a4035904aa020a41005148c1b3742cc82dad0dd28dd746a501aa4365e86b22551040148a70226d08341b2f46a501ba4365a2daa0d480d7a34870560245d0599061f82dad0dd28dd646a50353c34380dff18b708ee452721ff81ffe0aee0a8286a2422521950467fa1a010d048c9f0328819500cc40d160347019980cc208fb4ce681260358a8a07052b8283c19361b020737a1e410f5c9afe1edd1ae7454b86b5815f66be2148c042c094a210c00d489a3126390c5e4d7584a501e3e078c42cc868d916ac05b002c8218f10c4219a21c0d06a446a5037b8211a4a3608008fff07370675c152e1acf45ab06b5815f60e6742c8a166411be046402db21025169467a2080085a60455011c9122c8464043f0409820023ffc16d68b6a4d1b0672c16940e674204a1158cf44100111d488a708988409850f8ecf83ff03ffc35760e6f42bc0e6683ff02be80af21f9a0ffc0fff072ba2be83c841ff81ffe07f2457d07348cec0d5f83ff03ffc10ac15050cc1a33fd0d048d06464f8195019560cb70687834980d3806610337066a8331c0448056f215c10a98301e143c3c5e11dc8a4e464f21949193e0ca6065f0331c11f68498022a08e6850f0287c75bc287c76342bb8cff415801b6e06de055f9a4187ff8287872bc151010fe08ab02548239d083291a4197f054e04b70108913ee99220cb306e94d240dd785b72327919548c9f06558335c1a56132f0b9d0b7e82ba24548575c100116dc8c9e06930470c204c15800e048e07435301aa40db20dbe06dd82a9c8acc2a1834ac8456043f8252c8c74450cd1cc10012ce8040942a20ab7824b215d108d22a9e16de8610460fa1740cadc239d3144336e1a9406a906ed01c040df2462208029a1a0829060815d709a6137d040047ff81025089286504328865c820022db9230268d20b3219d716d71165099785ce8852c10050ac004144352235281ab60da70cc20445855f82bad0ae885e00c1508560af92335d19b68c9f032a032780cc406612cb30d7a0d0ca235824b42dbd0ac006d806db81b78157e0aeb42ba22eec553c2afc0ae88aeb42f00aa786a50da785ab8645859d0ecf861f8b1786a5035e80e0265622b268def437ca1a980d5206e606eb99568200223b9149c885602840541433068cff434021a091a0c8c9f032881950195606620334834380cc2066e0cd988fb845508ea843f091685b7a1ad91ade8d4a06ab037680e0005c9430f0c5b83282329d0ca20654068f01a30b174352882741ba51bac8dd746a50353c0d520dda0380837fc0df2457e149c85062ca70fff02cc8399d08c808aa08e50601025a026d90984894b131d0b6e44b382238098484da426e226390c0204a616fd040044772293933540eba424c011d111d488a7022a0122809120409441f99a082002293916dc94e6099781388330c10262c48357e1a9e567208c81026149c8b6e44c3a2619138c095a45438173856b4357d0d628d6646a50353c1aac0dda0380837fc0df4457e08008a4e454d02b79083c083b04c3a297c23a4131109502dfa146e29de2340649a2a0a0aba42a2197186832450d1956042a0337098785b7a31790c8c0bbf182d040042010252c324c916d0989040048a184680204c10011a4c8d2b464f832ac19fe0caa0204a46801534194d1d6f192e16fd0c5e431e2413864b418f10b600c4a192d0c7e0c71056017fd0c9e08131147062f2412824b416a82da41ff81ffc05f21fdf0a3a1357192716df12dd08cf99268c138a4e896e855c862f21688168c2daa0ffc0afa057b8fbf82a601804236815660b6416d20ffc0ffe07f7043a87f7c15e4575417252b1e1bba18bc8c8f0c79192f18bd0a4e462f21ff8141e050603d723db90a380a774523863c8693234ad193e0cab067f832a8c9341a9838142f682e4c1001081292dd29db0887135f065419ed0c5e47ff06318143c190907ad217c830aa0434094a21a9130c68d4a04af0369c0dc80dee037f029dd0a3818a305b7a3079174c613613ae05f2052723ff832048a0f021a0ecb85b7a3ff831b498a00425810d025288ecb43522352d1a9c86a84355235280d4c0d4f0354835581b4e06d1038301ae81b360ddf053ba13a80b928a3a030201890121e8c964495014041ed48a970c6ba15710cc286540d050b6f4c3222dfcc5ec100111dc8a4e4a828594c25b20409454d0231c0ab88474467fa24bc193e462e17748cff464f8d2f85e50287816de8ffe0c3083d6931228b7f0c50010d02528842c03522352d1a9c8d4a03530353c1b0c06e406f701bf80d8406ca06c58132031480c1e44df02e980ba80c564263231284bd431790c8c627a0ca81986119427de095c05fe31370c5a462b2187859dc225c252886a446a7235281a9e0d8e06f70362c2b4026ba149c8b6f47ff0619110960434094a210c01d9686a446a721aa9141e0d4a06a7835581b0c0da706f701ae81bbe0a7742e4a28e8175c06040487a3079123e04d402632409c1ed48a970c1222a1c0ab48cff43412327c0ca80c9e0331019842ca6405625288b6f42b0183985b7a158030aa1294435221aa91a940d5606f3037b81bbe185330650a370c1d0a7784af030f830740a77428e060bc08028c5e46c301bf8098c8c564423810d025288c8e06250352d1a9c86a606a7835ac1af606ba023611908c178da7835221aa91a940d5606f3037b81bbe0bfe02e4a181060f435280d484a5216de86fe4b73a35280c080dda0b9304d14268213844c7c2db90ffc0b7e45e7a3499193e1a66149c8b6e45b7a18b91ffc097b0b3883da9148e17ac0bf122f280bcc0bcb05bf2285c189415e94ace234990d288d2b462d214581a9e0c9f0653032ac0dfc86ba065f019c4198e0d3f0655035280c709674035205fa12df2851c051b82dfc121e879a448f8271817f4101542200134512fe16cc2fc70a4e47ff03d69141c164c08410ecb87ff05f6d140e0509050b0585910ac3b2e10960400452722db90c5c8ffe0a82859e129648cff43402327c0ca20662066f0339c1a4c069e0339018e1189415e94ace214580a380a3706a781e690d7409c605fd0243d123e1015422001345133e84a604a58263d16fc840948a1a12d00c02088e029404dc87ff0285c189416df0bcda21582ce88ecb464f22cd8193e0a9703f5233fc150c162245e59117852722db916de862e47ff05da90a100a0e0765a3d69166c0a9703f522a180ab48cff43402327c0ca20662069301a7819760d0e068d834b80c708b4b0bbd01725175c0b7e42f3171187ff037690ddc8d4a06a78369c0d740a77428e028dc121e879a448f82fe8202a844015ad0a4e431723ff82e1016784a7d0541413ae14b2467fa1a01193e0651069301a7819760d1b0697018e12e8e90e346ed2376d0ddc8d4a03530353c1b4e06ca06c5829dd146e079a426402718b49c2db91ffc17270b9b82df92e74079a451b829dd1b548d4f06e5037fcafa42939138c04a609890b6f47ff01580175c132f02e4a3d1d1bb48c0f06a50369c1bcc0dee053ba3079146e2ffa16dc8b6f47ff0158011b60b36054b81fa9150c0b4b0b8882df9175c132f02e4a3d1d1bb48c0f06a5058501bcc0dee2dc10400447722fdc0c32110445cfa2c39082c048908b30b6e47ff02f280bcc0bcb05bf23499193e0cbe0b7c83d692c980ecb459b16ea8543167285b7a5bb018ac86fe46ffa35281a9e0dda06d50172514ee8604051b96e787ff030fc0fd48a86054b967282b0037f91bfe86a606a78379c0df00bfe183d0a4e45b722dbd1ffc0b7f02e502f6c2d120ecb4284021582d980f5a4b0b22f2c16fc8d264b262327c65f4293916dc8ffe061f031590dfc8dff46a50353c0d7006c106c501b240da00daa053ba14580a380a370487a1e690990091f04e305ac416fc8bcb2d2704004527218b91a4c86944695a327c194c0cab065f019c4198e0cdf069f832a8202a8638424c0110017f4047444752267d08c008a704c7a2819081284d9041d097787ff053e82a0a09874262252c90964094b04dd0450c7a3c3ff8166c0a9703f522a182ce48bcb0b11233fd193e0c9e0b3a059e1187c0c5648412462837f429391ffc0f5a450716168200210a8855445e45b74293916dc8ffe0282858b5179405e605e582df91a4c86944695a327c194c0cab065f033fc198e0caa0b2c83b2d2c908b36054b963f84772293910ac1653047da118894c41001149c8498023a223a9118e08a708130a4e49eea126008a823aa143e1636490c963e85b7a35bd2b328d5605d301c0062dc451088bc2dbd18bc8dee037f0316918b6864605d30c1e884122dbd0d4886aa46a5035580dfc0ddf2b3d0afb164d0ffe0b0983b2d1096587e131c26da0d74952206a781bb8ac9c35281bb4438e1ffc0b3608a2115887ff053e82bde15f203cd23d1d14940a1f0b0a03ff82ac43d6a146e49b216de8ffe046d8215829f415ef03cd257c514360a370af903d1d14940c0f053ba369d1b548dab46a50353c0d520dda06e5037fc0df210e3060f217f82b6285c9431203159187e2cee2b16293a1ffc14e41eb50a4e44e301311130e84a604a591c2853ba5454ace420dc4d5c11181196569e088c08cb08450b0f0c550a4e4317232f819ae06a104c3a261914be05300294814b008e28c7e0276018e1243813e22a0a102618bc95c646a501ba416d68c8e02d805671121e8d4f0d750b6f46ed01c14209c05c943020189064b431791496064a0487a485c5b5c1005209c0846232b0da7436b235281aac104e03760b6b85b7a286c14ee8da746d5235281a9e0dda0ace218902e4c1001193c0caf0204a2a6887143298329418782e4c3079181e13260b92862418b506ee06ff8438c62d435b91ade8d4f06ab01be00e000c5e4871831690c8c307a1a9e41fa1a94104118bd06fe18b704e204b30987862f22f6c0c3c0c5b482106fe852722db9145c09c604a50526d2ae091bd4337221fc0acc0cab0ab70341816fc854c2053094e02a2041984a7015108dac4834527446f8204c10011a4c8d2b464f832ac19fe0caa0814a2a68204c53c831e43528364c292831e43ff829c80ecb4a7a215d80af4057c03f223eed29f4149b03cd2541429648cff43402327c0ca20d26034f034b82a3815381e8f11e3121f04004200a317914cc04d2031e21c091c0c86a606a781b281a9c09ba420a212c81074098644a704098a948420918bc86a446a721aa91a940d4f06ab037b81c0c0ddf0808818f1181e545a21048d4e43552353c1aac0e0606ef9514835d235d91a9e0d56037701c10a8a4293909c404c444a7114386ed01c04a8a4438c60f4353c6d542db916de862e462f22fd80bfc05c9431e22eb818fe0b7e431c2253c150e061a173f0b6e464f232a9193e0cab067f834ac1574855c4543815305bf4335d0cdc8c9f0655832781a0c52ca2522901147032353c1a9c420a137e1326088a226e0a882aea134e0b6f462f2455823d6437a08cc108a149c84e222750400452722db91ffc13960a4c228bc08a804980475232f9197e8661464f819440ca80c9e067503498195c0cef066d81a082936079a4a59052ad29720409441d0527026700b7e45d704cbc096c0f4744c321820094813ba03f224b8c7ddc2db9129c137a043f0277d16fc8b9e0833040047ff015d80af4057c03f2247dc7ddc100116dc94a50a090102526f42dfa16dc883a0a4e0512416fc894f04c32276912d413a629101006149c89c604a504c482002100516dc8ffe097804cb026d4079a49ee84fe82858883a0201051ec16fc944946ed21bb91bbe8d4a06a7835581abe06ba03550243d082884990443089b82002293916dc862e43ff03ff81ffe094f02622261914be05290296025a8083c083f0210811d1197c8cbf433021985193e06510653019500cc40cce067501a78196c0cef068701a440d140682080aa249d09d2044104eda30dc17360b9e030d02adc0c708b4f05ad82bbc56b4100516de8bae025b01725130c85fe0252050dd1a9406a4035c01c040828890f48088221809324c4608028d8e06f70307d0a6c1011426c23819110c0d4f06a70414820022db916de941205bf22eb826f40409432923298198e1015448f8243d0d7086ba46bb235281a9e0d5606f701bb80e0805c94808817f860fc29391ffc094f02622261909c404b207a3a5008193410e30308237b91a9406b8036493fc86eda1bb90d4c0d4f036501ae8121e8524137f0401452722db91ffc13cc09ec82df9129e13384262237690ddc84e206a50353c1e8e8d5f035d01820121e87e4424c8226d253e088607dda105115dc083a25f908ee452721a5126944d8e11dc8b6e46a721aa91a9e0d56035d0377c121e9338048f82df923ca23ee1ffc0bae099784de81e8e860803f224e85107404b604c321290277c13391f7713ba46efa35580d544a7e08028b6f42e4a40b00bfc13ab4443010510d488d4e46a50353c1bdc0e060808861189d2018450a6c1011426c21c051a94363a1bdc8d4a0352129f8200210250ca48ca6066384055123e090f46bb235580e084b6a08008a4e45b723ff809100936097801e69110e132c0991a4c7426a8136309b504ce016fc937a0204a32790ca48c9f0653032f8198e101544978231823a42939129c08ab02622261914be052c04b5823a9197c8cbf464f8194419d40cef027489da85272335d19b692f2464f8195011564b4608008a4e469321a511a568c9f0653032ac197c0cc70655040550812892f045588ea8200223b9149c8b6e420104bc82670134705bf21a51261a8ca60497917485b7a3ff8175c04b6099781725130c8f4742ff0129025c48d8e46a501c0496d42bb898ac293916de8ffe02e50253c0b9284c44303013887a3c293909c404b4130f040047ff015d80af4057c03f223eed262a12d9263513204808a4c70380c4c7421c613100c210dda46a50357c44dc4bf10812854c064f241d42ae4293923408cff49748682860fa1be91aac0d6611370d26434a2327c194c0cbe0663811d108c24056129c094f214b0560044da357d1a940db7036f02afc5754100116dc92d90204a327919548c9f0655833fc1a5647d2080092a7149d0a4e44e30252825c284c4466ba336d193e065403310198494d428b81294134615dc468214741362149c8a2e04e30252895f41001109c0429081310e518bd0a4e44558151015748cff43412327c0ca80662033084055125e23aa08008a4e4338a19c9193e0651064f01988197e10154497823a908e888ab0230840982002293909888cd743362336d193e0651032a032780cc40cea067781984081290154455824bc13b48471423104e98200a106844dc335d19b68c9f032a032780cc406612537057e162f0401442d010c420a4246844dc1025202a84610497847484efa32fd0ca233be0802842c02180414850f84a39243237ba210486a446a721aa91a940d4f06ab01bf81c0c0ddf22bf0fff032d01a1808822b5a24fc875024d70c5e4939842090d488d4e46a50353c0dd20dee05b5a423490f4100508a004510755049b4143e11da2478317a246829de18bc85a2245f123424810401492aa114008a20484024283aa8143e0476435b235b91ade8d4a06a7835581bb40701037c01c008afc3179210486a446a7235281a9e0d5f06d38372c0dd20dee035d0381816d685b6484682d18248485a8212f0a1f08f9231790a280a2a14ef04341cfd06b646b7235281a9e070106eb01be020fa2dae2432369e16de8560086a054985d50549890d05b686e585aa8200a10b810cc105218bc86a446a721aa91a940d4f06ab01ba41bdc0ddf05b5a40b020fe86480c21067a43288d3e8374a35280d48420a21061ba6149c8b6f4308218450c0c0bf602e4a47ac1e548a2e04e30252809888cd743362327c0ca20cde03390263c26742db919ae866c464f819441a4c0d0e05bf22a1c56b42dbd177c12f2157491a002a20409855d22a1c5bf4412c62f435281a9e06e9035d0381820962dae16de85fe0308a174826b4253c5bf4463c3524405834a431791aec8d560382063c862f2243d0d7286ba46bb21a981a9e0d56037401bb80e08102c0308245a48144253c5cfc1001149c89c604a5013050988896a02150102523848c9e42fe02e7d193e1a5a153c2dfa08008b6e44b5025ac852c327c64f4335d0cd88c9f0328833780ce44286236610260d74243e10fc106620ec15c611dc894e08d4a10a810fc0986447da45b866bc35281af444ce129c0544021502619231810660ca232ba0812854402150aba842782a682ae4100115dc0a9708ac245ac2ae418410c2285fe21bd11050cf30b6b4374a35280d700d7a024b090f86a506e9820ca131122c432ba0cc423ee1a941a9212dc27de21d445a61a9e1be20d70243e1b9606e922a3096a0467842282002335d0cdc8c9f0655832781a0c11650813111745bf233fd193e349a194c0cc711f70b6f462f215800b64864821510c9f0cc5066e46558d0682a210aa88b184d1862f21841181c18f222c619b2109e054e156f06510ce506510cd9107f424710e488718184521ce18421a940db7036f02afc2ba42bb8152e156616de8c5e4308a452c30841814553c1580896c45183084424c5b5415800d6091390d65063c451da18100bfc1726149618f220f8317a1374305a150c1faa08008cff46832327c19560c9e033701025109e0967130f06a6035481b981bae05aa16d50d76121f104e092d08a711d5084e023204748653069486a506b685b5a42b45b5429dd0c9416ca0ffc112542730273c3c841ff81ffe0e6f44e70e5785b7218b90ca08caa4328832ac1a3c0d2b02c8218505bf4100116dc855942ad217980854084f214b0b2743472347d193e0cab067f833dc0ab2855a44bf09f78673a327c66bc2b590ab28d0e43288680826489ab862f215801abe86b04359235280d4c06a9035c0373c1bce0dab0487a16c90c90064a060fa29dd14742ffa0dd29083121f0b6f45eb82f782e4c2dbd21be317a181e18f20c9229de21ae2dbe12d4108a193e1a3a174c2ffa21b805c94302063c85b7a3179174c0c564323063c85ed907385df85c9883b867185d381744308c353c6a74166816d686e94375235280d4c06b803700371c121e857e022e016a02c54353c6eb4100116dc90bb454302a1c0a8807ec07eb10a58200229391f6e8f16479723d590a8a09c6051702528081284d1464f2327c338c16682d541bb91a9e41fe109e10260d4c371e183e861042e80bfe8204a2df919548cab1a57098f13370d4a0e0310824352235281abe0dcb05b522dad0b34056002d52246c44dc20ac587415802d5413844dbc12d8204c23b90f880fdf11f70b6f462f22fbc0bf0307e11dc87fe03e301fc847dc16a0825c16a02db4352835c4100510ae085f08290c5e4703063c83082192031e4327c343441c82db4192853bc12982674327c673c343d193e33fe152e2b7a0bd4172611dc9060047da38a81dcc07ba03e2106a865504098200a317910d40857042f840c908288a8606a7241487bf4100518bc8e3b077b81f401fbe086a042b8217c206484144543035390fd08d4f02d401ae81c0c412e18bc86b803808243d0b6018f211dc8fff072f01cd047dc246c487c2a1c0a9841021a9407010c7908ee45b7240e811f68fde07f38b7e85b723e1c1f1e2dfa0ae88b5e0c7908ee43e401fd047dc23b90fb807bc11f708ee47bd83f1847dc2dbd0bdc0bd60b930aee156d06480b65040145b7a12e40974041442e4a1aa91aac377e080088ee43ff01f180fac07f20204a23ed0ca48ca6198f08ee47ff01f081fb623ee18bc87fe07ff0401c1fdc0fef43fc83e180fdc0c970c790c5e43ff019300c9c0ffb07c703f981fec18f2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19100 23195 == neg 38 ||| neg 43 ||| pos 60 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19100 23195 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), ⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [3, 15, 39] (by decide)), ⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 15] (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 4] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 4] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 17, 23] (by decide)), ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), ⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [29, 17, 57] (by decide))⟩, ⟨(m.upC 25 1 [29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [30, 18, 58] (by decide)), ⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 23] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), ⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 39, 51] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), ⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 6] (by decide)), ⟨(m.upC 38 0 [34, 54, 6] (by decide)), (m.upC 38 0 [46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [45, 33, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.upC 42 0 [43, 46, 58] (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), ⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩, ⟨(m.upC 48 1 [49, 16] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 1 [48, 60, 20] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [61, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 25] (by decide)), ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 49, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [62, 50, 42] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), ⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 59 1 [58, 57, 51] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩, ⟨(m.upC 60 0 [62, 56] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 52] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 3 (by decide)), ⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩⟩, ⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 2 0 1 (by decide)), (m.bitC 2 0 3 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 21 0 2 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩, ⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 2 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 26 0 3 (by decide)), (m.bitC 26 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 0 1 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩, ⟨(m.bitC 33 0 1 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩, ⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 2 (by decide)), (m.bitC 36 0 3 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩, ⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩, ⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩, ⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 50 0 1 (by decide)), (m.bitC 51 0 0 (by decide))⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩, ⟨(m.bitC 5 1 1 (by decide)), ⟨(m.bitC 5 1 2 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 1 2 (by decide)), ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩, ⟨(m.bitC 14 1 2 (by decide)), ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 5 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 22 1 2 (by decide)), (m.bitC 22 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 25 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩, ⟨(m.bitC 29 1 0 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 1 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 2 (by decide))⟩, ⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 1 0 (by decide)), ⟨(m.bitC 43 1 2 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩, ⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 45 1 2 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 1 1 (by decide)), (m.bitC 50 1 0 (by decide))⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 2 (by decide)), ⟨(m.bitC 53 1 5 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 2 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 58 1 2 (by decide))⟩⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.bitC 62 1 1 (by decide)), ⟨(m.bitC 62 1 2 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 1 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 44 1 (by decide)), ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 41 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩, ⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩, ⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 41 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 44 1 (by decide))⟩, ⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 25 0 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 44 1 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩, ⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 52 1 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩, ⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b68 : f 68 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = true) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 137, 142, 155, 193, 214, 249, 252] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 124 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : assign p 68 = true := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b126 : assign p 126 = false := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b38 b43 b60 b68 b71 b77 b96 b107 b124 b126
