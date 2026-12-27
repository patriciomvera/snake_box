import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 10939834499) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 118482109704489460334379140) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 24740957888517)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))))) (.fork (.fork (.fork (leaf 119691183188135269272494218) (leaf 1171471)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 96217938911367))) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 18143619768329))) (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 2080595979))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129505521691))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104984289447)))) (.fork (.fork (leaf 128104984289445) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 59927477723179))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059301) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 97318524477583) (.fork (leaf 105015105904807) (leaf 105015105904783))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 1466419))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253)))) (.fork (.fork (leaf 64324987412517) (.fork (leaf 64324987412501) (leaf 64325524299797))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702322573477) (.fork (leaf 134702322573461) (leaf 103915996881045)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841255) (leaf 135801968418983))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030286625992909299906)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 57729259986953) (leaf 48933166948361))) (.fork (leaf 57729259970569) (.fork (leaf 57730333810761) (leaf 48933703852041))))) (.fork (.fork (.fork (leaf 57729796874249) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 128107132035271) (.fork (leaf 128107132035269) (leaf 128107132035209))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132727140421)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))) (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306155323533)))))) (.fork (.fork (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 52232238784583) (.fork (leaf 52232238784527) (leaf 52232104534031))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 140244250453817950360633488))) (.fork (leaf 140244250521373594172883088) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 64327135043605))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941)))) (.fork (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 134705007206549))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))))) (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 65427317923927) (leaf 65426915254343)))) (.fork (.fork (leaf 48934106488855) (.fork (leaf 47834326425623) (leaf 65427317907479))) (.fork (leaf 65426780905495) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 122609976631495))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)))) (.fork (.fork (leaf 103972048137830297449857048) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15369789603)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004481728715) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838))))) (.fork (.fork (.fork (leaf 1974385) (.fork (leaf 70926084186217) (leaf 62129722695761))) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 67627817787491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383))))) (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528440164409) (.fork (leaf 66528306077785) (leaf 66528305946681)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 17114816755) (.fork (leaf 16846315739) (leaf 1252872095844639916863203786938))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4342047)))) (.fork (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))))) (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4276537) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227433) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4473225))) (.fork (leaf 4505993) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4555175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4538823))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681))) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461)))))) (.fork (.fork (.fork (.fork (leaf 4538845) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4506093))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13690830859) (.fork (leaf 14227767307) (leaf 14362001419))) (.fork (leaf 15033171979) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 9663832080) (leaf 9866182672))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955)))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1335315)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1204283))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 15033171987)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 942099) (.fork (leaf 1204339) (leaf 16643981331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 10201030680)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (leaf 10201489432)) (.fork (leaf 136349643374616) (.fork (leaf 11677319203) (leaf 12080021539)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 942115) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (.fork (leaf 100067235512366) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 12214755382) (leaf 16308944950)))))) (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 14227767355) (leaf 14362001467))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691150412) (.fork (leaf 136353133035596) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3c2813ac0782078d01e381dfe0fff078ba1dc01e2c0781078d83b7c0f180f0b30afa2b981dfc61c003c3184f5a96e18ea430e031180dc88dca46e5a8cfc0d340d37069d037580db00daa06f585af81e1c0f1e434c02cdcc2e28ace0677b85c5747c4f2db87308e603c3184f5a96e061c0c7523118187e06e446e52372d1b9c869a069b834e81a7e06aa035801b401b6e0ddb06b3035781bd60d3e08d005af822fc0f0e078f21a60c334588230cea14870b34fd4cb8743cc1c2e30a26053b028b81454616630b6a3c1d0f08e17170c3a2a380a920a9a083c253e41c548dfe07591851a117d7f59c3088b37c2f90400447d2e3f1115e0456040d2241908945ae2080088ea04658636910348ab20220815e990ba0b6a03260b4f83c521738b1586115bf8d5bf90783a1e250ba4065121d5a166ad19c170815dc0b8f05c597f19b7f2516a0f150400447d38521102e0450022883cb8100e040603cc384f5c2a45fca1e3f098f30a5a1a680dc8230e079fa1752fddc1a880d546090c2050f0e30a10f0f85f3b3db9bfc484c49ee107862fe49827589026109c11d0770077f81e041e340fff078ba3c581dfc6118076f9846515cc54b7078f21a600f1c6028478583c38c2440780698381488bf96859a29a4951d2686c2e2c171e078a708e8148708d416680a425bf9a2d1098fbf8d078ec0d705c23044234ab08a4166a8b54335c0f0c54b7078703c681e1e8eff308483ffcc13a60a01e9f051a078b01e300f02275044c783b7f080c10d9c7e41e381e160f0e2fda21708c11ee0a96e8501b911b9686e646e721a681a74069e069f81aa81b0e0d9606f7835781bd60d86069f04680459260de306fae681bfc885d105cd81e25c1501e2ac1ad836a0a38202c43e52174705543c1dbfc8d34a442fe0ce828f17f910ba20b9b306721e250f14885f33d707863047b82a5187c06e446e5a1b990d340d3a034f035a80d780d8706cb037bc1abc0d7706f5836182340275042e882e6cba1422c903c4a1e290f08e0a10783b8248a5da8c73304d214e8c14d46d6c1423e5e461d823ec134853a0677af21114ce0cfa464742f5822c1cc2878d17f1d17549d420f008baa07875fc7847d233bd1514852802948241919f48bcfa5ef0a9b3015100682e15fc7828d606385f3a3c790ba8608942fe5fc787875fc9b04122b981dfe0efe13a821e3b01443ffcc0f48ee603bb01de91dee0eef6fe4077e87ff981c90f220f2e079ba3ce80f30dfc81e7f0782303523c381e340f1e6fe3a17513a843c3afdac3ffc1f9e8fb603f483f381e640fd6c0210d2a2a5b846b8837c2750702e03f5b01441e381e1c5fb445cd817440f148f0b03c4b47d8a3a841c468eca1bc10de4869a069d01b000d9206f406f901b30b6440784428e18104a37c932ac08151ae734108fb433c346f91bfc0e2a073781da4200c51ae0783229ac153c8a4b301082a291e0e852c052b833fd0908868a02480a6a83b4b7f043b55803c1f6c07e907e703d7c1dde09d6c02104580325019d10de086f146f3a1a681a6e0d3f036001b101ab404f844f9a11e1459288ca85b75fe7bf6954b7078703c791e160782076f83c681e2c06982ffa21668bfea0521203a81e2149485ffb03c034c1c1757280611cc417227be9073d15f48ab20f1304e9bfdf5fe7252fa2a68a60edfed4275156cc8a8d7fa90a30086a84295fe7252fa2a5ef33c17081e1409d6bfc758ba1e1f5fdb1e1f0401437f03ac8845e841048330261e7b6552dc0f180efe076f82cdefea43c19734150c21e3c85ce02e902eac0f00878943c526380ad7f089a131f79a217557f1e0ba97ed60ba8078ebf8b0cd7bccd0eff04eb03c28bf789d421bfc07000759074a985b2e18a0ee0078103c303b7c1dfc0f1b03c603c581e165d672f41a16681e1e8b3a2f73228980a820a76053d97e4d0a300519028a014581e3c869803c0225181e0e87845fb336300b1700dfe07150fb057d248e1f47132331c199563d6beb20f1e428d028bc14560788447d23ffc0f00d3070783a1e110878101e46ff03aac0ed210062c552e6817fa62993063da37591bae86ec434d034dc1a7406b206d781b900de806f806df88c3894088cdf033717d8517962e82601303429172c8bb7048321130125e85b416650cef6977a2ec81a140cfa43451341873201e2a08008fff066b81a60bdce88e604a3162a90f10b9a054c99776508784f3306eb2375d0dd8878a434d034dc1a74069906ad81ac81af60daf037201bd01be406b106bd036b80d900dbf2f8c128110b9885a2267a237f81c540eab075d01da41db40ede2f7c8271dbe44081a42b6025d816648a3642f33098844302ad813668b1b44ad012b8b0fe8bb3051b296f578bc100111f48cef6f8221130112e0906440d211081366cf3e04ad01060a2888a3642c622c6d0cbc0b2b05db926c8200223e917cc89c74308017e99e7c88870443024196df4206a080088fa447da1130112e0906440d224280884048444d9b52b5b3ae895a037e03c1d1d5e56ce7d255e7f0f015e90466b81a60bdc088e604c7de8683c0225180a4458aa6c79153709f0a861c047d233bd131e07885cd02a64c0f14ddd946eb2375d1bb4869a069b81a780d320d5b0359035ec0d8006c606d781bd01be406b106bd01b100d9c0dae037c03668bd5c5816429d014a40a500cfa448321798089828d84599216d8497c33bd0a780a7e2f522f5d47ef825c543c4a3c1d195f7a4619dede8546ff038a80ed25908470fa3899a9cc25e1437e01c080f128caf075783b3819dcd6ce0783b0b9ac37c3c79bd18898f2f43d30784c797a1c0f00843c28c94f85847317996ebc41c881d976c6abcfc88e60787a263cbccb76aabcf48a9704a3176b07a5d79d41e1ede7628f20788ac61078885858263cbcd08cd70787a1e010878052025308a64cbbc851c34515cfb4919f83c790d316c5e1e360f1603c603c2cbace5dad03c437758bbbe0f0b2f24a1538153410786ed6238a90b340dfe037f146f87d6c078455f1028a80a605d0a268da14a279c577e10b345e142f21a1468b0733eba1e3cddd9434c018a01bac869a034c835ecbc7258399f0b0678453b028b814540f0743c22fd998538467306ff038a81d560eba03b483b681dbc5e1b437e03978bc460cff464f59d7ac3da331c82948766438003918099c84fab3af0be7439001d90099c8cee60a52306a2b14217c7d6c8df7437f21c050df80dfe038101d900ed20eb30803162a953260c7b46eb21a680dc85dfb078f3638db3c8c14a6c6015b3aa2541468461c4be494bf5dea5f5b21bf93d060dfe03b484018b18c43d42c5683c790f12851a2c1cc0309f9a0a64cbbcc5c0a1e3d051a27d728c390dc8869a06eb02cd863dc46811ab6869a06eb177241e160f1e434c1550ed8bc2898152c0a970290814780a385dc547d783ecd0f808d2a2ee424681166cff4e166c3fd32c1cdb2eaee1234a81ff7759e0f180f0743c2375750a60085f1f5b237dd0dfcdd0a037e037f80e6c075403b4974c10b344a8660bb1346db3cc376a1675476e153445a2ba175d78451301500145c0a2a028d17644bb3687d807f903de90ffc84ec034c17656c5543c581e160f1e434c176547341620615341078471534719cda410051f4c0fbe07e38207c85e80f7343e121f250fc88a6b026081a600c5058f66c40b6cc11c4e8e2a425001bf01bfc17b843b2013e867743c381e360f0b2eab81e301e2c09d62eb322a5c153410784713a38a90df80dfe039001bfa56f434aae1b4e680baba58aa478323498200ccf8543b4a187212d414840a380f1e469513eb9ba141e1210be39a01f5b237dd0dfc86fc06ff01cd80ea80e2a03b4974c10b340b3a04eb01e30ba8a8f1620f10f160803162a90a3c051c029083c791a5407886e9ca1e11ba1505da1e0e87846e851297d8242908302e303759247f523aba165d0f099427a0c21fc900621ea11671b15a051e028e01484ba328a86054381e300f088f1e43c521e2570d81c624cf4a30e83c603c791a54386c2403a8c39ba14410147cba11607bf423ed0cf08bae05d7d1dd82a7402e847d372950b840f1e431108c39187405c6066f0336c0dc88dca46e5a1b990d340d37069d01a780d4806aa035e036581bde0d6e06c701b601b8e0d5e06bb837ac1b0c11a02e5c81340b9b088ca04638707c120cdcda23ea83c680f1c0f0e0787a1e21167451c9a3c9053a05271c638200373410a74050a450bae8a412fc884611dd08fa4677a3ffc8faa0a8a4299014c419f485e9048328c0c080088fa42770959512fccf7904230213811dc890f0685231cc599414c011f4a30e466d81b911b948dcb437321a681a6e0d3a034f036581b1c0d5e06c302a290a4c04ee111290df8200223e91e3ca30e461f01b911b948dcb4373237390d340d37069d01a781a7e06aa0358036581b6e0ddb0378037bc1b1c06d806e3835781b540deb06c3036d81a7c11a02e372232808cc08c7040d22cfc120c88aa2080a1050b8ea0a8a6e29014a8091405a6b87d0cef429d014c8141c1f33467d21a083394100111f48cef47ff823cd08f08826040d2211808425c53429d014c80a620cfa4483222ac121e04ee12b2a32dc0cd805e9068531f5418e64f2d0b311a61447d233bd461c86e446e52372d0d340d37069d01aa81b2c06f006c7035781bd60a8a48100293819f4a30d120d0cef467d23268196619ca1455525618f685964318a3368693029e814fe054202a205af90de88dea46f5a37b90d340d37069d034fc0d5406b8035e0361c0dac0dbe0375037580d500d66035f036380db006de034e01b080db40dcb06af83c791e34078e2ded16fc111cc5c022e062e1f2dfa57014b8100f0e0290dae882cd03c3d1675170a152e0a9a2de910788573045f8b7e85bf52dfc814841e1c5b1742cd5a37854b841e11e1c3e5e0f130b8f817109964265210019f5a2f9ab7ce8ae629839297d467e0f0e03c036a0d0b3568d6131e05212df0a2a68128c5bcf20f10f0e0787a1e01b622843c23f78166a2e14187018ec0c720cc0863a80a425bcc2c7b23c381e1ed8f273690f4b47a516315cda42a680a8c0548027616f181e1d6c5eb6d688e60787a2ce8080088fa45f323c38734087886c7915e4cb7005b852dd0a1080103488861f2733cf80830095a28a222c6d09dc0610060f82ec8138e8509022601e11120cc67302ed013399c961e2608008401447d223ed08208411040d2225c138e84b6025e025d8109604ce4623a1e1111dc88f3439033cf9090c5213037e024191e0e8e270248062b02425172cb11e078a43c4a1712017c100111f484a81f2722218110e081a448321080112e049004630271d11dc88f344bb1484c0f088f074259062b0e22423e91e1c0f0f5cd021e01167458f203c433ca80f14db584210015b0112e5b404599212a0179c1a567c9d0400447d22f99103488861f2733cf80830095a28a221631163684ee030802b5c183e09c74284811301656046a048322dc90bb42cfa0800bf901fd3afeed082206fc040d237dc1c4e08972c842271d0e2484b60380039182674266d9ec363da950c8dd646eba37690d340d37034f01b000de806c4037c0366a7a7c100108cc45a9445781160103484ee042342dd8388838e81d65234e0ee05b1144a314c1d1e140edfb6155a6542a3015201e140edf2d41a239ad72d6ba112740a9a2cfca41e1805c878c03c081e181dfc07166c5f237f87cbc0702042f963181d640ecb03c4a3b581e1ed6240833019d9171e56ce07832e1ccad7e0f076a2501e110a610bbab4ca854602a401e300f020786077f16a9115cc5add1c215ac7ac5c8e2980f12906605c79283531d486e446e5a37390d340d3a069f81aa81abc0d3e08d0045f8a706534a03c233ddc783c1e2153265aaf46ff03ac8875090662d5c2194479200f0743c534801145c0b8ba86751fc4c7521b911b96869a069d037581bd616be747d58ad269001e2559844d0d43c5263a90dc8d435434d01509de042f9d0cf08f0f431407140b18c3fd41f94a2c1d160c976203c4237f8b4c88eab03b4962b421fc860c02f8a1a182d268cff43b223b2917ae06fc06fd83abc0ec20bfb465722b7e67d54c1c0ee0078043c081e18b1560f0f457302cdc0ee042f203c021e303a2255c7279ab34540c3818ea4e1481b911b96869a069d037581bd616be1d1f01e219e633d620ee162160a4210752179018a09eac89da22d72716c38a03f1b14c9833b93852054602a40e6811bfc078a43b223b291d560eba03b483b681dbc58ad037e037ec0f128eaf072d81710b2c24a5f463da37591bae869a069b81a641ab60d7b037201ac41af565ce94bed349ab9155c729a4acc283c6167e4a6920f0f6d08a3bfc0f14d9ea6c5522e2c0c3818ea42a40e68119dc86e446e5a37390ec88eca4765a1a681a740d3f037e037ec1bfc0dd606f5834f81d9e076c0745845fa86b43bfc0f14d9ea430e063a919dc86e446e5a1d911d968ece434d034e80df80dfe0381037581bd60df703a883b3c1d160eab071359f3847da2a5c094404a003b803bfdcd7c1e013a2208f74677a19e10c700b3b463dafd2a1655297d9a1a8b8b2ae38780834f02938ec3c2b981674052122d7237f81c540eab075d01da41db40ede03b803c2813ac0781076f83bf808008401477f83c6c0f18078603c4241e0b1ec854602a40263c13b439a043140a64c19dc8764476521d991d9c86fc06fd81c000e040df7072b039781d5e0e5b072301d001c4c3eb62cb0831ed1bac8dd746ed21a681a6e069e034c8356c1af606c0036301b900de806b106bd01b100d9c0dae037c03668b30a4a5f667b229d814f6598903c0228b814540f0743c2319cc099c84a80259026cd0820888684533fed5f608277cb2f63c1eb2e607805ff6afb0413be0f074293165ecb02c853cb21108fb453b0289c0f08846c233981211b0f6a3a20800840145f324680b0728a76053d828b8145459230783a1e110bf4c673279f21339110c04b2396304004200a23e911f68be645f3a19e10c700d27034a029e814fe054202a205af90de88dea46f5a37b90d340d37069d034fc0d6006bc06c3837580d7c0d8e034e01b081b960d5f063d364200f00d92302fd217f89e7c8bfb46350221c110c0906440d2124008980420046301211138eb1f5420828bc0096c0bcb05e7033fd099c878a441f33a68200223e911f68be6433c230780c2009c7444b81130103489064443024281154091644d9a1211176405da025402568533087894783a33ec9506fc8e08008be65ff6afb0408f884620783a11509e76514443080307c138e8a17044b88b241034895a13dd1078b10b06fc038103b3ac58c217c0ee0067847ff9639d0d300d2e069583eb819fed1c60ed327506ad121e041e1607862c1f818a07d6ccfaa2c63237dd0dfc870152e2b0a700f14859a059d01bf01bfc070203c221e210ec80e2a03b483acc19dc90782b67162a91e0ed6c9734151c7b187107868e30e2a8e0d3eb6859d1472c3c041bf92e41629e0e2cb9b4438103b59f6a552dc78f414867bb4e2d9b13686fe45478152815360dfea40f0be7433c23abc1d9efb6e805ce366152f3eae0a44fa3aab708cd7078dd88585f3a19e11bee870152e2a1bf00e040cca066381d901d66589017f706785c5b2e3d11bee86fe52e2a1bf01bfc0cc703b201da4571633fe1bee86fe4380a97150df80dfe038101d900ed20eb37949078103c30275ac40c2e2eae5c3c281e1d61f2176605da2c20a9d383c158798663829b850fd5adcb0ea859a22d18f0f8787a3b7c1dfc58526ad3a2c2ec3753d4c67d5616509bc45a3431415d140f008a2a051701e111e0ebf66614e037f87d6c0e2a073783a781d4c0ebf03b483b7a330c3c19ae78d6ec0515018a058c647e30f095744426f15d3511cc576803c61569d161645a34314161190a88e90aaf66583a252fb60fc99ac96be482106f49f5b33ea87aea078a42e20789ac03023e919de8632063da37591bae8dda434d034dc0d3c0d5b0359036781b5e06f406f901ac41af406ce06d701be01b345816429d014a40a500cfa4483217a0733e044c0497a2cc9118c046415b70400447d22f9919de8a8a45330299c96108906467d22ffc110e0bb70806a245998cc2c6e080088fa469381a5014f40a7f0b5f231c80de88dea46f5a37b90d340d37069d034fc0d4006aa035801af01b7c0d66035f01a701b960d5f2be135f6c138e8897022602069120c88aa0443026cd122c895a02ed03c1d0f12bd751f5b55f68200223e917cc89bf0308017e99e7c8887044302419103488c604bb023cd63ea88ee43c222f38a426429c03c523c1d7d6c0ccb290f06768200223e917cc89c64b33013850898081a430802419115405fa4221018040c00106610be2be256318e6d057be0dfe073303a781d4c0ebf03b483b78af048a7a053f85af90de88dea46f5a37b90d340d37069d034fc0d780dd6035f01a701b960d5f22e1231c808008be66bc50271d0c20084602fd2206908253cfa080088fa444b8113085b6081a4483211084d9c23e911f68cef616421240120e5597434d0356c0de809065e12a37690d3c0d9a239781e118cc205360783b0461149c0a8a4533833e9134ca6820f1819782baa95d400f108b3a1c5315c2c8b40b88103c5237f88b5ca5bc6ba195c8c0f12998102e24a5f82a2029f8093c56ca5e421981aba605af8775f3372ae8a1e020de88deb434d034e81bac0dcb0cc09040821e3f5f83c6573d85f3a327c177c0abb05fda186672cd5c9411f687804783354c17d1cbeb51c5b22bfc1bee86fe4380b172c4b8a86fc06ff01c080ea8076403b483acc19dcbc9d2b664d03847315c1478341b911b948dcb46e7347780d340d37069d034fc0f1286aa035c036381abc0d3e03270327c0ca2387c0bfd03c1d0f08d1ed023308ee859d0e298716a45a05c40837fab68c23ed8b468628059d01e21add84cd056318af898b8216be46ff1052919dc86f443b4957180d3456d86681a3758198c090704850efc0820423ed0cf0beb667d5037dd1bf486fe5eba897150df80dfb06ff1340d0e6c075403a901da4120e318213a4110b95f12af7c58c60dfe075303aac0ed35afa1d9645ae6ae125bc85f3b0bfc33c4241c630552ee21154806ad8c8544217996be82980e8fd0d340d5b037a0468084c720320a8502e211f6cd0362df0241c0cecb1822a5c8a9e857302cdcac34078c076f83bf8acfc885f2b3da33bd0cf0861c0623063a90aec0af203722372d1b9c869a069d034fc1b6e0dd606f7837ac1a7c16be08bf01e250f00abe25cda0af7cac482c6315cd93ca87fda847c46ff0e69008a85323073583a781d4c0eab03b483c1dac9807885fa5033fd18f6868a12968cfa84c795890acf24a5f69a6507c82002187031d486e446e52372d1b9c869a069b834e81a7e06aa0368037581bde06d806af036a81bd60d3e0b5f158dd793ed20306ff038a81cd60e6f074f03aac0ed2564416318ae6c08f888f75f6081e25a6ae0f0643c534c8c1e0ed64c02c256278677a2c2c85cc25dc067d2b3650d1408d7a0e906784e88a10e01bee8dfa4380b0a700df80dfb038101c800ec8071eac47078048d001e25a6ae0f0669c194d280f088f075d1f010010b08078867bbb4d240f148ace02bd28cd0597c137aa39c3acc0cec8cee612b02a791a3c0a73467fa1a1949bd571cabe8078c076f81e0157c48dfe22d034d24ac1ad5fa477f0658a0b95572094be861c0c75357d80dc88dcb46e721a681a740d3f0355035781a7c55fc08d014d28783c1001abf223ea1dfc45fa08a004512a2138fc8328948786774217cabe20edfabe105b2a87955ca430e01e01ab90078c0c7521b911b948dcb46e721a681a6e0d3a069f81aa80db00d5e06d5034f81dfc11a029a501e29ab9a058405f3a1e211e0e8bbe03288fc05159c0bf602cb24176a6842c2ca7343c1e810f040694be878045c5878a84735474833c2f3d10c9c3e909f3f0be75e53a19901d9e8bfb437e018300ea8058045bb85f1aab42217c0f040f0a2ad90f1e84c7d48f869501e041e36078c2ad601e1aab1427581e1c0edf077f156940f108b3a8b470b0b2ad0a146808781e020f0c098f021e1168d7d6c878042cd01bf91bfc5192ab2d0dd6784b4a5f668e105d83b20412142e301e251bac8dd746ed21e290d340d37034f035d80d8006c9037a035381af406c406d701b841b345578078331d700f08caed295e0f078200223e909bc04d02ab4b52381e0ed56a2a4e22419116484900443020be8bec14a2a5b555083c241e080f02555b2aaf01e18aac2d4b71e1f077e07eba2cde8c342a7c1f6cd4b70fc90ae62aa0955501e1c0f1e43c0352f1e70c3c791a54051a076f83c380f0c4f85430e0fc481e36115103c608c390dc8869a06eb13d590b34f09614d72b761e1c078c2a9883c6c1dbe078068e101e181e3c8d2a028d13eb9461c861c03722fc4a8c5423980f1c07820787154a479c287812a5e0f1e847db53f00f0255062a8c154590b642e7428b51005570be88da05458121153428e2745bd274682cd1229dc2153cd97368399616318f3fca96a8dfe1f60829bc0e48072a073303aac1d7e411869a41cf6847da241c65a4861c2795153f4a99c4f3646ff54bb845b54cf847dafa39736054dc2a7b2241d8d6c23eda9b4b8ee6a73011f111eed4e4446b812111c54871646ff01c081d6445ae476b3c9d870fb47e278f4100508b8041046fbafa0c0df80e1f1abd88f796790e2067955340d1bfc06fe038883ac899e8847c447bae2049f5097d217962f7e9e3c11f211f68a5702970123008f88e1f438821c451c4c86fc06fd837f80e040ecf03b083aac1d9c3182605f0d2aa3570ea62903a14e067d4e51a15cd4c7e110e7146080288fb4242352951c54881e040f837fa79b423ed1c3e0754023e2ffb508a8049a1f548916847da12111c4e8714437e037ec1c3e070e02393fed847d2420c120c88c7047721aa97998e3ea080088fa6827223cd118e08ca7ae147f0a8eb412148450e3e87d540dd646eba37690d340d37034f01ac81aec0d9e036a037c81af40dcf06cd151e41514863248ef0cef429d0293c742433eaa8e63c7a174d3c9e1ffe544842a702a381e2e8946083c212801c4e8714471521c597cbc06fc06fd837f80e040764072f8395c1d644f36476b0419810be5329077f01e301e360edf03c021e250f08d34b05151512c0f14d43520b7863aa0b84173a7d4428a8145c3dfa4ea08698076f81e301e360efea86d05c22a1ca2e3c17160f33479b345a87b208dfe8b410f1f68b49480d65ec275aa185413908aceb1231d4d04e4455bac4859b8100111f488fb433c34d5ca798078045d593c9c793ed203297cb297d1bfc078a430e030ec31d48e2a075581da4a65a06e446e52372d0cec8cee434d034dc1a740caf064581b401b6e0def06a5835b81b1c06d8036f035781b540deb0b5f14f5ca688078469f71481d14be05380537833fd0908be6a464f0242817960f0744832289c08d00a1742dc221384bf423ed63044d03424222c2c092005840567015e9165e889a447d233bd808a846902f302f3816de8cfa448322d180a5406311a15085f0575015d879fe3fed423e2118808a805b842d4a2f2df54c2398a76085d202e701e250f14d3c048bf234f91a7e0dce0c754171a044a19e10c3818ea43722372d82d2869a069d0150814540a2e06eb037ac0f08d38a1e0f4a5f430e063a90dc88dcb46e721a681a740d3f0355037581abc0deb069f046802d7c117e29a503c1da71e539703c4a194419dcce8c1d9705a229c181e1114d6532069a1a37f814af340e0cf0d38103c4b4e0c0f088a6b299034d0d1bfc052c03b49485c67fc28a8a6170406080288fb433c2f9780ca20bbe067721d911d948ecb43b3348790df80dfb06ff01c001c8e0728072b01d781d9e0e5b03a5039bc1d56070620e4116e017be887a42688f5fc0984042804e7b08a8090884e64348013c0117c0a57a3ef05c229a722e3c1716078943c52f641a2d40dfe9a41078067939480d6614170a7b0428b9eccc16ca8b5423ed0cf0852e03444e528535d3348200a2a797cce87364737a1bf01bfc0df7072b039789e6cd32004ef820d8843ef65e1756532d214e019d93a220cc71da0399683b221bf01bee1d118b7d040169900130413be0a1e421497b88200ae65911b673c609833dba19ae0d2a031081e041e36078c298b03c58a6129d420a3405c9077f03b7c1e1441f247ff813a8150c0f17603ac2388479a22bcd7cc3c3da60c89460f0109d603c021dc01dfe078e076f83c281dfc0f0e059b895190b840b8e03c4a1e0a792c33bd1b948dcb469b834e81be60deb08e30cfa84a302ea85efd4af089020edf078f34b71128c0f0f431081e041e3652e1695e87a483c61341480ea0780428d52c6820021e30a59c840c07b703d790c4252d342e4d1c183d0346f10b842d4f45c74f258787a18841e3607862961a14680b924075077f146e048e307161dfc078052a321708171c4f25a30705c97d510ae628df237f81c1e0e2a038c01c901c9c072a073783aac0ed21078224081e301e3608fa447da19e1a4a28a4b052b0295c0a5804d10242233fd09200bd70345149b50f020786077f03b7c1e3cbfd30483348fd19de851a08d014a091674078854c9831ed1bac8dd7434d034dc0dc806f40358835e80df0230e23b38cfa820033d710be085c202e882e6c1764078943c5211587fd6a30e4372237390d340d3f035501ac01a7c04784f9998f183c0949691dfc0edf03c303c790a34526251872372d45fb3e129e8a48d108d0018f915148dd6453521a68364d48fc0f7c87aa61152130411360baa0236010f0b36c23ed153cd1c0452f829ac0a6c04d2024222428178c0f0643c303bf81dbe0781078f2ff4ca47c522e0f01051a08d0148bc3950400603c4a1744117c05f267d72247d16740877057f948b4447ced55187546ae8d8423ed0cf084b004dba1371122e0d0b0280239691cb686fc06fd837dc0e423eb645b3076443b321bf00e000eaf07230e1891a7c33bd0d140cfa43188c7b8200223e91ffe04580455822b87b2c05ca448322069179c0896125f0e2a073781da49ea50922793ecf829f6f42d50c7d0f0f43c521e01171705ce1e1e878943c022e3e0b9c95ddc40cb6fc67fc46810b8c0d5b434d01bc00ce88ce7465901968f31c100111f488ae045582069120c89720e232279c26443c2ca3c28a9a800551df1fe8bff3854dc00282e2387985ef215382f754724a388ffce080088fa608a011e9811823ce17cc8d5b46af21a681a7406f006e5819d10c911092128c3ed0716d3ed142a7100b91bfc06fe7d6d0a9a7fed38b69f5d059a8b4751bc1ebd067853a681bf87d6d2b9e0f0251b4459b892928d941468837c051aa36704d085210efe837f117e814d040051990be6821e02ea9e70c33bd718451a719f5061c03109469517543c3e19640a679ea751a3421e0f0fa8cfa16681e360786a31f040162d0329841bfc0711071f01c881d6442591ff6a11f1133ccae89e6f230e54c993d5037243c3d7e24078c118721b910d340dd614c98275863dc2758a3020f1e43108727e52fd45fc9e4e1e0211cc4ed6a2d908fb433c23ffc1c540eab03b483b689d1e848442f5073ec19fe868006538956917760c5b16370edf2682ca5f877f5168a7938f1fa826a37f81c540724039503a2c1d560ebf03b483b681dbc509e43b223b290ecc86fc06fd81c001bee0e77074703a5c1d5e0eb6038e01d281c8c50c7430e03bfc1e164fb70785143d01dbe51401e1f0be642fd2311d7d2a1b921e3609d603c601e180f0086380c7521b911b948dcb46e721a681a6e0d3a069f837580db00d5e06d5037ac1a7c11a00b5f045f816768b0b02c21440c1e0cd11002689436811f6867842d01441419fe85e105efa2f2c17ac0c7b42cc2121118b604490e7d908aa883419e17a5a05a02882833fd3b428c6702f08296c14d618c19ff9507a4635bcdc863da316c11f68cef433c218c419f4868a067fafc800bc2078945efb435d17ac8bbe09d205480787a3b7c1e3607861cd021e300f0098ea43722372d1b9c869a069d034fc1bac0d5e06f5834f8234016be08bf1435c0f12ce8b45df02f7d7d28fc22171e0cef433c218e016768c7b462d818c419f4868a0533833fd0bc218c10783a28ba17743b7c1e160eff03c30100511f68be7433c218e01e1ecfb70833141f59d16bd2d05df1428417be8bd602f50fc2109088cff46330163817f6bd9242d72199008bc08be05b98104112d6098a04cda30dd09d831be0cf08bbe03271cf7877f83c3d0f0c0edf0785019e1a0d2861c0833231281d5e87584759a1bf01bf6070203a481cf00e980701078593edca0fad072067fafcb47d3ece8b45df833ad0b743f0842c705aea828078083c4a2e3c3c041005198c05ea02df22dfd10b615c611f6cf5509090cc602f5033ad17bece8f45ab0a2e50b7c88df0ae30676467721990198c0ccb078d83c2c9f024fb703c0219e17e5a0cff464f141410f1818ea46e5a37391a740d3f06af034f82340117e9ff94a5f45c78789a8140dce837f01c441d640ecb04eb02f9d9fee861c1e48019d919dc866406658322c17f6865003c303c6c0f180401447db4099114c08a703b883cac1e64879a479523c9d842a18ea451381e411b9c8b8f022c034fc7583040611f48cef4787a63a90dc88dcb4373237390d340d3a034f034fc1b0e0db706af036d81a7c0b3f2804a2918148e052407d523e3d1efecfb7051383d1d08b013e2a000885f0579015d8a006117e9fc50ee747792e90e7f143b7c9ffa4a3c9fc511a003c223c1d0f128a2a05c7bf53876f93f7910be0f0f67f623cbc0fa207d203f113ccc31c01e929fca4fe4479f01f6094bebd902799cfc5879dcfc3a7f123c2a0b9441980cec86641fa287808200a23ed9f8c88a6045383cac1e5e0f3b079f03cc9842a079045f3a41987b20067643cd2199019960b8f05fda3ca90bfc0a2a848707869f7907f245c787a987d781fa194bebd9027db81fc5171e1ea21e1e8f0b252fb3ed80f009d119e670b8f1ec80789a52fafcd0854e078945c3929bd8095307e52fc12a80952e22e9f5041e20c5045cb7d6d0e27471521c590df80dfe038101d901d640ed6794f04014757a1d611d6486fc06fd837f80e7c075403b201c680e78076920a5233b97e184e8f5f4fa2f7d14e4066202d6016090ae4885b0216049ca67cca5f8372275086e545c801bee8701437e01c09e9853dd90ba43e5e083c46b4820022128e0fd161a7ac417487cbc4f58483c037f8714d03e617f686508b590eb22117a100517ce8e0b039101cc01336883604b3021e917f68cca8445103e0e41067646772f29c793a677211f68678601713d5e2d0500b9ff442eb82f94fcd22d1c29cdda044b5863dc179868d423ed127e04a109090cef429302a2914ce0530067d28b240c620c8f094584f886ada35790d340d3a06eb0372c461c18fa17cc8bfe030089b385f32180417fe27ce91a22a2a206f07c209d9031694beacc267952b3c88334e2981bfc0711071d48d385f3233bd18ac16125ce82cf21d0cbca782d103b7c1e160f1a2766929a40f024f0f42914f17870fa38990df80702075783b3c1d9cf2967aea3e5e1f43a37f80ed24ed31b9d13a0e76ac1e300a403e8c2782b3a690ffc86211e6ea152009d93bfe9dac3ce142a4013b09dfe4e839d152e741679134754b280e1f438821c450df80dfb06ff038280e120e27071781ce80e94076103b603a2c71b2ce8b4200a23ed17ce867845df02f7d17ac05ea02422227c19fe88b6173f25eec729e0b7605b98104117f6898a10bd06211e3d3e5e27463e87870fa38990df80702075783b39e7a4217c9d56cec9673d1006829013b143a22ce8c0dfd0bbe0e88a37dd0dfc86fc06ff01d5017be8bd602f5023ed0cf08e2a038c01da47d5e8484467fa22d89a508b1e0e88a37dd0df80e1f03a4b910a74f21ed81edc0f66675221a600a44fa4e1ede862105c5106b80f60ce939d070520274c13a519d2e07fe66a8ce87a74b21a61f49c3fed9a673a1e9d2286960697ce81a7418fa4e745423ed1c540eab9a530dfe031c3d6ea74301fb19cfa3f7a0c43297e1e3c862126e43e4c858582efa73cd39fc1e1729a61e164e7b0cf1062105c54a5f867fae5483b4c23ed17ce867866fc218709cb885fc05fd033f81df6067e26f0a18841ffca33f11b9a1d911d968ece437e037f80e040df703a883aac1c4c1d1105efae70847bc1dc01e340f0e9caf0b3a0bd40580a727139449ca6bfd11f9d4df41e1f3d8017bf0f5f631e810f1f9441884467e07829c8307204391239190df80dfe038003b3c1d5607661f860bdfa707938cd1dd407ae03e903ebc0fb018ea46e52372d1a6e0d3a036c036aa70f43c797cbc3e931f43a37f81d56076905efafc310ec88eca476721bf01bf60702074701d281c4c05a1269893845ff6c3c2c0f148f1e42c20f9787aea0ace0e88938511bfcfa1e1d560bdf45e58596823e222da685423ed0cf08baf02ec01fe917be8754475523aad0df80dfb06ff037dc1d5e071c03a501c440e440ecb0e88934c908f8865190b90edf078b01dc01e1737aa167405f243aa23aad0df80dfe06fb83abc1cfe38b67d87040145f3b37449bae4de126ed22a9c0aa84a071f6d0be7433c232180c880fd65f6b22cea68b41e081e1ebeb58fdf0be7433c218b018b407e9459d4119857303c680f02078603c703c380f044a5f66e38728478f414889aa0078a477f03c281e36078c0783a422849480ace26d8a14587914063e4b5f21bd11bd6869a069d01ae01b96c5360800bd750e88934c17340995e0293135f815eccd95434a015102d7c86f4437b21a680d3c06b006cd81b801bac0dab063d2161018be3ea7455d2105884f4100117cc8cef48d5a5a591bac8dd7444b81a681a6e136b436001bd01af406c4020b02568105e0ab30804840340bf4b99219f504004677b35a82356969646eb2375d112e069a069b84dad0da80daf037a035e80824095a02c204034466c165a17cc96be437a237a90dec869a069b81a780d4406bc06eb01b600dd20dab063d2161018be0b2f42cb217e9112e0b6610142309d137e96266ec61ffa0cf088ba1e64a19449a6c8dfe038c03a981d560769076d02f7d9a763eb1467fa295c123e868e058f033ad2184aa6a0a583f4a12ad308550b1ce4fe1d1e0e9602d08b5f9bb08ffb9f7310fb822e2376847dacb4879c2bcff1f2f023dd6a0412122ca22f7e11f68678467d82efc7d3e8bd60242214ba0f8c38a81d560769815325946e7505c889bb0cef459b105d878f68cf2762b41150e9508fb4765a3b3946e28dfe038103aac1c4c8d021dbe0f0f56614a5f8200a23ed1bee0e2771c70cb258e5078042e48f1e847da38a80e48072a073783a781d560ebf19be048482789c5e85731307c1e36078c07854cda8200a2f9d0dfc0711073b039e81cfe0eb222d7296f108f888f75c40933880820885b02c121830565c100517ce881b020f016090c3215ca8fe442cb8243282823f781e21166c0b0b265a213b0991c88e623f8023ed0cf08f1e43140af8957be39b41631917041bfc42c8467721c900e540e66074f03aac1d7e07690483829bc7afe46ed054f22f7d1a1c334d43288a5e877f131910d0006302646023ed1e0c84ea2090a37690d3c0d9a26472239882ec475c26481168d1e3c878443140af8957be39b41631837f885908e66074f03a981d7e0769076f0a3d18cc2090739ed0521028e07d0919f924943c04100111f48be64677a13a421141d902090afaa81bac8dd746ed23c190d340d37034f0657891a2052906bd81bd00d620d7a0367036b80df006b4263282a2996108a66034102419110e100d448b22c6d1814082e2cb111a092a74c3a427482a5821141d901847104857d542f17478f237591bae8dda434d034dc0d3c0d7b0372037781be40dae035a036681e0ca99305339311982ec12a663ae476487ff82e5d0f00c95302f30e6dc732887844545217f80a4c39281e0f4c3008a883c79824285211faf837690d3c0d9a26168780853b8bc5d14ce3c1a11cc41762610a3c191e3c8a4b23ae014847368411843c2214da164445446665048619ae09d604c792fb49832bff32ec54bf1458583c286c704c0742900fcd0854e4a6103c601e2553260b872018231f994d68dd754ea4a7d847db2ff51bfc0e2a075581da4200c38d902f8afc51c364100517ce86fe073f83ac885b2400b058322c1d70d88abf02b03eb7a5f79001c3c442a587fa81e220b340b3a255f12e1d1e14078843c60d8e01dfc0400447d233bd47dc23141cd02a64c611c41215f55042d81bac8dd746ed2657891a2069a069b81a780d6406b606bd81ba00de806b106b5835e81b5c06e1037c01ad0976885c81d6712c040ce2cb080545214a40a502f174483219601a2c044c0976a24bd1096271e11f4c95325d612e510a600a8a44e3214a13e343ffc97400671658402a290a5209a721552bc5d2ce6855a06590b968677a3ffc19b44afa05452299c137c0cfa507a2309d191c0ad7172d0be6657ba336895f423304ebd22a29817609b242fa0257d14ce0887610b0cef478d81e219702867c03ce4b7f877f03c2a5bf41e3096948df74380a1bf00e040720075988c509698c12160bb10b641bac8dd746ed21a681a6e069e06ad81ad81aec06c0037a037c81ad60d7a036201bb80df00d9a25670267d133ccb5663ae01e11098809872576909f0783c3c1909a02d6e0260813080f08c27c259103c1d0a4d1f56959e85200f010788518a03c2882428dd646eba37690d340d37034f0356c0d6406b606bb035ec0d8006c9037a037c80d620d6b06bd01b840ddc06f806cd12b381dfc4acf42e30172082ec078a43c4b2c618eb804d0259111f550a52fb2a19decb1c4299033e90c60404b8de10cef454523418741233ea11f487846571a18c896020671658402a290a5009065e3da11300bd0065804e3b1ac8497c23e919de853a05330299c120cbe9819f508fa466d10acc95f40a8a453311d98483433bd1a0c052853a708fa4677a19c595e0853a05330299e3e842f992ccc419e09c30cef431901498254c129945d53b18133f07220759074a985b2ec621e0c8a6b256ea37f80e440eb2942708fb4715039bc1d560769054f273ec1496048445452124017ac0a6a43453e9f9e6687808290014780a380efe0677a3c1d0f08878060bb1012c7d948cfa466d014c853a68a4e1515054c054d840191d9e876943b521bf01bfc0700039001bf81d640f0a03c428fb8080088fa6550af36408a204520e9530b648482099e43c9212d870ce10980f290400447d304851bac8dd7434d034dc1ab60d7b06bd1284d3a54c2d902540e188133c8f07425b0e19c0f08a5b9444b811301034890644430293a0a1c31f920bc06305e2f08fb45df8329c17be850045eb12e1839f21d010df80700071381c487d820f07432510b987d940784534c028e847bc1e114d300a3a173a40158200b009047dc1530200c8ecf43b4a3b590df80dfe03813e50837f2f92a448d28351a4c054c054d840190d300ecf43b4a3b590df80dfe03810387c0e4006fe075901c58948e859a078701e089490beb6333d3f34333d0f1b077f01e3013ac0f0a078701e089476885f1f5b10714787c74443c0528cd5ce83ec11ecd03c791e0e87894517c03083c023c790a3441be08d7074043b2041382513245f871f224d552ab25598787b283d46283d9f226e8339d0ce88c7e52c2037591bae869a069b835ec1b5e0dc606d701b8485861d2a616c826797b463c1a7e688b3a0f114851447303c6c90dc0f0e03c14a0483ee210f01674ff7691bc878c04eb124901dfc493004c78100111f48be64677a3c281e1e8520059d010f00f10c925484501518734090b60e540a64c32bc0c7a46eb2375d0dd88dda434d034dc1a74069e035081ac80d6c0d7b06d7837180dd006f406f9035e81b5c06ee036401ad01b3416be24a9926181034888624dd21130120c8528205da568109c004ae020c02568151485fa5555a2c6d16560bb717413010c19f48cba146d0400447d22f9919dec9a30483214a02b4084ae020c025680bf48b1b45db8176819f4a2ce464d0299c0c2409770338028d8a3bc23e919de847e05330271d932c8529067d2a74d733e05e804bfa283c497c100117cc8cef454525681095c041804ad017e91636b99f0309025dc19f48a364341067082002225c92e88a6604e3a12d812ec084b03c2224bd17960bce134c01e2911eeb990470fa3339c7b423e917cc8fff0483214a0110e15a064b2017e915b404bc059924038109e8c2745b585e9820022f9919de895b06058302816368bb7067d28b3914ce0976042702a29146c8b32468b06708200223e917cc853c053f125001034889704e3a12f0109c05fa459922498120c890b044382c6d18165682080088fa45f323ffc110c15a04257010600bf48b1b4485824f9124c04920599230984e3c263c08008f0f459d0a64c18f486ec469d0351810de840210dd3d8e79c30ae6078503bf891be0520203a89290922e46404b5f242281bd6916c8da5040045f32217c91ee8d2a0b5f23c790de88dea46f5a1bd90d340d37069d01a780d4406d806e5836ac0b0848fd02fd217f891cc3d9e42b423e6820022b3c79a08af3421081050435d23d090f08a7b84f13d28020022f990da806e402c2123a108280af34567817e90bfd239a7b3c856847db0be7420882acc15e68ace03c52b3c98e2507be132d21d091aa885f03c6010f01e1ec1ae03c42fb40e88c14809123234a914a11f21e15233a1b34869e06ed063ea44e81e301e1ebcce21538f3351e3c878946950ff500f10c4dd453d828ac145e07844783ae681203cc8626090aa64c1bfc106e46eb2375d21fc8bcb034d034dc176406b606bd836b81b9e06f8215221920191d010e70be8a8b3b0910660677219d990b8bf45432801988737cfb0615cc078c2445a2f9d91100f1e603a828ac145e078843c230890783c23ed1bee9c84499421bf00934b9c21dfc0be7643c301d40f10b8a61ff4241981bfc1c291fa2a1c441c740ecb1638a11f190b8867644fd1140878f272a01a54426b838b04e908a8a14808b40c2af06ff486882cd10f511bfc06fe073f83aca4334744457c4f3861e1c07820ccf22cda42f428f8854e047c602008f79f600788829511528200a2f9d748889da08330fd150cec8bf6030d01339107625ae8fdc8a26078d81001906689d7054302a1c14ee0f0a077f01e010f18051c0290814780f088f1e4783b1b0485ae22c461141021585b684220423011e185da04f60ce9480842cd10f511bfc06fe073f83ac80f00878c077f03c281e1c078223f8920600a380521028f01e111e3c8f0760df0592480d2428403c42fb00787c217c0a380521028f01e111e3c8f0760df101a422fc07885ff98f0f8677a408085fa8cbb19f5078c078503bf81e1c078203c031fc40a420f1e60df076402340051c028f01e111e0ec6d16034908a010be078863f78f0f8845387c86950148478f42ce9ff9d16c10b3446d3442f83bf80f180f0a23f222a181e371f361e371f6e09d82be255ef916f81bfc414a439201da63e141e018f9ac1720787a2ce882ec1e2211f48cef4545214c40a640906467d22eddad743c380f04078063dda2a1c2d7cc172037a23c3d0d340b3a8b8704c1053588c5c198e0cca02688ed01d10d1e2d0a800a76053d814680a300a2a0517105c81e3c87844783a3c3d0c50429c23242fd99167410ba06ff018f90ed20dd646eba1a681a6e0d7b06bd0a64c8ce64793026721c811c8c86fc038003abc0ecc414a5c398cee820021005095004b204d9a10410824042037b708fa4677a27588e3a0f1e60b903c3d8eae8b3a03c4305087d5441215cd0237591bae8dda485b0a64c0d340d37034f037780de80df20358835e80df00d9a23ae11d90151492a60533033e9120c8bb704439178848b423e90a740528029482419319829d35dc6bc7b829802a290a5005291d8abc7b847d23c3d16740788431f305081bac8dd74376237690d340d37069d01a7857c486281cda0af7c58c60d5b06bb01b001af406c406ab836681bfc42c8474f03a981d7e0769076f01240120cc72d6397a29bc8e408a4b82310f0642981477820021e1113bc0536208c2292c8e4046610783a22ac08f089ee421142db826f01340532691ca08008be64677b06f822fc387c0787a2ce80f10a314031f2f67c7d5442e4208d106c019ce86746039037591bae86ec434d034dc1a7406b606bb035ec1b8c06f406b5835e81b5c06e12161813408de00cfa54ca249001a2c0c0a025f10b38858874a619de8d0603234290866b8b18c8590862805378f5fc8b7c1da145efaf5ed82948cee4663019880b583cf44757a1d610df80dfb039001cf80e78099e42c1213082b94275a35e5079c5f34100111f4c6c1023d223cd119408c7040d222a8120c8d5b434d01bc019ce8674465b20d786ad234fc1bce0ce7626606748200223e98d6884500228812040f38079e7201078c078dc6b082002212c4bfc3c388c768542053b029ec0f00851a0515028b81e14067843c103c790f088f07525210a708c808b0b1ea1842280c7c8f0f46eb21bb10c503f665f5b01a681a740dfe06bd8355c1c540e6f074f03a981d7e0769076f1192109bc466142a30a64c8ce6467a46578332c198e078a467fab1c80d00bc5e8294876443b321bf00e000e5e0723466c820021005096c098704e3a1041112ee7660800840142892133908c404a802590e3f12b40841044154229847db195c82308536053701211728c8bda5dda0332e0a542f9d0cf086380545814b014ae3eb1467fa2f6c33c88cc7034921d9918dc8618577b39a00783229ac8b7c411860a5233b90a58faae0f108b3a1e950f0f87afa2ce83d8c1e081e14078062df8929021140400447d317001e1e8b3a03c43183c1e3c8d2a08d7059247b3e42e40ec8104dc4628063e423d223cd1e0cb9a003c22206919ce8dd646eba1188098208c6065781a681a6e44cb4483235d81af40a4b024322fe847d22f9919ae45c3434d0356c0d6c0daf037a05af80c7cc14206eba1bb11bb48d37069d01a780c500d7a0367036b80df00d5706cd011e911e6bd7303c53172c7d6c45da5cd02a64c8bc4090651632231c118c09270495014a4459c8b324613097f847d211f8121c04860487822a883ca12932b4108fa45f32e6d08590c5ca42480292c120ca993022b01218121e08aa058dade804d9d0b3d2e2c23e9736842c8608c2124014be1389120d0dd614c98c7a827645be9e81424382a23ace83b221d990df8070007578391a120c23ed14ac0a9e4537829ac090884f0045f09fe83c103c2a2d543ac81d96e36a0802841a849d0efe8b4f051a08d70478a2b0a15000a8445970f0145a046ff01bfa2afc39bc1d5610fe42f8a23ed0cf0be8f488d21a44e814146814540a2e078d83c380f180f1e43c223c1d85e445840787b01d40f10b8a61ff4241981bfc0ecb8acb3eb621812fca538a03ff3031402c1d160cb9a046ff01e211556056614c983aac21fcc3d402f8a2ec818fc90b605e5837591bae869a069b836bc1b5c0b1b44430221dc99c33b90cec8650064f17fa878d81e322af4fad9f4dc1e01899a885f0787113d08a8e0f1e469502758837c117e0787b15291bfc0e7f075911371721cc2d902b08b079c6c90f5089ba1e260800c5342299229e82d7cc2f206f5237ad1a6e0d3a035f01a701034917e0423010841e1ec30244e3b9a082748b18e291d14952340849e049d8356d1abe90a1434d034fc08620dd606f71134c787d0bc88a3a430215f123c3d1bfc40751ff407889cd03145d1bfc3f290787a2cdcc70410011c540eab03b48e36421fcbfe821ea017c58152078945d90a64c26d68bcb03c5231f9108c042202108211c1bac8dd7437621a681a6e0d3a06dd88b390df00d5705b7214a41a1485a408f1040042088219c10cc0827020903c3d7fe6078844eb113711bfc38d921ea01e2589ba0f1e5f8d81e29216c299308d00f93a0cec34aa013c10050dfc0722073f83ac879b00410616c9052026750bc88604bf294274837f887a8429a13ad131e196c86da14d60512454f2440472f4100517cc8cef62119120908220f0e078f234a82c9241be208a046b81e0c87895c6ca37f80dfc073002083128523408d5b46af2357d0d340d3a069f837581bb606f006e5837b80ce89f2d067d28c2022e2326a17ccc085023d223cd1e0e88aa0231112451ab6869a06eb0376c0de006744f96845c4954c23e911f6bd73048321e29092008c703c2229ac1316051246670e6802d4c3b3909090f0e89010d2a1e3d040045f3233bd1e3c8d2a0b24906f81e0c881a4210046b888d291a046ada35791abe869a069d034fc1bac06f006e5837b8f9941005810a047a4479a3c1d08a804620465823181194078a43c227a0c14d60410447d2e680096404c12223a1b911b96869a069d01bc01abc06744673a241919160caf022b014492c341e2617cc8be7621981e2571b28dfe039101cc01d64099b428930b6418540caf0787a8b5519cec1ae02ff04b102fd42f99885c8d5a48d5034fe0d6c23e917cc847a4479a1158118c090646ada1a6825c0119d0bf50f0e21fb229f823408d5b46afa1a681a7e06aa06c3837581bdc440f085330f511bfc42f2073f90f1d7d6ce2a617ce90a661ea237f81d640ecb0833033b90cec8c8b21fc03c1d87560c9e032801e252ff40bfb445781e110cc808f24233078a8457025684f9d0df885e443d3613190bcc2d7c43d84355235591aae869a069b834e81ab606c0036201bb087b690a661ea237f81d640ecb0833033b91916052645d539a02181103a0787c11e911e6845821c007899ff417628783b0eac0f12c0b821e310f1d7d6c3ff31f8d81e29824017620c7d41cf1e1f04004201022bc08f4c1010355235591aae869a069b834e81ab606b606bd81b000d8c06f406f901ac40d9806ec027710eb073404302207d8f0fa1cf43a69c6ca19441bfc0eb20765906f847d22f99115e43880483229981514c1ac0c7908fa61c001e25817008af023d21aa91aac8d57434d034dc1a740d5b035b035ec0de80df2035881b300dd843850483233bd0a500441821308fa446381250458cc1a80c7938d946ff3d6c8200223e917cec28e20a990d6d835e19ed2126a1e2911e6c3600783b0c5086c4882e0455022bc3866090643c4a231c71b2865103c2237f821f68bf672b904006181881a9fa9903e008b019b120efbd99820022f991e0cc33242788fd4c85e007844535903e0868e08f34d7401ab11034869e06b9826590994895771150400423110d01109640d94265222accef410017122081a43c4a1a6571b2869a06ff01ae01cae073002652277c096c287a08008f07619221008822e07895c6ca19441bfc0eb20765833b9710242141e1f4318434ca1a680d54047a422a018f181ce299343c4a2ef80ca2f31a0800881a618a10348479c10011196084b0465103650f1484ca43c2235cd1996069e0356011e908ac07895c6ca194519ed039e0efc23ed7d6c3cd47d370650064f3c99847d233bd151490200527033e9120c8bcf74e9063151a304ec1ee7407d0de907014e159b589d14100ea123d098cf1741bc11bce869a069f81b181ab442d84abb06300527a8d7a090a2cd846280dd651d3219d10d3509fa394c8cb770db040044139bdb94ce8be784f38478834e2435e113c37590dd8869a069d01b901ae466960cc8fb960800842104238b329e5abcc4867fa18c52adc23ed0908890a1ddfbc7c820904d8820023ffc2c92c2b3215b06f6d08420846042384038138e8b32453305e982002105008242c6e19de8682178ba907495341bf91bfc3e8f488d214e0e84c33bd0de83727808738d946ff01bf9ca442f991a14404342fa015680c0cc289426a0b1b86fba1bf90e0286fc06ff01c080ec8076907598419819dcb8730ced09af605d895f86eb21bb10d340d3a034cc13b853b028ac0a3204e14b33097fa038908a10ce891a04918846748fec32d8196683d208028be744b3012c9ff3c100117cc91ab46eb2375d0d340d37036a01b901af4058412a2a2b3e13550015238c211c0bf4bd9e441381048805508510a8509721b2c86cc434d034e80d320d5b06abbd99859b89292111c37f80dfc07220759424185f3a19e10cec8cee46870e1cc19fec24c7d3308360a01410182170be745fb03068131c266e7da82a7a738c8d73434f01ab1eccc2cdc494908fe133cbda3133f040045f3215f115f4c1cf4567820be0815084d22fc8431069b21a711a7c8d37069d034fe10f41bf80e440eb2132c2e19d1a7c29acb584108040d445fa042d07e8677c18f9224663de7fd4407a83def4aa08028429021505128214841086a581b601b540dce02c2023e917cc8b371e8841fe829108f684ebc1ed8200223e917cc8b371e88102fd0d340d4a036a036bc0dc8058402fd2f4895b788acf024b015f111348da6421218fa82fd2f4895b78849611350699469f21a681a7e06f006e7019d146104a6683dd071a116c247e10b4263a211471961a5506ea17cc8b3712520f4980af8bcb349ad057c5e8124d685f3233bd18be09b3495303028a7e423e90d328d36434d034dc0d4c06b8035401329132c909504b7012e011acac47023f08b2820022f99166e24a420b40f49079c015f2117e0ac60b630b3720d925538677a19d119ceb880464736f9859ba558a0dc02f991a7c926b32df0b372045a47185f321a650d3406f0033a2180891242b3c39c015f2166d009e828f059a161703da1bce458e83508c5f0284225dc2fd423e917cc8cef4342026ac138c8cfa4856a12581a34861212ff0400447d304857d540dd646eba1bb10d340d37069d0356c1b5c06dc03770355c82fe1bdb420902098082804784232024190bb4383f458da16a50a540a4e062f064c8200223e9084404210423811e108ac090645e70b3282a204681305104860b38f93222fc8b3721150b3731df06d046d321a680d3c0d5b0356402f8cf53ac4859b8929205ec2f9922ac99ed069d035780dd811a00479a11e97ae68699469f21a681a7e06b806e701329132c84b8459505440b5f21bd11bd6869a069d01aa80d70069c7d0d06280290867682170b06a07aa29f8093c3c843369063213670b360845018f91bac86ec434d034e81ab60d5706b904681f434100119de8b36118a018f93b203d9f033a2375d0dd891a0069b834e81b5c06e106ab811e91154082a041782c6d0d04f926166c18fa1bac86ec434d034e81ab60d57805f0b366dbb411645eb052157c108af82230744484a05f2845784b548203041a821c91a042549c33823d21aa90d34e25e33da19b1258b0916454522ed88a642f990ce88648096385fa82fd21b911b96869a069d01aa81abc4b16166e3ace81db0ecb7db108ae04ab22b782ce3e708200223e933da08f3423d21190105c08aa7ea90400459b8e3e849481e6715f50b3771f508fa6069011e911e68456206c8e25d2142869a024a01ae01b2c0dd60a508a8a8200223e9109608c6026522419314c1ae208008be6435521ab10d34069e034c81b901ae6081a44cb213290954e22a0dfc0722075908d3d20cc3da3133d06aa03683d14859b815a02be410011364882b135f0400447d215102d7c86f446f5a37b90d340d3a069f81aa80d380d5f023d30234479c23ed0cf085ce425d0400447d302540ce886f046f3a4b550d340d3f0457811580d320d5b06ad02069120c91a02ec70400447d2192023fa926b0963a467424c488af022b1242a04302cde002c2cdc159c94767ae623ce166e8c5219dec0711fa9819d13c820c8f067d28b891bd68dee434d034e81a7e06aa034e0357deccc2c2c0b380edf7c992a9f0ce906f046f3a752d0d340d3f049d81a641ab48bee19de9f520f9aa23e919de86f04378a1bc91bce869a069b834e81a7e0d5b036001b180df006cc06ad0468080960cfa4299032cc15148a4e04832231c08f0ba290a1508fa46478293c0c600d0a45dba7578234815b02dc433bd0de8114c554b08b7022d0d7a90df80e73039f361385f321a651a7c869a069f81ae01b9c099642652255d1c1cc04a013c4681c49423ed0cf08e2a0755841e1175c0baf0bdd2314800b0c8e0294a2eb973a1005508dc08da0208273c009088e27438a21bf01bf60e1f038701cf06c1e11f20cf088f74b33a387d0e2285ea037e037f819fe8e277271040145f3a2c1d717c2c1a1e35000a0b9006744647019214ca423ed0cf0bff645d702ebc7ff23fd145ef21531ff4c1538152e3fe90bdd3ff3454b8ff5883c42f9d7fa8bfe642a60312c189ee29e128c052011ef362a0c7d0dfe7fd13e9c1d5707697faf3a0b08213f125f68040191d9e8769437e037f80e7c0eb27d7b0581439f239fd0df80dfe076784019f57c389d7e6038aa7da0ff061abcbfbc216d08fb433c22eb8175e07b403fc03fcc1fb48bdf459d01d511d5686fc06ff037dc1d5efef67e683eaf5c53037f81cfefb0222d88c3a08028be7470f81c800e7c0764047ba11f10cec883b020f013390b04861a028702dec0ae4898e473da1c0871fc100511f6841046fba1bf90e02a5c55eba81bf01bfc0702070b8387c0ec807690759823dd08f88cee4230ae1cc79460907589504015fb78fdf0082099ca445b812c81c3e87104389238990df80dfb038001c081d5e0e5b072303b3833b471721bee86fe5eba81bf01bfc0e1f074d81d9008f88cee422d032781794fac61cac8e57439621bf01bfc0700070f838a81bfee6b217ce8eb20765896f171020cca0ce58cee9e4faaf7c73683cff1631837f811ee847c474f03a981d5697c23866241a0dc88dcb46e721a681a740d3f0355035781a7cf66611f68678467d8178473842f7e08028be74388838f80e440eb207658e9114afc88f745fda33b909d80c1a0267221680a1c263a153610064767a1da50df80dfe039f3e9a85f3a19e1193e064e2fed0e7f71530bbe055d817c9160e96ab1d570be747578b67c867cf2411bfc0769076d0fc21f4fc23ed38a038a946ff038a81d5605f142f502f59e5442ce8714c3eaf5f68037f81cfefaf60cf08cee433b21938b47c23ed0cf085ea05eb033fd0908864e45e10be7433c2fbc419dc8676464f8193817f697fa0757a1d610df80dfb03aa03b1c46dc2f7e17ce8764476521bf01bf60e8e075781d280b420bfb464f815882d7437dd0dfc870152fe21bf01bfc070203b201da41d66f29a19febed415c58bfb85df0ecc5e7a42ef8157616ba0cf08d2e06958cff9f5b21bf926508dfe071501da471f043fa19de8dd6437621a681a7406f4037935f5855d8723d2bb428f9cd642f9d7d6c299d0200a2f9d160e8b0642af02af871c22fee7d2e1006716c8b3a037f237f9f57c23ed1c54f37e1c540eab03b48f32887f41940bfd475e06d7c2ec85efc1885b9bc23e91bd48dee469b834fc0db00d5f18e08906833c23aac0ed273161bfc0e7f1e6c1d2a83310bfb85db8d0a8439821dc20841a683754316c63dcf5d4e88c97144bc2e6b2198c33fe7454446a128c1c1a71a107544755a1bf01bfc0e270388bd9a9c3e013297cea265a1bee86fe4380a1bf01bfc070203b201da41d66388112e2a33b9793a3ca37b1704004479a11e91096082e1035040045f32f9a10aa007d11b940afa84a30e6d5e4fc1e05f2ac130414d60a9e439b239bd0df80dfe075781c8883cc389d1c548716437e037f80e040764075903b59e7a43ffc7c980f3703eb02759ea1c387c0e2cf66a14fe16862d7d098f07853e478b90100687ff82d285ddc3bf87b36885f07858f77909d20a9a054d82a581e1c39a0484503bfc1e34078e078b01dc00f0418e014c9842d80f00995e1efb8f8992d7c86f446f521a681a6e06d006eb01b61ee9c929018fc8dd646eba1a681a6e0d7606bd81b181b660dbb0374037780d620d6b06bd036b80dc206f81eff8f71817cc8b3e1f0422ab87bf085fa429d0299c4934bc5e08008af344238f67908240827058da4034483a568208008a76053d8f7e015e6884712023d9e9ef20400831c034a87b900c7e46eb2375d0d340d37036a0373c49fa07895238a2e98145e0a2b0783a1e117ade407a155c0aaf0d2baf67909780421138f0eff078d01e380ee00f0e03c10f4b90a423da103c022519ed54100117cca49b02fd22b3c15e68c7a455782c387b3c842179a124a442a03d3e82ab0100117cc8cef44eb018c84948063e4579a37591bae8847056781a681a6e3d9e51db8356c0d640d760372037781be40d7a02090209c0bf4900d49e1069805d58f27d57be39b4163183c59ea0c100574582f9e22fc89d621150c5e6db904004435a6f6040d42759eb0c2e99e67c23cd7b2c11ea0982e542080088fa4455822b892142efc0c9c16c61d64106679213c9f56318e6d1ea1423ed1c5407240395039bc1d3c0ea6075583afc7af6bd7e0242229bd1d7423ed120e0a5a6e4b06785cfd22f7d19f605381e120bca837f25c81e9b4100111f488cb2469123210350dfe074582cedc6cc3ac81d961066033b233b979200c9f032701e292ff404660f09040045f3242287aa096be437a237ad0d340d3a03680372c15f4857c455702abc0bf48ad61035040045f32929015f4857c455702abc10348ad602fd21b910d340dd62d2f24a479f52bdf06ff03a781d56f4f679e42f9a080288fb4e888f3fc65a408f752ee38e386fba1c050df8070203b203acde7a41d901d66f37a13ac951a11f6867845df3c9782be22b3d2a9c1a681bac46ae21141c657a05108a08bf3d0285f32f44079fc869a035501b407a28917e469b234f91a6e0d3f036c03739e7dc100108f48afa44179d8685f32f42d0d340dd603783912834c845f87a0486d246d3234e80d3c06ec06f33913820022be9498615f21756ae6e17cc8daf03720f3402fd4100117cc8afa42be22ab8155ef38a0ba41066794b06d04369236990d340d3a034f01b900de806ec06f30339d79c68cef432c0955463bce44c2fd415a1e704cb49c2342b3c81eca66024244199e53ccb49c1c417a80a700cc60d251d780d8d0be75c872313c18362c1e1bfc111a44838f0c9d1542b3c597ce68c23e41489c67ccb49b1d41a680de85afa71f017c60ca20bbe045d043d50ac44be217cc8dd65e5f914e851d828fc7bf410011bac86ec434d034e80d320d720265226590974654e18be04aa223f04004372237390d340d3f035c01b401a7c04ca42be298d0cf2ce8a8242419d9794633ba0cecbc9d19dd0be7433c233180cc8e1be0dfc1d1157c50be7433c2327c0c9c0bfb43310cff85efa2f580bd40484467fa73ec0c9c44fe17ce8eb20765819d919dc866420cf0dd6437621a681a7406e406b9314d847d21b911b96869a069d036581abc11a028a33c7578472f175d67018f91bb4869e06cd1bdc847da1e301e140f1b0787a3b7c1dfc09d61e1921668167407885e1ba18c078c82bdf03143c5b852f831ed1bac8dda434d01a781ab60d9a0294929e854f2292c14b4091e033c2b18c57c48dfe070b01c900e540eab03b48134463040bdf433b2347c0ec88766582e01bf00e000f06475783918469e899e463dae19c1bac8dda43c221a680d3c053025410cef467d21bd10d340dd6784f08fb4e280e2a51bfc0e6f075303aac21fc85f1448f017a9b92c16681674299318f70a5a153d0be74677a19e17690859a03c603c281e36078103c303c3d1dbe0efe1dfd214f857be2c6315f12eed00c500dfe033b233b91d4c07691ca32322c19fe8bda43400326c193c064e0332033e91e0e878945fda1bd108b03a4a1d5f0cef5dfb0b5a577e219e219de8678430e0efc019f4868076790400447d219e10de88dea46f5a37b90d340d37069d034fc0d540d6e06c70372c1abe198108d0024197680abdf16318af8977680a5f06ff019d919dc8e6b075301da4728c8caf067fa2f69193c064e066583c1d0f1287844539a1160118e04de04772285d108c707e1bac31ee19de867a067b033dc0d140cf21da18ed210b340f0e076fbbad83b221d990df807000757bb1c8cc0ae90037243c3d1dfc3b41033c2ee3076788bc602970ee20153c88fa43140edd10a020a6b12b6a45441e0c8dfe031f2764053a68ea6075589d211bac890642d901a681b5e0dde06f90e67c330419e10c383b3b1dba8cff85f3a1cd91cdc8e6f473921bf01bf60dfe038101d441d5e076c0765896f11d5c2c8c05efa2fed0cc82f6a76c82bdf16318e9185716067646772e911195e0c9e06ff03c1d1d4c0eab1ca322f2c0a4ce96a4adaabdf1631837f81d4c0eab13a42332c0cec876443b321bf00e000eaf07233b1a847d21b911b948dcb434d034dc1a740d9606eb01af81abc0a8a4a150c7b9d15237f81cfe0f0e1c548f0f87870ecdd14be067855ef82a790a5c0cff4767ae6c83b4cecc0766a2a7a764e2be3745508fb433c214b8123c58f221a217ca0cf08736473921bf00e040ecf0757033fd178c17ca0b343b1743b223b2d0ecc86fc06ff01c001bee0eaf07378391820cc3a4651a7ae19c4cf43b7c0f0cec2611f48cef427504179216c29d346eb224191a2c069a046381130c61419e1131e2bdf1d22237f81cd60ea603b483b68728c8cff45e5814b8153c8efe1d688ebc50f588a6b07ab22f6909d40ccb0bd339ae9d660eb3817b485b21d75a1a69d62c100111f48be6434c8356c1b5e0dde06f9045f8120c8d1a46578198119d6861103270eb51171e193802be220691b4c88c631f50f9745358e67c7bbc140414e684de75810a860ec811a0830e063a90cec8dca4657834dc1be6346a1bac7d6a1b9c997f469f834f88bf42f690b64040045f32eaa5128e04a404a5876950d340d8706eb0eabc19dca2f0430e0316c63bc322c193c064e07aba1ec908b027ca753e8a8608d02356d1abc869a069d037581b9618ea0c7d0be65d47a45f90d328d36469f21a681a6e0d3f06eb037cc1b9c0d1a4c75032e8330631de74e88caf033b227580c38108a031f237591bae86ec46ed21a681a6e0d3a034f0356c0d6406b606bb036780da80daf06f90373c1aae0d9a026839f8868d2e9c5255437ca080088fa468d237cd0df48df6469b834e81a7e0d36035701b041b1e0d6704832231c125e8a1744772e54d109404ee4457081a85f3a3c3d0c50274846772199019160c9e032702fed1a348f0743c4a3abd1be48458037e01a680e400d87394907645321ba3d839139a5822c0b4f88d02356d0d340dd603190c7b8200a2f9d0cf0876443b321bf00e000734075783b3c1c8c0cff44cf2267d0a5c0a9e4539a1308130ce18e3a1619e209e413ba1ab68d5e434d034e80d70069c06e5b9c6847da18e01c54072a075f812110c6c0a6f139d0764476721bf00e040df7071383899314423e9149c090642f40a36173568cba73b107014b438bfb847d22f99196623a64338a172051d209064527013b81934b9324e80217d0119425fa728c8a6f3b4308fa4485024190bd028d84657832e84b7a85fe1cf424680118e39d80497a6b89112c25fa0cf087a25c8c83d1973ba8eaf475921bf01bfc076403b4b9b685f3a2fed20cc0986577f04111035040048d00231c1514892f444b02069722c895e04570279811dc8867020a02b6c0c0c8596462f058485f32e1f00994b9c14707049a17b5040042652595dc4c419e11c54871646ff01c0821f68ed662690cbb58e5313419d70dfe728d0e27471521bf01bfce69e1674e33e20ea121220bc92d6733539a408f90be64372017e91974b38a0e40076407592b92943a88fb847da8db4116c121209d83c1a17cc85e8146c211300c222cca08008be6425202528ebfcae6c723823de14ce39914ab305e6032e28d48200a23ed17ce8678446f0b3c85ce816675cad023dd19fe8e1f438821c450df80dfb06ff037dc0e120719072b039781d1c0e9703ad039bc1d5639465cada168017be8907029b02dfd16fc8686068781a20153c8ccf0665810b017f6b65942082227915f6057e027201839143c896a13bf0ccb4afd164b728d0678573a096506e748cff4388a2efd2ae414c8285437f80dfc744614d6287a11f68bbf05efa2f58090888b61962adc18388839fdc6f423ed0cf08e2a075581da40908967517bf0e1f438821bf01bf60e8e03a5016842d8423ed2cce90fe45eb02f182424bc6c59942f9919660532028521b190d340dd60378031f90c0419c611f6901e46ff038a82d348be7470fa38990df80702075783b392b4423ed08d8113e4adb0c5f04ad81498a82c1ad80d8c097e0a110be6433a2180863bc2d7916ec23da08028be7437f01c881cfe0eb205fda722518960b06456f830d80820883e099d0f1f5c7e2e3e90a84e2ea11de854111e51cdf1aaf051a71c108fb5c4d8678837e0397828942f9d716c870152e2a1c0819947052080288fb52f0896f14b8a0dfe047ba11f11c5408b6022e0121111ae104215be1042257e24b825cb38b6023e223dd116cd8a6710233ba11f68678471503aac0ed210fe42f8a2efc0bc0e266716c08fb4e2d871407152847c447ba37f81c540eab087f217c51234049a09090cef4679018c4397418f20adc0ade05fda1584208415102d7c86f4495523049c558401847da1cf91cfe86fc06ff0389c1d5610fe42f8a1788b11c21c810ec10421d640ecb71130bfb447da19e11d5e8eb2437e037f80ea80e2a03b4843f90be285e202f0843fc242425c840d410010d32081a4457812a515bc5ad8ccec100108b0047a515ba1aa912ac4576103484ba0bf50be75c40896f119dc8b064583a18640c182fee339a2f9e17cc8ce7433a21968b3b41001086008661035040046e7267a51a7e043004331a6285f3a19e119940cc705fda326c67fc450d2b2ce1a40f4c85c61fbf0b8702e40f4e8200a2f9d0988098713808bfb85f3a12c812cccbda11f6a371088d237f80dfc0711023e223dd4704384454bfae14939a88d7211f6867842422389d0e2886fc06fd81d500ea405f145bd01a385ed4d8e8333ce102153c9c9e3b230f0f42ce07889c1c0f1e847d237591bae869a069b8356c0d625a3a1a5436ff42d10e0a470608f5b07d3ae0a87d5c1e046e72b82c04eb381d83ed22e287ddc2e29b9cc23ed4b28373a470fa1c450df80dfe071383a2c1d56111a5b9d8484847dadde4702404844713a38a90df80dfe070f81bf86e7472860920236d46ff039981d160eab03b4844696f2c3360452582a2c6e7637611bb18dfb13b428a56052d81a2853308bb21bfc83f296fec3e1a171407ec43e2218f919de8dd646eba1a681a6e06f4037c033e90c60bc2611f48cef5bdea2e281de60f3603f6218c818fc8dd646eba1bb10d340d37069d0356c1aec06f406b5835e81b5c09064443826c9136684d05be4029790f88868005df8256c19f48bdf453382f2d552c100117cc84f11b87add2117640c0a058da106015d6115612bf0400447d22f990f300eef07e521f990c640c7e46eb2375d0d340d3706ad835d80de80d7a0367036b8120c888704d9226cd09a0b79f5b87a2ec8163684180605855c8677a29790d000bbf067d22f7d14ce0cb205e5a8d48200a2f9d0cf08bbe1b878d4085280a99845efa23dd14b60d0e05eb0387d0e208712437e037ec0e000e8e075781c700e940e4602d0816b9666a841e02b12391847da29ec145e0a2b066f8dd7c0908a36d46ff03a2c1d56111a5bb322ef86e1e0bdf47c322f5817141f126e7637611bab21fa917143fae0fd08b8a1fd50e27471521bf01bfc0e1f023e222e808b810291efd0cef433c28db566c08dfe074583aac0ed2111a5b9d8dd2117140f865ba20fca8677a19e10f8887ec5b87a14b00c640bb2067fa31f90d140dd64a800dd785eb23b0882a0401878d8dc35b98c100117cc855002a881f440fc0aa9e08008be65b91adc990aa0055103e881f8015e689d649490d1619f50f0a6e4933ea153d09d66e010fa703f401f680f30371c07c322759860c23ed1174047c470fa1c450df80dfe071383a2c223484845b87a2ef964c4a6610a58a5020a800f0a0787a100117cc8cef5b80215400aa207e00579a1b4127961b4a1dfc95621dfc0f1b1b3781e0413acdbe2119e5ae219644b6208008be64677a3c286db630291b6fa15400aa207e003ed23ee91f768af34e6001b411b4c8c7e434d01a780de80de6033a2339d0d02748a6068878c12c22585831829948200a19e159e42e741b5c044693d060dfe0388811f111ee88de0237097d108208e27445b81bf00ea805f242f8a2ec80bd40cff4340017840f182c9703c30dae41f0c87ca47e5a19296b6c727d2a341001080288fb45f32d9cd0df80e1f039003a1c1d360754023e223dd08a808da046f011b8090887144715238ad1bf60dfe038001cf00e9806fe074783a18082085a0045b820dc083c083b1b4721540154c07da47dd21f05171ca9166cecad3f0e4f82f9d1f0c87ca47e5a1928462806714657832cc196c367a48a782fed0ae232c10c6022f6c2df433bd6be68fca434023b892ac03e190fd0c30611f68e27038c8d96424241500145e0a2b03c083c2808008be65b31215400aa207da47dd22e38e45c23ed6c8c8dfe0715038d80908b659181489560787c100517ce88da05eb023dd51868e1f437e039dc1d1c0e9707630168016fc86191b24210b02b8c12712146ce02080286fe0388811f111eeb63b5814a11b811bc0410445b8f7e92ac299c877f03c6db1bca6796b1cd81422348dfe037f038681c3c0711073b039e81cfe047c447bad8a5b0f42e1ce604100511f6845c11b6810410908885b0713a16050df80b5a45e70401447dad8516c1e04104230a235c0908913844fb9d2a9b078100517ce8410442db01e8200a206c083c1c8902c0a15c911b408de12fa27cf8e3c4100511f6859a059d0cf9008f888f742310d7c511b4046e0242238a91bfc06fe136c8410867d232cc338c19e1179473de6a42b57b5ad68d748469435d50ebb35e9946508fb8200a23ed0cf0b5bb424c8235c5208a940454f2343c0e6c8e6e437e037ec1bee0e0e038601041469c083b137708fb4236029ac94e42a2c14ac0401447dad6fc6b76849a046b8d6c10df80df707138104110761d2a46ff039bc1d3c0eab4bb908fb4236013043a7a1212080288fb42422389d0e2886fc06fd8385c0e1c0461440d8472874d81d519bcc18c06854100508b83598446b8d40908208b5a06fba37e90e0286fc06fd81c080e40073e039e03acc17cead6e05fda15c96aa4100511f684844713a1c511c548e2b438b21bf01bf60dfe038001c080e40073603aa01c380e520752037f040a41c940ed602082a35810ac357c08b00a9e9ab50678847da19e16ad0b51319b0012111c4e8714438b21bf01bf60702039b01d500ea40ed6054f214e067d4731611f68be7433c218e06a88849a024c812606a9ab51705efa1d511d5486fc06fd837dc1c8e072803af01cc839a804d102732297909d08618067d863685f3a19e10c700a9e548221cd919f606fc0723a31c8200a23ed0c7004844713a1c511c5686fc06fd81c000e400736074d81d500e14070e0394839a80ea40ebe0725013446a4c0a9e4535814e008e4885614c92b5b831b419e11516334d182e25ab85efc45440f0c07811a1522a2c69fe0f0a078f234a80f18d1aa6860b34d4e6a2409074dc19e11174350b51b6ad4091bfc068807330a5e847da12111c4e8714437e037ec0e62075403a93450847da12684ab88db611f68a56052d8d2a508b834e01a7a8121146da8dfe5331040145f3a389d1c548e2b437e037f80e00073e03a481d800dfc0e8f0759010410b42085b197d016090b5c8c0f19570401447da19e117b60b5a1a61812111c4e8714471521c590df80dfb06ff01c080e7c0ebe076381db80dfc1029076b0104119fe885b1a57016090d24913b0cd5040145f3a11b011ae236d4208237f81bee8dfa475f83b783b4286fc06fd81cf81d8e34ae0349219a90c32113b0b050be7431c031b922760c2f0b050401447da2f9d0c70348c59a6a3a6d0e9c8e9e474fa1bf01bf60dfe03800389c1c8e0e77073f038680e100e4f075d8121109a4046151a70235c1076041e68e70401447da2f9d0c70346f424d0235c53308bdf46ff01d511d5486fe073d039fc0df80dfb02082391c0e4c075c041b820ec083c04d204dd218d117ec0c0e668b08fb42422389d0df80e17533f08fb433c2d12c09088e27438a238a90df80dfb06ff01cc41d36075403a90d1400f12b01219a682f7d17b4868a067d82979203c33720e5d063e833c222e814bc8cfb05df97eb847da126811ae344151b6a22e81bfc0e6607558731052f4d0e139a8852c06fba1bf90df80dfe074d8cd354cc4100568600bdf43aa23aad0df80dfe06fbb41e833c21a20669a8a5e43a821c08733c100511f6b41d054f21cd91cde86fc06ff037dc1c4e0484446b89ab8208423ed0cf08a5f024c812111c4e8714471521c590df80dfb06ff01c081c2e0e9b03aa039a80ea40ed619f502f7d1764078c07850cfa5177e08ba067fa58880d140f1e46950c32d67f485295e2f0788578ba18c018fc8dd646eba1a681a6e06c0036301be01a148cdf064783368437c3dfa4bc419e20cf08bca467d829cd203ca67e11f68e1f438821c450e2486fc06fd837f80e000df703848389c0e320e470394039581cbc0e8e074b83abc0ebc0ec6076783b6c1c1c0726072d81cc80e94074e03ad039bc1d560e4603a001211677c078166ff040145f3a19e111b40bd605eface2566c08bbf0e68033fd4b30b39e4e578104108b8056019d302fed4794915b02242ce91181e267e2276056e0b050be745fda8f29096809b60627860e8200a2f9d09a4089e440d89a3115bc088e03330333816fc8bfb427802d5816ae05aa02c121824181c09ff04dd0a5e833c216805186b34d05e522df9153c8cfb02b7014d8334c168413ac336366f10a6f11d702a79669a2f7e0f0c3370054f214d80f183358478f228ac3c242a2c669a0bdf54cc22f5c0a5809df0e5681e3066b08f1e4517828ac7bf41e1866c08f0a66bd290445dfa940852582a2c0f18335842a10cd3078f4cbd514960a8b078503c791a54334c19a68a6610d00052c65b725d10cf1067859988ccd419fea998434502ec99a2415c82c141e2117ceaf174318031f91bac8dd7434d034dc0df00d0a4645883d10b608c1e5b3f0678468701a205afc4dc06ed4100517ce8678445d0117013be0410446b8cc2414bc8cfb0340034380d101cad05efa16b9179623ae055f82fed183c331819868cc403f6433bd6624a3b7067d214c814ce3dca1f2c85301eed330d07cb232dd741433bd476e0cfa517928d48200a18e014b61da14e90aa66117ae089b02160215c16b40582450f044ec0cd49d4617ce8560057f02afc58502fee11f68678548222a7952808680029b024dc39a00d0f197223ea91f648fab47c7a34a8170ecb721e3cb012069502f99532885f412aa28bc996b48c50e534c048532892bf1505a317c99141e290f128b87118a2932847da241c12143131469381a501a540a7f02a102a1c626c2750595f0f1e847da1230123c091b639f0be746070305c4cfcc539635a31bf03c60c99064e032b119598cabd0ef832490fd5077219248f5e87758c9243ed423ed17cc8be74677ac9c41f0c8fa70777833e90de88deb434d034e81b0e069c03610372c65288c8b192a811f1116608b6024603f2d58200c9764e71066193f0ca4108a8c91e080084f844f9a27790950050111a7a1c811c8c86fc03800389c0e24047c447ba98890840095a103508fb573a0bd7c63d888b3048d012305a082cb8033b2b3d966442fed183c17ea1dbec92608008816040b81e7820c68f26437a237ad0d340d3a06c38372d931c1169923c23ed17cc8be75038a8b7d19160c0a02fd2307817f6b255023e222cc0918b0421c3e87104388a38990df80dfb06ff01c081d9e076c075583b399234c7e8647a2bd308f90be7433c2b1c419d68bfb58c1042c059ce22f019ff08fb45f3a11501166045a048d022d809182c1005fda30781e140cef433c2c83419f486f446f5a1a681a740d87034e0372c643cb2164645843ed58e28dfe132ba33ed47442f991eae07c103e223e1d59b605fa42ac2337820022f9913e6894718d9817e912bc081a42102cd985f3233bd1ffe0c7f0320819081f1c87f2566b013e11b148d8b469d034fc0dc40dba05a722d3d0aac177a11f68be7573a0bd7c638ec7b211f48cef467d237a91bdc8d37069f835981abe8f460cf0847c470fa1c410e228e26437e037ec1bfc070206fb838bc0ed80e8b075583b3839f60a9e58eba2f18593e33fe0802867845efa995d0d222c8c17790960966fc11f10e20871146fd837f81c5e0eab0e7d891f84598123058202d0405fda199130ac2f38159c165a11f686784757a1d6159e406fc06fd8387c0e6c075403a90979823e4100117cc855002a881f445980aa9a1674319a4757a1d611d648eb3437e037ec1bfc0702070f81cd81d36075403a9038a80e02047c52f808f798baa387d0e2087114389238994bc286fc06fd837f80e00070203a883b3c1c5e073a073783aac0e800ece18c102a79628a88b362fb08fb433c224780a5c168f17bf08fb433c2246809180bdf532ba1a3859ec9d2211f68be7423e223dd1166091a045b0123058200bfb43120c58d0df80e73039f01d9015962b890ced0401433c237dc1c4e075112fa0104110b4085b18aa82f7d17b48d1f03472bbb875523aad1bf60dfe039d039fc1596160a52e6afaa08008be65177071940bf484ca44cb212e91764100517ce867845458347819feab8b05fdab1c50c320624032701a180b04ab8c123f059a1899a750864f0cff94b98afa878f423ed0cf0b02d452582a2c0918091e052b814b8123629a8023e2387d0e2087114389238990df80dfb06ff01c000e040df7038481ca00e820e8e074b83abc1d9e0e07071781ce80e88074a03b083a2c1d560e4603a003b3819fe868a182f22b9813ac0fff187fa166852e63c5e0cf08fff18750c35d0facb0f745efa1a392f0c3ffc0fac8fb247bfa73ec145e05a107d5ac22046280faa432502e1c33a419e11ffe0ff747c72a5cd39f60bdf459d016841fd6868e03f7297840c64308803ff21fc9145e0b87465506785860273ec17be85a10347097840f0c308803c081e30602430c4479fa3cd91e4ca3140caf028bd189c3c791e0e8a2f118a2a9d87ff83fd80ef40f3707b503efc1f16840145f3a19e11ffe0b0a118a0c1a41ff48a2f154eac2140f78b08d42d90c238172c85a20325016800ce28caf184c03f6d60b88c6b068f82fed0b7c855e056f02c9d08208c17107f0cef4319031f91bac8dd7434d034dc0de806f8146b8cfa8e6f8dbf87ff816840fe88b8703f822d7916be8abf19570400447d22f9919de90ac085b024190c7c8a660226037591bb4869a034f035ec1b5e06f406cd0271d19f48a8a4647824980ce28b32430902d9c109c2b6e17ce863812f0a198817f690b00313033b90c180b2702cf0b07982da73ed3a848e94200c16844ea0867854b9a2f7d0b34068e18170c0bc605209d60200223e9608e303f4204010240904077c12ac0eef820022f990aa007d103f001f881f76a3370fb53034478503c791e36078103c603bf84a8c0fcb47c3228bce61c3d980fcc8fab07f583cd92ac48d485f3cae4973f4b2e959722f8b1810b00f981283fb90fcc8b8e1fbf302207eba2e187f342e28e434c06c08f888b660250b0642c0a1820565c387d0e2286fc06ff01d441d562748132ba17800f128f1e45c3878a8200a23e911f68be7433c23ffc1fec0ff703bd03cdc1ed407d607df83fe90fe88b8a05c383f3d0fe088b6023e2387d0e208711437e037ec1bfc0df7072b03a381d5e0ecf070381d280ec2076c073781684153c8a5f17c683f6d166c2fc90208210440ac009d605af216c1091c05e40645820fd19fe8c1a029c029b8195687bc47cda13c4216c136b4515832dc120c897612cd24510338c108013ac08fa45f3a33bd0cf0afaf45370236c19fe868002f20b704216c0b5f45fda2419194e0c1e02630277c476e2755467d232bc179eba0a11f48cef47ff83e6d14560cb717c821a280a7007bc485b04dad120c846803190221818fc8dd646eba1a681a6e06c0036301bd01af40a174285233e9201a8977116684ee833c233fd0d00a74e15760bc716bd05b216790b9d05de0846e046f0bd685ebe0a9e452f89d410cf0af644459811f10e20871146fd837f81c5e074a07558bda15ede8bc602f0033fd1a3cbd4a0802891f45efa20e816f40b7605af2f52833c2bc595de40d1e19ff0678569d8b91519fe8bc65cd30e6f569ca37f81166071108f90e8a4745a1bf01bfc0df7071381c444be811f239e08b3a1798019e10c700cff5722a2f181166047c470fa1c410e228712437e037ec1bfc0700072b038bc0eb8076103b603aac0e8004f0048fa2f7d1114168002de0b56c18d406560d130678467d814e05a7688b3023e2387d0e228712437e037f80e000e3b074703a5c4cae8e460bdf215b80afc098e133d0efe047d24dad0894241a5ad233be0cf0af08467d8b4ed1166047c4388a37f84ea0a65742f003c79393e3c3e191e342a0cf08fff067fab9151166047c438821c450e248dfb06ff01c001c5e074a03b603a2c1c8c2ef207fd23f3d5cfa0b8e0fe1298e45e317bb833c218e011ee8e1f438821c450e2486fc06fd837f80e000709072381ca01cac0734074703a5c1d8c0e2f039d01d280ec2076c073783a2c1d560e4603a002a7914be275054c7216685d482ec5067fab915178c08b3048fa222c5d7e2cee0cf08cfb03488995d16fe85e00b41040145f3a19e119feae4545e30206c1166044e048fa20e81114041c02688ba940b80ad5b02c12168117f685b1430b01850194e09cf04efabd482bf099f8200a2f9d0cf0863806578347819fe868005e302f7d179605ba05bb8ba3d1166091f4445820e81676858256ad9d77973782f9d5cfc2d4a169f8b5345c908be745fb019a514d62e8142750a724677c3ddd0f748b8e0f7d08b6471f040145f3a19e119feae4542f20247d5b82041c2ca90ecf52dc21bf008dc0e1f11ef0bc617298b9a411ee8710517b2e668200a11b816f4b1c208028be7470fa1c410e24a98e437e037ec0e000b3a06fb81ce80e800410456f0b56c17f68acb0615058285f3a22d808f887104389237ec0e00074a03b6039185b820bfb4615018684cf410050cf08fff16cd023dd1c3e87104388a1c490df80dfb06ff01c001bee0e0a03848391c0e500e56039a01d041d2e075103af03b3c1c5e071c072d81ce80e88074a03b603a2c1d560e4603a00104119fe868017038b841178c2de845efa2b9815bc0bcb167ea1688172c8dbe434d036bd70643ffc1fee0fbf16fb8ffa94c7216685abe0f1e478dadf785f3233bd1ffe062a07fb2a6395bd0859a057302b7818eeacfd4376216881a740dbf172d0781078502f9d1ffe2dbb16f403f3d171c07f0445b017905b820bfb42b8017b02e0c2f9d0c700bc614c72b770123e88b6167ea15c017f69167169e0b3b8200a23ed17ce8638048b8b6f809a22dc7167ea15c00858042e05fda18d8139e0a7353aaa277d194c0689460b850096e088e49194e05b14344a16402b24459c0ca416c6194e27fa0c70044616770acf0b2d0fff057302b7859fa85c142d10179017960b9646df236fd0d340d3a03760b6811ffe0a6b16d381ef109d4b68a17cead5b05fda227c098c217a0c788c5f554b2d9e14e70abf17f70be742f62b56c5adc2fee080288fb45f3a19e11ffe046e046f010414b700df746fd21bf94b280cff437e037ec1bfc0e1f071b81c801ce6073e074381d500ec00ed7073501d0808f88a73422d02468122e2d6807fd21fc1171c0fcf56b702fed189e099f460b83068344c26188184b5ac462819c619de8cb30ebc8cfa85efa43f90b782d47459d2d5685f3233bd18fe06400ce3040045f3215440aa4165a17ce916702c12303c181c8bc25aa691670627858285f3a2fed15960c4b0b0507b245c70f5e83ff21fc9171c1faa1f648faa45c70fa785f3ab50417f68656166a244fd1c84459c5a78b3521ff687e845c707f1863318c0833c2347969b410050e6c902f1cdf06785692823dd1c3e8711437e037f81d1c0e97073783aac153c869105bfa16814ea085e017bf0401447da3ffc08dc041046fba96500df82d16470f81d500b78047c448d02f7c78bc10050cf0acfd437e0387c0e6c08f7454f211b80d22041046fd237fd4b280dfb038001d300e905ef208028764476721bf00e040df70713102b8200a37dc1d1c0e9702082168008dc170217ce866415e58b3a45fdc3abd1d648eb3437e037f80e040e1f071501c053144326c581033ae0cf087115301a37f81a3c443619de86f406f9126c85f3a23dd588625781c3f07c445c30f878200a10414b50af6a0fe48b861fd70401431c02ced1d148746437e01c001bee075103ab0104146e82f7e0cf08cff562ea1da558ae8dfe2053078945c3078a83ed23ee9170c3eee0f308f3345c30f3695c42b2d93a84afe50cc49896590e88b3023e2387d0e208711471321bf01bf60dfe038101d441d5e0ecf071781db01cde0e8b075583b38153ca98e5649219e119f62bf943310995d4bc205e2031c0b3b8200223e910f6087f1592077885f3a19e119fe8bc616460b2285fdc326c21601a264e90866412f097bb833c2b04058fe8cfb15fca198852be845a57392c235621a19e158ea9029446f037f81d4c0eab03b498a5962b8b175178cb1b60bcca35221ee2f9e08208bdf48680df79632a11b821800c4a161422f7d0e000ea717b504014208237dd0e0286fc038101c800ec8af560cf0abb6467fa22d81d9ea56208f90678422d011f11c3e8710437e037ec1cac0ecf072d813c019fe8c9e13fd0401420824ac82394100117cc895704ab103d8200a19e111ee8e1f4388a38990df80dfe0381037dc1d1c0e9703a883b3c1d560ece0208233fd178c0bdf45ed2199058548ceb432705a08332015c02e0410051bfe0e460208226284cf42f9d17f6abac4757a1d611d648eb345e301bf01bf60dfe03810387c0ea80752071501c0408f8a8d911ef0be745fb0afe457588c9b05e30b02051d033ae579610b00344a5f241dae876c476d21bf01bf60dfe071383b180e2028b115e6847c847da19e119f628ef468f01a38153c8e6f4739237f80e0407110757011f112342f7e11f6a986054f2a63808f8891a087f237f80e440eb2579d0a9e439b239bd0df80dfe0757abcf86fba1c050df80702039003acd5c949d54539c1c491c4c870003812b94839103b2d5c9423dd4be8335a08028764476721bf00e040df7076303898082088f742370236c66b419d90ecc87000723099e8312019d9186e8764437e0eb685f3a19e119feabac4767a1da517ec06fc06ff01d80e51410050cf08cff4767a1da10ed286fc06fd837f81c3e0ec7037f040a44afc88f752c10cd6823e2387d0e248e26437e01c000e040eaf072303b3817ce906612b0819d9133c861a17f7083a15970c9b03130cee830c8582954c811f11c3e87104388a1c490df80dfb06ff01c001bee0e0a03848391c1cac0e8e074b81d441d5e0ecf0707038bc0e380726072d81ce80e94076103b6039bc1d160eab072302a7955d08540053d83c794ea0a98e42cd02f9919de86784515828bc5632091f45efa995d08800691159d0ad1d18fe064007cf23e390ce08a6b03792acbc1a7407ee4376169785f321e0456428bf303ce01f390f8ca55805358acbc560604d20ebd888f847d233bd14940f8f47bfa29ac565e07d44319031f92b3c26ca08028be74445859e8113e0bda420822fed08dc098702b8085e8319031f955522c6a08008be65589215400aa2055215540aab07dbc19e1178c05e0067fa29b809e016831efd0678448fa2f7d4cae8691157d03bf84ab02b031504a223d5608274945359d7e94e31d7b8200a2f9d1036041c157e859387c345a0109e08a1a1335040145f3a2ce811160b1f1504a2f694744041051782329808dc05a005fda15c00b808ccf03ca274983c083c794ea0a98e42cd0275808008be6556ca15400aa2055203e881f800fc4aae21e360f0a03c602f990cf0aace45e3033fd0d14255442fa2a1d848fa995d0880068014ca24afc55860788458f81a251916955e1ffe0c5e063f2375d1a6e231406d701b840ce88b1b43240bbb833c2aaa01f6eaaae45e30178019fe8fba4345018c9191c247d08800632063f2163125c4375e167407da52520af385f3233bd0dc806f406f9049142fd4323c0c92a6520ce88ce74324a8c785e385b1847d223ed17cc8fff022a022cc08b4091a045b0245c54a20ff607fb81de81e6e0f6a03eb03efc1ff48f8b43f8228bc0c940674437821bc50de4869a069b834e81ab606c0036301b501b5e06e4036201b700dc206cc03760241954b8aa5e02fd227580a4c08fa45f3213e1458c09de4298832d815148a17424902498184c596a0a4c095b13e70fff152aa275818fc92bf083003178c7c42f990bf489d6129e0c7e820022f991e3caa271515228bc0f182a42151121540154c0fba4325019d1228a2d3e17cc8cef47ff831fc0c820642067981fc90ce886f14379234dc1a7406c4036e01b840dd804f845a7a2d390a7c05de42c48162863f43e380f8c07c15445040045f32251c12961cf50f652a0115048a820543609d6077f0a31d2c2c2f99541a853e0783a19240ce886f14379234dc1a7406c40376027cd180e31de541686494aaf0f874324255785178f07847d233bd148e052407d523dfd0c948b6e0802859a14c3072100be490fe454f210410ea88eaa46ff0a6380df80dfb073b039fc1d6408f743a081d1010b629da05f322f9d2ec48b0a14eaa3c1d164c8a2f060b02fed183c05fa437221a680de006744325078985f3a17f817f6930c05650451cbb1434dc37c423e919de863e46eb21a681ab606f406f90241951d233ea0c7ca8d409900dd68200a19e108f88e1f438821c450df80dfb06ff037dc1c140e4703a883b3c1c5e0e6f075581349153c853804e58272819fe8bc613a42247d11140410456f011b842f423ed09180a5a023e213451c3e86fc1c8f1c9e52e1068014bd26d908c3063225770c4f2c750a2b051789d25203c3e1a0cf08eab03b4843fc5efc91152acc18c83c44100511b6085a04e78a73833c2387d0e22906e437e037f80d220ecf3a1508fb4737a39c91bfc0702038883ab91a04100552e6111a51b8837f81c34071114a6a11f151a0081b11c10461847da1230123c71ea11f6867842422446946e20e27489c037f819d686fc038883a6c0ea8047c42f921a1816b62f2a11f6a95246ff0995d123405e0023e21c411c4c8dfb038101d841d9c8c620e2207620765811f1516c33ae08028be7433c21bf80e2207620765895f90820847c4675a2fd81a1c989211f6a93746ff01c4411ee8499024d02a79392a2f7e11f68e6f075582a79126e2f7e523c28f1433828b3c474c0c8b1494a37f85248a3d20dfc0711047ba735008d83dfa1cde0eda054f21a250a6c05e11f2d0b0b148b237f81cde0a9e429b03c79474c1e12080288fb431c01bf81c34071111b6811f111ee9cd4024c81185153c883b039c21c000e8c1d2a167708fb48840a3d11bfc071111b6823dd09320a9e4737239c91bf6070203a703ab817942f7e0cf08e6f03b49d9393a522ce87ef423ed4afca60306ff011f11234995e0a68a36211f687644765a3b390df80dfe0381037dc1c4e075107558389808f888f7448d097d0bf5c17a068d43259175c100510b411ca0c7c8d1a4b5e0dd685db0d0a847da11f109f80ceb43b221bf01bee0e270e6a04848657814803af20f1a516b08fb447ba387d0df80e27074703a5c090885a005eb0b7f85eb02dfd16ac2f7e116c32ba4fe08a8f02a50a025457c11f150e023de11f6867847ff8422851388baf02ec03fbd4efc069803fd296541f34a559432d03f9d11bc08f752b18b7f8200a2f9d1ffe288d44a70253c1ed68698080321ee10ed0a59506fd83d691cbe287e17cc8cef54160a1bd0d3010064767a1da51dac86fc06ff01c081c3e06fe038b011f111eea5f414380a1cc1fdc87d052de819793ba4735008b412124b2a2559432d07cc941688fb85f323ffc50860ffa52ca83e6d487c840145f3a33bd0cf08fff060f019680cb007f4467d223780d0008f7470fa1c410df80dfb06fb839581cbc0e8e074b83abc1d9e0e5b02882144917f68cff44efa346c16fe85c142d0210b80ca808ba2f2708fb433c23ffc1a5c0d2b067fa3b3d0ed28ed6437e037f80e040e1f037f01c5808f888f752fa01fd14ab2865e07cda97d4814c3ffc504e282803bd27ad834c0f1e85f3233bd4ab28611032d019600c7ca4a4067d237591bae869a069b81b500dc80dcf140822ea8173c0ba603f323bcc0c62942e1ffe077a03fa22e7c17340fcf53c407f085f3a33bd0cf08fff064503be80ff8869807ff296541f3ea7f645d502e78174c0fd643fb2942d196449b64ab2865a03fb2237811ee966f0a210be645f3a19e11ffe27b345fd0322819fc0efa03fe29ed8487c88fa447da2f990c24063e46eb21a681ab60d7b13e288dcc1ffca595032d03e7d0fec88de047ba387d0df80e27072f0144114be05360535812111ef6890a04e3a11304834100511f68764476721bf00e040df707138389808f888f752fa01fd90cbc27451f3f0baa05d5895607eb49dcd1ffe108a13c301de84f360ffa42eb01740174e0fcf43fa21fc14ab2840045f3218444ca224a402be22bcd103485560210969685f323ffc4ab28611032d018f9494807f446eb2375d173e0b9a034d034dc1f9e87f0436a01b901b9e057c529d24fd85f3233bd17540b9e05d589d294ab027760fcd0be64677a3ffc1fde8b9e05d583f9d0ff48cb2032d098a867d423ed0cf08fff13ac22eb8175e07b407f7a2f7d1d568dfe038883b2c11eea75a07cd22378203c0fe747c529d6c0ff4a559460f257e8517a58492ca898ac3fd41e093a9c24190a62408211ee966f0a23266e13a7a75086371eb587ff8f1785f329d0d21f437f81cde07692cf125581faf25580f950678467d98a4886805f182360236d2f8c100511f68be74677a19e1183c063e46eb2375d0d340d37036001b104ab026f0465d01978196c0cfa47eba3fb90d002713446d011b84e0025b8023e233fd1c3e87104388a17a80df80dfb06ff037dc1c4e0eaf070383aac0820848445fda2f7d12ce05610247083f8200a2f9d0cf088f7470fa1c490df8070006fb83a5c1d5e0ecf072302fed19fe8c4f13460267d12ce1042080288fb433c2236808dc26d912dc0104119fe8df7437f217a80df80dfe03aa038a934f4277819dea558136483f5d0fa0a6d7023e223dd11bc046c07f72197019f48680136f237f84db240a60cf08e2a073781da44d3a33fe0802a6b711f7040145f3a387d0e2486fc0380037dc1d5e0e4605fda313c133e899e44b3900b85f3a33bd0cb40658067d21a004d00a696535f89a5047bc100511f6a6ad135a01f3111b6046c0208220ec1166113e3a55040152fa211b81c54841046ff020ece95423ed0cf08df7437f21bf01bfc073603aa038a80ed20cff534e81f310bd408da0dad0bdf847da11b014dc048442460a9e83c2223783c542f9d08f88e1f438921bf00e000df70757839184d142fee0bd40ade0b83040146278267d133c84a804b38259839b0041044c38f7e8200a19e10f9487e6446f023dd1c3e86fc072f039dc1d2e0ecf067fa17a814dc05c14289210b82b8c33bd4c28a5bd067d21a004c6026265325a99054cc6261b11ef0401447da216811ae0484448d012304cae8dfe039103ac820cc267a0cf08e6f075581da4153c910917bf040045f32184449480af3420a057c87ff89911183c065e12fe0980c4c4e1fd24c542f9a0df80eaf20cd040145f3a96a00cec8ceb46078312820cca5fc0757a10410df807604c490400421a02be90830265a1c4e8e2a437e037f80ec826254afd05fa4e8706e4823e297d047bc986c23e4312833b41170116e32ba080288fb4242211c91166070e518c8410870fa38990df80702075783b3820cc19da4ab28c1e12bf237f81c5425fc1301811f111ee840153040981c2084236c3c2423ed116604844236078485f3a387d1c4c86fc038103abc1d9c95ee17ce8df74380a1bf00e0407640759a57b823625a98200a23ed08dc96ae4b521042080288fb433c2971d167425dc02082235c08dc0484448d0123017be8a9e43488bda8713297410e04062407670676847da19e108f888f7422e022cc09088499024d02a7917be868817950be7470fa38990df80702075783b3817f686260ced08fb4e2da58185f3a37dd0e0286fc038101d901d6619cd0ced0cba4ab30ecb12bf2189033b414c04e3c100511f68ecf43b4a3b590df80dfe03810387c0dfc0716023e223dd082088da045984848200a1d910ecc8ece437e01c000e040df70757839181c4c041051a7a20ec23e423380a626b8a11f68e270b1190d6865b2559847da37dd0dfc86fc06ff0387c1c54047c447ba22d811b41212080084120413814984d748c50673c19681964955208dc104208f890fe448d111a85f3a3ac81d960bfb433b2303c675c2fed0df83abe177c0abb02f921d511d5486fc06fd81d040e884a6217ce8722075903b2c4ac2106605fda332833b4143114ec285a1d2e86fc1c3f0be751a7a4198183433ba1454142222002f7e0d1433ea177e1a26487c2f9a1dbe951a462819d24a3c949a0c6033ea4820906a08008be65252042280c7c8afa42be237590ad0069a040d21b90156617ea0f18950a08008af3420a23ed926d03c791a54250b5295294e9298428bc0c62911608008acf1252018f915e68dd6420a01a6847da86d421330be6431f270746eb433bd0d020d070b530be6525c09478487c8be64677a92900c7c857c46eba1bb10c2292aa4a3824a40af90400528b22b584948108a0c780afa820022f990bf486e446e721a681a7e06d0069f02be915645abe49c00c7e46eb2375d0dd8869a069b834e80da806e406e781b4849aa8789527c02bcd0aac0ab202c223ed820022f9915ce0847040d2209c49ac86480c0d0cfa447d286fd136684d0453f014e80a50090642f403469159c044c0330224bd141e8b3a0d32869c434d034e81bac1c2c18fd05a2124e892e449aa3c7a159e17ea08008be64695031f92ca092e546eb2375d0dd8869a069b834e80d3206e406bd01bc8498405fa455996af820022f9915ac0611040d2339d082c0418053d89b3925624b585f32301849482bea17cc8c5f02fd21b911b96869a069d037581bd6927a49480acf0af90d37069d01bb80de406705167a402836821b490d340d3a037a01bb02d7c18fa480e24711e3d0c5e18f50acf0200223e915e68414040d21088084208460613a9200197e8b6e51f6a2f38161e058604832403513648d0a44afa134109ec09c7429e0916923b8271c381c8508426808c85136484f4058b0d0a847d214c40a60090642680221c4d942f991a54244442fa049ac38ca24454ec6876390d340d5b06bb035ec080088fa45f3233bd0c7c8dd74376234dc1a740d6b06bd01b380da406f20673a19d10c22061203408323c15e68414055d2206912be04211223240354642888729d309c74643123e0c7d0be64677a904048348cf2121e017e93af01b92257e0c5f020022f9918fc922406eb2375d0dd89c65034d034dc1a7406b606bb035ec1af406d2037902bcd19ce8674442383028103484120ad02907925da052825cf04d0437f08fa47ff812285ddc2f9919de8cfa4ec721a680dc820f402fd219d12294418217cc86f446f5a1a681a740dd603780372c239a31fa0a840a76053da40182090209c4d9c1a0464d4100117cca3f0420901050104e063e46eb21bb10d340d3a037201b4815e68acf02fd2317cad04738047ca3c7a3af01a660800863e46eb21a680d320daf040d21084597c1001145e05190ec7a1a680d320d7606bd82069108e0421042302bcd0c7c89c706eba13401a6e0d6b036723d08497890691e682ae912be75ea17cc8c06060595058200a2f9d08f88e1f438821c450df80dfb06ff037dc1d5e0e070399039bc08208bfb454f2456c41fc33e917cc86f446f5a1a681a740dd606e59121831c08e9c5efc23ed17ce863805eb824d83b4204d13b150bbe16770a2b19cf04e844e72215c227419e10c70238f42d0a17a839f617bb067fa247d16768446058f016c50ca40ca70c5802f9d17f6896b22b3040145f3a2d7d16bc860c11c30247d10740b1e0ac9067846870295c655c25cc2fd423ed46da04844713a1c590df8070203aa03b580be485f1519d867885df02b185af411b85ed42f9d46ce19e211f6876451b2911b83470cd68200a1bf80e2208f7423e2235c828c3218190e33ae11f68ecb4767237f80e040eab0713017c5093423de0802911a46ff038680e2207220759011f108c2883b469f0ceb433b2303c657441984cfc1005106e046145df088e847da392d0e4c86fc06fd8389c0e200e6e02422724047bc40c423e414840a401eaa19d68dfe1d970bbf05ad833fd0d1c33ae159c8cd60bcc33ea466672ca156440fe31502bce0aa0055115e70be643190541518fc8c0a08a70dd685f3233bd18fe064003ff233991a544aee1a541cba18fd0400447d226cd135e887b09a104d1039401d78ec5437ec6fd432b8675c19e114d60cc73b3d1cdf0de50be65187019d119ce86492293230617cd0cb30463819c908f089ea0a150be64f20a30f8187417ea448a3c7e0c6209b244d7a256821c4111209a026ca1a740d5e23410400496aa23cd3a9688ae2d6f0dfb0ed90abb05df059183aa05f28659032cc3e6414b8ed3c14b82424719412ae265a12ac206a1766342a11f491a00545214c014cc09de0483222ac27c433bd0dc806f43e7f0400447d2114008a413e20ce89cda09f1040144cfa26790838402e17ce863805fda18a51d5e86fc1d6f0a2f19cf16f519df0be643720256c2fd463fc31e423e919de852413bd08fa42489243820022f99401ea281477581e580fc0080f02fc08ae5150c58e6456c051c0f9119de132d228e1154019d10de086f2434d034e80d6c06cc04c7825f90a3c05300f1707c184c7814780f828c8f114aa14c0453a0ce74379234e80d9878ba19de8cb30507833e90de8869a035503659020c33bd12fca03f06b72339d1a6e0cb3237d0cef42750275c12fca03f06b7214780ce88ce7469b81f0519660dea25330be650dc819d10de086f14379237991bce869a069b834e80d3c0d3f034c835281ab606b6036001b501b5e0db306e301b900de80df20358835e80d8806dc03708373c0d9806ec06a38356844ac8ef603ce02fbc2cba91a002750275d01fc88e44482224504ef089403e92893a09d409d7404304005123080b140429cdc44570573d108c206a431e867a080088fa42280114423c429f84478a07103ca228dc79342778234089ef430d0400447d22f99437a21ea44b98309812ee097a110e088b514fc815e080088fa51118206943fe8826023c2282c118e129d15150cef4ff5a887819f485323c5d102042811ce3820022a180a7c2213440307fad13de8504101408f38200223e919de8fff040d287fd104c0478446381198120c889a0f99a880419f485e906838596863bc33bd19e487ee11f492d54479a22a894a4100111f48fff04130105008f088c702330241911340b3f0f99a2d3c0bb88b36063ba1620597c2f990bf4a1e442750275c150c80fe08008cef44c7887382340203f44bb052690a6015cf420a02a29104c0606423c218b813560a0f067d2477120bc8b2a1a350400447d233bd087c087e040587fad12fc91dc02980592519f490204527811d84f9c317c26c413b82854100111f4845002291ffa84eb083951dfc86c20d548d5a434d034fc41e88de73b4d040050a6886a52cbaa0f0437622118b2b410014308218610c78867923408d5e4e19a34e8108c08662ded040050cca2118109618fb132d2195434d01ae038cc408a08008699035b02069098088662bff040045f32184824d604ba0673a20691bcc886638370774451b8ee78200223e917cc8cef4647819244006201708112211810cc214e04ef0854042c886120613049ac19ce881a437821bc9087c087f034d034e81b5e06f40366033e93c5c868c16670400447d22f9919de85fa46e52372d1b9c8d37069d034fc1adc0deb069f0130119f4881a4533810f810fc475a14fc047613dd1f4819df097204b9883c0428e8c8f100ba06f8200223e94256853c053f0127812762138434d01ae0204488660850a21ec10fc84be0d8006c6107a213b819660ce742852379911d6706e0d7826ba0be285f245eb1add8200223e917cc8cef5086221ec10fc0806047f0845419ce8a0f06598141841e8869a03550365808f08a8a497003418e5e42f990de086f1434d034dc0dc80d7a02fd2180826c4100142060ce74378237990d34069e034c835cd073c100119de8a0f06598141841e8869a03550365811e68a8a4433034181034982919f50be64677a1b900de8796e08008ef60b2ea37590dd8869a069d01a641ae4081a44331022905507fac40589ff9106fa14783e342f9941ac91a046ada1a680de00ce74309032ccf31c100117cca0be43090283c196620ca48d7025d82bfe949a44130478820022f9919dea03743230180819f4922246f5221181a6e0d6e12fd0cef4673a1bc10de4869a069d0356c0d8006c6037a01b300dd804ee1057214c8293633ea11f48a8a42852231c94ec2f9919de8c8f032488150402e206f1046882590c240ce7437821bc94042869a069d01bd00d980cfa45339e2e820022f990bf48dca469b835b8097c897f44231545820022f990a780a7e1038881e90d3406f00673a18480bf48dca46e5a34dc1a740d6e06af025fd10164682080088fa46ad81ad82340843e043f0202c25ae25ee0800a05b11f50400447d233bd3ea40cfa4299032cc19ce86f04378a1bc90d340d37069d0356c1af406cc029302a2940b28450022909ee8200223e92340887b043f09ae877b01e702cba851c06eb21bb11bb487ce434d034e80d3c0d5b06ab81bc81b3411a00673a1418141e0a8a44f58478820021bc11bce869a069f81ad81ab4201912fd040045f321848141e05fa4372237290d340d370355035b9015414700a3c3dfa12fc884611e70400447d22069086c843e043f82cdc597c10010de08de7434d034fc0d6c0d5a04bda2118109623ce19de8d87436221a681a6e06e4037a01bc4f9fc100111f49ff8440b811480f381ffb0ffca14700f289e2d0fa910638677a1ae11ae6869a034f01b900de80de63e7f1ce33ff31cdc028f0f268200223e93e58840a021f021fc1dec08060405823f811fe1f494ff501478773c2f9919de8fff0f9e07cf43ea41f9b46790738d191e0a4f033a21bc10de286f246f32379d0d340d37069d01a781a7e06c606cf036bc1b8c06e406a701b100dc206f8036601bb01a8e0d5a04f9a11603f5a8a770fdf232dc196c05e90fdb05fa87ff8285d08cc05e90fdc218e82cc44b75166c31de17cc85f4031704bc52a0892dd45570162415b62cba3f4e862e083024bc52a08858925bb0be642fd232d83f3a0a8a4503023cd0c7c92b642ba0436829e0239c50bc2f9919de8cfa4659878b50a640ce7437821bc50de48de646f3a1a681a6e0d3a034f034fc0d8c0d9e06d781b901be406c4036701b300dd80d4706d303568142e84660fb9229f8150c08e704f9a19240bf492b6468d2165031f42f993eb21f5f42fa078b90a7c09f3422c011d03ec80c774978a2cdc166c2ade17cc863a060302cbd15f42b6e17cc85fa495b234690b2809d60c7d0be64324827a80bf4847a495b22b3c21b42f990de88deb434d034e80de00dcb033a27708673c14703ba41b010d848d86434d034e80d3c06f006f581b983c8233ea21a0389e13ae132619de86b846b9a1a680d3c06f406f3019d13d3e339e3ccc10020ce88ce74f96833e90cb045ca293633be17cc8cef44c7814700a3c1e6a4f4f07c501efc87c1027721b010d848d86434d034e80d3c06f006f581b980ce88ce7465b032ccf2dc23e93d5811a00f81a279809e40a4e033a224190de08de7434d034fc0d800d5a04ef2231c23c47bd93dfc8cb3029907a24673c1f2013bc86c046c321a680d3c06f003731e418677a7bb013bc86c0436121a681a7406f006f584a6433a4100111f48be64677a7ac90d3406c6037201bd019f48c8f033a21bc50de48de646f3a34dc1a74069e069f835380d8806e1037c01b300dd80d4706d30356813e688ab045701160120c8531046384081142e88f3465b07af10aa005510407810d915e6859c031d12dd85f3217e90c5c12f14a8224b750b1231de0cf08ecf076d9d23835501bc00ce88ce744f50282823c433bd1ab68d5e46afa1a681a740d3f037801b081bdc06744673a2779191e73f217cc8cef45f9818a818ac0bef067b01f390f8c9e8e0f48a2a18252e46823d028a0705051e8c829f0279894b47a2113d406744f4306f2823c2355d1a7406cc04eb0a8a8e3822f5899443ffc19ce86f0437921a681a74069906a501b181b3c0daf06e301bb02cba84ea053b8285d118e08ca02330752d0bd2089a3cd309d63cb5117e056d8b338417847a845502459082411ea17cc8cef46af2357d1a740d3f06e5837b822da17ea11f48cef4f150787d19e41e2d03e403df93c78869a06ad81b9023401e414378a1bc91a6e0d3a036201b300a4c09ee4545222ac0a68241a17cc86744673a19240cb017ea17cc8cef46cb01bc00ce88ce743248345c0cb005fa46e5a34e81abc11a002930a8a8299032cc207274022cba87ce43e3237591bae869a069b876950d880a4e045589ee820022f9919de9de8434d01a641ab606c6037201bd023400cfa4e7183df90f821da54295077e40bf48cb60673a28590de286f246f3a23281a6e0d3a069f820690d6206ec06ad022a808f48412048b2341c31e4100111f486460317019d125e295044378a4afd0b120bb60487834dc25aa86ce08bf0105055bc33bd0d540d8706cb037580de006744673a77790d02487611f48cef467d237a91bd686f646f7234dc1a74069e069f836380db006c206e5836ac1abe11a00eda024193b880f7e4edb22938115610091515147742981dc08324832d82fd423e93b6809064edb276dc15148a0e023c222ac783c7674783c7519149c3dfa11f48be64e2301f201efc864902fd218440c7c85260545224b81256596a178c1a261966339e11f48d5b036307118483419e11cde07690e8b0a9e847d214e8149c1d00448321a68118e06aa03780561c23c433fd14e42a7a22361cda3af0356e1bac18fa3a2a33be19de8684068312bc8274213990c3018da1b342a2a0d5412ba08f508fb489c0121114de112c392f1d7d19df04d23af70d7b037a1cd58e920be783191505837a24b5831f430a85fdc23ed17ce8678452b012c03ab88a6f029c029ac09088e27471521c590df80dfe038101c801cb40e57075903b5822b204f0067fa2fed194c13fa17ce8a9e4a7c81cd91cde86fc06ff039581d5e072204cd24564133e84c105fda13c0181e13fa11f486f0496aa1a6811566d9219de8cfa437a237a90d340d3706cb01b2814d42a2a17ce8e27438a238a90df80dfb06ff01c800e520e5f072b83ac8133489df025881368143e8bfb461709ce8e930be786a3035c8099210da0e440eb22c9d04b03927069219ff0cb219f50678470fa1c450df80dfe038c83b3c1cde049c454f22f5c14b633fe1bac06f0063f21a0433a41005087404380821069a03188375863f41da42cea43fa11f68df7437f21bf01bfc0736087f2247854f4737c6b9433bd0d8c06f40284a32cc67d423ed0cf0891e029705a6c5efc269852f4115008b40f5745179cdd845984108200a19e1173c1c700208222cc08f89c7a470fa41b9178c06fc02f5171786478736139b419d20da48d3a0376063e8325019d113e486f1469b86c485178323c149e27be215a33ea080288f7423e2235c80c423ed0cf084990539023dd1c3e8711437e037f81d9e0eab067fa2efc5efc730031f419280a4c13e20dd89cba469d032c8b44433e921b017ea19de8dd6437621a681a7406f403790452067d42b38e45c20690840104211ae089b09390be7423601441143c861a0cd106f048b586f28515832dc673c27cd0950267e195c43ee1e1e8b8a0f150b8e0f1308fb488d237f80e2208f7424d012640be28a9e475721c0873944564133e9c8c09b90499153d0be74583a7224181c2fee15e691c00da50be742c0a30ac583c3f2d170e1f9a11f68df7437f21bf01bfc0e1f03aa038a808f89b5a0be5047c489e10fe8200a2ea808f888f742f8a107808e485bc0b0308fb433c21bf926508dfe02f5038a80ed210fe4b3a84848b5504008200210d0e07c13b8284c1198196e08f34b298ce7866b8680ce09c13c04fdc387d0e228e26437e037f80e040eaf076783aac1d9c674a0c6426ca0e7c8e7f43a021bf01bfc0700075783b3c1d56076633a508c7029885088200a23ed17ce84844713a38a90df80dfe070b839680dfc041042530253c2db684fe4328846086ada35790d340d3a035c0372c3302265a1bd65afa0e040eb320cd07204391239190df80dfe038003b3c1d5610fe43b31b5985f3218404bf41a6818be4542228c265a17ce87014dac21c080c4c062407598bfb8c5f213a4372e898f3815043210350400434c86b890844206a1dbe0781077f03c6c0f089ac843c303c280f0405300dfc81e0136d299ca4388237ec1cb66b6e08008cef4473028a83796841103c606f5837b6842204bb06a30084205084d71213b90d3406c14361236581a6e0d3a035f035781bd6100e08d005af819f4852915150400440d210d90d32869a0d450be64218845f932d09a78469f215e012ee0d3f0d5e23738cc1c100511f686784208237dd0dfc8dff4380a1bf01bfc07000381039680ea80764071501da40e580eb30ce90121109e00f0f44850219c0862117e4cb4242850d32869c42ce02bbc127608c7034d034e80d4806aa035e037ac08880478422a027ed13fc84a8064f033fd0d140cef43c616898200a23ed36a00edf03c083bf81e3607844d6421e181e1405300db4a28a80f04041046fba1bf90e0286fc06ff01c080ea80764071501da41d6619d2024223c3d1214106603c606d610b8405d202e706c450f12878a4457865fc08cc18ea0ccd24aa8479410050f008bab0db181e082084356c483423ed1bee86fe437e037f81c3e0e2a087f211f1123412122d2617c61bee86fe499421bf01bfc076403b485a4c87f4100511f6840e020886cb51cb48e5b437e037ec1c4e0eaf076781c401d540eca02422672833a40edf03c083bf81e3607844d6421e181e1e8530078501e0114541b110d11217800f128b8f35fb1b0e078503b7c0f020efe078d81e1135908786029806b6d145408fb4d888688934a407894d7ea2e3c1e1e8788431401788157c04844583a389d0df81cfa0b8405d20d7e87898d248688917641a5203c4a6b7c1dbe0781077f03c6c0f089ac8429801e181e141adb45150100135f21af24d741abd820022328118e081a4850a1a65093c679e35c4869a0355049810d5c8d5e469b834e81b1c06c235c10699434e21a681a7406aa06af1260836001b1809dc14221e141ad335b7048442f5167583c0222dc339484b204fda387d09e086fc1cad05c405c78263c1e1e8edf03c083bf81e360784451506b1c31f23c1a0800878443c301e300a601ab5031406a690c641abc04bb081a834ca1a710d340d3a06eb037ac2d7c18f20c38040045f326a69096c09760308020690d328d3b434d01a781b6e06ea06db0311d0ab40bff059f812c8099c85a84390211500df809fb472b04f0847da1e3009641a78446506a30142e850846578276c0cec89fb43b2222ec88dc1b193512869a1b2d08fa4677a36391b1e8d37069d01ab81bd40d7e08d005af81514852802948241919f4844a201d0400440d21a651a6c869c469da1a681a6e0d3a034f036581b1c0d5e06f583618234016be027702a290a108528046390a1869f081a8200237290dcc8dce469b81a781a7e0d8e06c3034f8d2ac66d82004221c4834206909dc08ca0a1108fb445f819440bc005004242225a81c548dfe21f705c205d5817500ba405ce03c02684c1e1e8edf02ce01e250f020f0a0d1383bf808008556057d21b411b4c869a034f01a641ab606ac040d268a424c085410515023bd08ac65b6119608ca0f9907e003f103ee90fb4859c315708fb487f217c91bfc075447552395c0df80dfb02780389c1c5e16800242222ec48fc17500ba405ce0787a3b7c1e14078443c301e301e360efe03c081e250f148a2a0cf598ea8200a23ed0a0219bf02422389d0e288e2a438b21bf01bf60dfe038101c801cb40764072f81bf81d640ed60ce40676820841aa9229a66ae32fe849e0372265fd0d3404562c9f084e10350678467fa2f29198e065102e90ceb823d25acc6b9c2e2c171e3f7e17ce906602590133909880bfb43280628c67542f9d0ba805f242f8a5a4d0c48062617f7065017f70bab045b847c8200a2f9d0cf084a604a70253c09fc8a1f464f16f78485062c5317e05c205d5817500ba405ce0ccf1982834c8599440d423e9335618fe46ada35790d340d3a035c01a70cd2c1aa90d58869a034f01a641ae604ca420022f990970109502fd2595c40d42cdc787c23cd08f484642d6508fa45f3233bd1ab606f406f902419234016be02320299811e68d57469d01b300dd80a8a4294833e9179e0d1a431e2197018be17ea32da3c3e17cc861e2f4f08fa43722372d0d340d3a035503578c7f4100117cc843004330206926d68d3e430f018801a7e0dce0bf51961478501e180f020f1b076f81e010f180efe0c70245f9207663aa0f020efe076f99558677a1b911b96869a069d037581bd6105e093690dd83c023c28ca9412a440d4100117cc993a42a2046811ab68d5e46afa1a681a740d3f0368037581b960dee078d864f4327c855002a8857a8c93878a85f3233bd0c5431ee1e3619360f1508af055916b583c3023e93240090646ada35791abe869a069d034fc0da00dd606e5837b80f180be64c7505af815f4857c463f23018c75c100108c8078c0c8321a680d5406d00479a23bd14ec18f903c4a3c1931ee88af0c75230ec1b948dce469b834fc1acc06de06ef834f831ce206a0dc806f40c7501e2531ee86d2469d1168860385fa84832468008c823ce1ae696b311e704ec317d05de0b530400457d215f131de8ab202b5103c8465881a8559081a85f322be90af8855802b485fa85f3230fc187617ea0ad4044a0497a15e9179e0b47065f0b6f8433810c40f020786077f03b7c9b5c23e90dc88dcb46e721a681a740d3f0355035781a7c090648d0045f808c823be11f490b6063d2241923400dd6453302f38089804642d5b06b2125f0c9e0d130b0a164f04e9054f21cd91cde86fc06ff037dc1d5e07220200a62c0082090660259099f8c5617b38200a2f9d094c094e13350f0e314505560b5da2be92d7c923f0da1069a1ab70cff45e317eb850d84fe847da2f9d0cf097ea0c30a1788091c0bc602f00246817b618690bfd05d851bfc0e6f03b483b78153c8cff43492620d08f88e1f471321bf00e040eaf076702fed227619da08028be74c3902fed1d5e8eb3437e01c081c0c0e7303b201c040cec84104266018a0158e20fe17ce913b0617819d90ec886fc074703a5c2f7c5c0608028be744a70253c2e2c96db447305f0872d41e0808028be7433c261050ec88eca4765a3b390df80dfb06ff01c081bee0eaf0767838bc1cb60eab07130104117f68bdf445d8332808f8091f420e01401193c0cff42f517788200a2f9d0cf097f2464f019442ff406764c0a237f80e300e8b075581da417be8cff42f50609c17f68eb3438101c0408208628302d109f1bd712d61ab7040145f3a18900c2c18160208237dd1bf486fc06fd8387c0e1c0e5f050fa144913ec047c08e30638045d97ba8200a2f9d0cf086fe070f01cc01d1e0e9a075904078082085a005fda22ec0c48061606158144908e285be42f5033fd1d9e86fc071703a28bddc2f9d0cf08cc70665033fd17f6876946ff0eb2887da33ad1bfc0cc7066583a981d560bda17bf0be745fb02fdc0ca017e20675a331c2e745f6608028764476521bf01bf60df7072d8104111765e4a08028be7433c233b9216006090be48104111760500472d21cb90df80dfe076783b68a78c19e11bee86fe437e037f81dae076929e306fc072f05b791996287e0bc00bdb02d005be831c0247d11162cee1c3c0730050f2287d199611c6080288fb45f3a5ea5129c094f0b6725c590b6408e62dc70f0e2f4b16ab21fd06200bf5061c0ced0401447da5d29198e175e42f1012380bc0091a0bc8a194019d696d7476521bf01bf60df7072d8104112d4140208028be74bb0a37f81cde0eab054f217c50bd417714bbc211f11c3e8710471321bf01bf6070206fb839781c0e073a0767010412e1033ae189404c4033b21d910df80e1b072f170285f3a2fed1d5e8758437e037ec1c3e076403870397c08f8067642388265c28942318479c2cd83c442f9d1d64171117f70be7487f217c91bfc0754470f01cc01d640ecb080f01bf019d68676476d8194017f68616089da14490bd411c60cf0972d0b9d043f90be4971f46ff01d511d548650076581bf01bf610b0076781db0a78c2f9d0cf08bc6067fa3b3d0ed286fc06ff039680ec80eb205fda1940b79423ed17ce867845fb033282e3e85e2024702f180bc0091a067fa5c451bfc1da60cf090fe42f9237f80ea890fb437e032781d9e33fe0f42845a023e25b6d21261c4208028be7437f01c100e600e760765843ed08208676430b01890143e8ac7027d083f8238851285f3a19e11c360e5e076783b6c08e20512467fa18603494331c67fc1a7040d435ec0de8100e19f50401447da2f9d0cf08bc6048d0140112d406090208233a90dfc8cc706ff01da467fc5b790df80e5a03aa040c4b6dc386c1cbc0471143d040145f3a1298129e27ee11f68be7472d01d500ec805f24677224680c121402080288fb45f3a1298129c094f07b3a332c143e8e5e439821bf01bfc0e5a087f224684fdc33bd1a4e422e0d3437ca0b38063202ab12e585e7092f8463081a822b047a857d2459423d41a783564232c115e42860982139a0ad0206a1a3e2f6a125e869a0d650dfe1cff086602180526924d6206a0cf08e27438b21bf00e04073603aa03b58153c85f14296017a867fc11f111ee845a2ce9063218fd0b37056705a3431f419e119dc8676434301a3867fc2458483437590d3406d406d7909688068cfa83790ce783810eb3837a226cd0d341af213f689fe44b30caa8200a37e81cb60410420e020dc4fdc329818cc1a26153c8a6e19ff06480bf50bc619ff046c0909060646e7a34dc1bae18f21c3e86fc1cbd0401480b823dd13348e1f42591092883708f78b2f0400820022f9919de8d7b0372017e918ae12a7138d0be64677a18a831e42ccd166c1612169615720958265a132c8d3a1ae5115917f70de7469f8d5a82f0048488920c7e8355047a84cfa4564189e2fee0a6c047009390400447d258190a78160d0b1ca1028087c087e077b04b5d0d3406f025b305f248688cff86258bfb88d02356d1abc8d5f434d034e81a7e0dd603780372c1bdc0ce7433a2476417cc8cef431e218a80d020cfa432c01e182fd42f58242423ed0cf0853605370121119fe871643810ed6872f2397d0e6086fc06fd837f81cb40768087f21401200c05e002a4111a820022f990948094a03b90468121b41aba08008be64affa1010101c0bee05f9152285f3233bd2bac15e20af60573d18ae0bea05f7818f12ab08dd6437621a681a740d570479a11e911545556080088fa421f021f81dec0806040584da42a44914b250b0400447d22f9919de862a0ae7a10f810fc0806040584da4250c548a08008be642a802028101e05f602fc14e38200223e9235c08f3423d256b1115408ab02430243826d2155849358206910960426095b219602b6895ba434d15b68677a1bc00ce8868127110cef437a126d831e2375d0dd88d37069d035ac22ac095f2b4104004677a55cd2b12159d0a7804a9819f495504a74220a8105c09b3431e2410c6bd4100111f48be6429d014a4252e1240091202419265a0927046381190103489a7041784c7c0bf4863c496b06e4862f826acac3427ac33a423e917cc8cef4a78055bd0d340d5b06bd81b901be4090642fd22998124e092a03188271d19f486121a3515564ab4853c02aae0cef46cb01bc01514867445339191820022f9919de86840aaaa1a681bb606f0033a227ac0c040c9a44578556124d612854212081a8aa2949a834d15558911823e91ab60d7b04832299891ac19d10de086f1437921a681a6e0d3a06ad81be00d98128b1515040045f3233bd101c080f0a99a18a819ec063c46eb21bb10d340d3a06ef0355c0de408f349568ce7820022f990bf491ae03722372911e6869a069b8212c119608ca021201bc00d7c0ddf080712ac820022f9929f685500a832100111f48be64677a1024087c087e077b023f80bf491ae08ee01b911b96847a434d034e80d4c06f006f5819d119f48b4b29950781293514fa18fd0cef433a21bc10de2869a069b81bd00df00d0a19f5078129c7128d1baf0e5a472da1bf01bf60e270767839b820f04a3a0d1233fe11f486f446f721a681a7e0d9606af9451853309068677a32381a0c0c8f0a2c08b28200223e917cc8cef49b7053250814043e043f03bd811fc05fa48d7047700dc88dcb423d21a681a7406a60378037ac0ce88cfa46470323c4594100111f48be64a4d2154429248af7436821b450da48da646d3a1a681a6e0d3a034f034fc1ab606b606bd837780ddc06cc037601ab01bcc06ba0479a11e919ce86744a4f8241914cc08c702320249c1514866148eda18f109ac265a19de84560455832690d0218f208008be64677a20690d32917b434d018a890ec100117cc8cef47ff82a7c0aa20552077703cbc0fa407de07dfa1f800fc20fc603ed24f4127fc8c8b0a33a51c02710869a037a033e914ce147602940a8a86cba1b311a6e0d3a03770355c9c3433bd0d020c8e07dd21744241c845409b902cd87dbc23e919de944f464703418191e14580459011e90d548d57434d034e81ab606cc28a308fa4353235390d340d3706ad8365c120c8a66151508fa4677a510819f486f446f721a681a7e06aa03780357c11e693b419cf0a67047d233bd283e869a035501ae01b2c0dd60378023cd1514863c4673a345819660cb2026b026ac132c1429469d035781afc1400120d08fa4354835bc11ac897f0493813851afe8d3f06d90b33847d2356c0d6c0d7b048325038254c863c491121bb1124e08c7069d04039138c897f46b91399847d25000151486cc469d0355c1ae406f20479a339d124e11db44e3226a84cb426ac0898271a11f48674437821bc50de48de7496aa1a681a6e0d3a069f811501a9e0d5b06bd81bd00df006cc03760356811e693e3048322998124e0a8a48da863c847d233bd08fc045604870243c1f748a8a42e88299c0a600cfa446b234290b64063007dba2aec177c4c1619de93c5033a21bc10de4869a069d01bd00dd80c7e482f126d847d233bd1916138309cc04ec50d3406aa06eb01bc011e6905e0673a33e91bdc8d3f06af82419118e0464262308fa4677a356c0d6c0d7b037a0241919f48a66082f21bb11bb48d3a034f0355c1ae406f206cd023cd19ce8a8a44938476d138c89a7132d08fa4677a4e210d3406f4067d2299c20bc86ec46ed234e80d3c0d5706cd011e9121c2a2a0d540ddb023d211581156326a19de8c8e034101a041f748c7e42e88375d0dd88d37069d036b81aae0b17023d23edd08a80abb05df12f8854521a786cd416681dbe07860200242e840d42f990be80bea05f5817d817dc12cf08c8045ec11e6847a49a2a100111f4880b046582328265a890e09a5819d10de086f1437921a681a6e0d3a037a01be00d98461e17cc8646030104bd0254c131119cf0400447d22069087c087e047f04770266e864903240472d116486f4434d06a68677a19d10de086f2434d034e80de806ec067d218b831e41001101608c625cf0dfe0715107886fba1bf90df80dfe03aa01da48344192412b64bc6247e33ea26168646097a0339d2622863c46eb21bb10d340d3a035b035ec1ae4099623b70cef467d219851bd48d371bbf0c4b160d0400433a24bc51bce882e069f92e3897f841e021fc8dfe074783a5897cc389d1c5486fc06ff01d241d1e05a116bd05b1495821d25207c41e20de48d3a037611d9833a218190de28d371b9f08fa4677a120014cc044c08ed8cfa847d246f448342be9224631fa1ab411ea1a6e36ba117c12120d4c06f008ec067487ff822c917740a4f1a15128523ad10d819f50d7b138d069a1bad06f046f3a1a681a7e0d5b06ad12c58200223e9102c04500228812040f38079e24c7119d08d50468023d41bc10de4869a069d0497c8b742f990c080c06033a2452863f4366c0de00aba45a586748673a309d0de0869a0dd10dfa46fd870e887f216c51bfc3a5a11944aae0cc2339e119619860d341aaa115e08ae1935084a09c30a67031e237591bb4869a034f0356c1b3411a015150528120d0484454f24404713c323c67d42c282c8c488c6adc18f1229419d2118e241a11f486ae06b5824191156257e200c2a7a1a6e0d7a135f08fa4533014e8120c890f1a15127805f3233bd19ce867443090196009c48d7b435f21a681a6e121d46f511918677a1bc10de4869a069d035ec0de806ec04e3218f114ce063119f50d1a19f50cef434ca1a710d340d3a0378048751bd64652235c23ca233a11aa08d008f38677a1a641ab606f406f9046802354047a48ca223e919de86f14379237991a6e0d3a034f01b380d980da608da024190928092a054521a1019f486581a3504941515081a44630906891f063c834d06f48677a37590dd8869a069d01bd00de40cfa432c0ce7849389c6840d211901154241a08008be64301018101814122408bf048892438081a421302bdd22de1b4a0d32869a243b121d434d0356c2340117011e70dd60c79120d09080485d0d3406d022ff08fa46ad84680120c84940545246b4366412781154117008f50a7e090502cdc63f410011bac8dd7437621a681a6e0d3a06bb035e81aae04d0023d220a826c4100111f48be64677a17e90dc88dcb46e721a681a740d3f0355036581b3606d006ed81bc01abc0d3e033a2468022fc08f3423d246d0120c8494046302a2910348d0604f5822bc64d4299c8eb4271d196625fe22e22f9a0c90064911650be644e3235ed0d7c869a069b837580de00dca22e70674430105fa85f3233bd0c04064608e28cfa86590d1a8533818f1138c8dd6434d0d7b869d01bb08d5c37a867d42f991ab68d5e434d034e81bac06f006e5917384d589c68200222a808ac081a455d0109857bc46a88c8434e80da445fe166e18fa19de86aa46aba35690d340d3a069f81bd00dd80de7232b08fa424f024ec483433bd1ab68d5f434d034fc1bac06f006f7018f119ce8674432c01a0467d42f990d54914e45f32356922e08d3f03010379c33a423e919de890e048782a2914ce0cfa4323110c859b8afa8200210c410ce206a17cc8699469f21a681a7e0dd60378037380ce885fa4301063c86aba34e80dd818f20c8c33ea1a74372e0d340d3a037a01bb085342f9d182c45860d58869e1b4d05fa432406748306068984cd2139909b413460d3406991035096a025a0a5e85f3a267d0c2c266a0800869c06b90425440d42ed848b413a878341b902fd440dc4cd417e90d341b9214ce33ea0c78911c0de5065a0bf50c8e0ce90b0a0b25069e1ae711410de3069a0de106f0434d06c6869b86dc830d04ce8633868986ff038a8242437f8388c2f9d185406140d2506784713a1c590df80702039b01d501dac0a9e42f9217c50bc2442611f68937088422a790bc20e7242f921c08757415f10dd88d3a0da505fa462f0c7e84cb231f91ae48d3a0dd9103e090908fb433c238a81cde0eab03b4843f9090885f1449b82f5c153c868819ff0e6f153d062e1a150a9e429c0cff83488cff847da19e117ae0937067fa2a791d9e86fc0e6d0dfe1d570bd719ff0eab03b4840182f942f9d1d640ecb05fda33ad185433ba0d30040145f3a17c90ea88eaa4755a1bf01bf60dfe075781d281d960cee4675a30a817f68aa7055505ae847d212200912342a0a600a2a0a150cef482f0422c63f434dc0d7c13861b968d3a1bd708fb433c2389c0e320ecf214b0ecf437e075485f3a19e11d1c0eaf07678168417f69066067fa327c19dc8bbf02d723b291bf61d2a08028754482821bf00870043a21230be64677a1a652164422a17cc8cef46ada420d0d34062a20470be74607018286774299c270c36791b3e869a069b837581bd4105e21210484467fa236814e412720800900511f50d3a0d39040047ff82abc105e05dc122d0b0e0b0905300515850882c20b2f84b784ca86fd8eaa86fd8e5b837e037dc20842f9919de8c7a431f218a80d2833ea19de8699434e21a681a740dd606f5907c8677a356d1abe869a069f837581bdc105e067d21a5031f441984cdc23ed094004a209090e27471521bf01bfc07640759041986774387d0e2286fc06ff03b3c1d5610060be30c9f17f70be74627031285fdc23e919de848119f5069403170c7e8693863e85f3a1d511d5686fc06ff03abc1d960bfb46250cee847ba11f108dc045c08210be743aa23aad0df80dfe06fb83abc0e22072205fda11f118941037133d0d371baf069a06eb018c863d4225c40d41bf0713c17e910348dce469f8d3e834d01bc0673c100517ce898a030b010411076267e123417ca1896267a0df80dfe06fb81c440820846e11ef0401437f01c44082088db11ef06fc1bef0dd618f505190311099685278289c545410050dfc0711047ba11f111b608b7082108fb4390239190df80700071381c480908846c11ef0a67138f0631029489b384c38410862f89b38298029d813bc27ba200219e210348906434e234e86af41a581a5e33fe

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20976 25071 == pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20976 25071 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.sepC 24 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 90, 110, 113, 144, 169, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b45 b55 b56 b72 b84 b96 b103
