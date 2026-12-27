import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 738238467)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 4496351235)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9329238147))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 79187223900077411688054791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))))) (.fork (.fork (.fork (leaf 40133315338247) (.fork (leaf 40133315338245) (leaf 40133852274697))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))) (.fork (leaf 1187857) (.fork (leaf 26939175854093) (leaf 44531361898505))))) (.fork (.fork (.fork (leaf 44533509398543) (leaf 26939175837705)) (.fork (leaf 44533509398541) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))) (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 99516071190661) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119307280490633))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 1335331) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 55528357437477) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 1368103))) (.fork (leaf 25841275035655) (.fork (leaf 30239724199943) (leaf 56628540203047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 56628540137479)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128105521160359))) (.fork (leaf 128104447402121) (.fork (leaf 128105521160357) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651596) (leaf 103915460059301))) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 103915460059277)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 103915460010125) (leaf 130304812884133))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743823)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 131403384971431) (.fork (leaf 131404458746027) (leaf 105015105872015))) (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 35737416572945) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 99517816152213) (leaf 134702322573477))) (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702322458773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 100617327796375))) (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 66524816023607) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 68723570745373) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992417901101244610) (leaf 137220976660575446774595718))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 57729796874311) (leaf 57729796874309)))) (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 119310502125705)) (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 113813212455051)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130306960629901))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 122609439695047) (.fork (leaf 131406606491851) (leaf 122609439694991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 1712209) (.fork (leaf 44535523123217) (leaf 123709085573325))) (.fork (leaf 132505178595533) (.fork (leaf 132506252353743) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191138355015999682)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 51132995625029) (leaf 64327672045651))) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 1761367)))) (.fork (.fork (leaf 52232641470535) (.fork (leaf 65427317907539) (leaf 65426781003847))) (.fork (leaf 47834326425623) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804653084887) (.fork (leaf 135804250415303) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 66526426865737)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 105181121531399715726983244)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 105785658228184424664186910))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 141302345490649) (leaf 141302345474265)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 6913040483) (leaf 7181492323))) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 64328209031237)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 65427854876711) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228))) (.fork (leaf 110016824881924623630434348) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291503)) (.fork (leaf 61029808201775) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361578709332567638062) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 141303419363561) (leaf 132507192074449))) (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 149916247450678124873580752))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 68727329169461) (.fork (leaf 139104933028069) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 151125025727869210456785108)) (.fork (leaf 151125025727869210456654004) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 70926621139061) (.fork (leaf 66528440393833) (leaf 66528440393785)))) (.fork (.fork (leaf 70926621139049) (.fork (leaf 66528440295481) (leaf 70926621122665))) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905641238713)))) (.fork (.fork (leaf 136905641107641) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 8523849851)) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8255332411)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732019293) (leaf 68727732019261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260103) (leaf 4276487)) (.fork (leaf 4309255) (.fork (leaf 4227337) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4227349) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4325719) (leaf 4342103))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4260199))) (.fork (leaf 4276583) (.fork (leaf 4227433) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4424077))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))) (.fork (leaf 4538783) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424153) (.fork (leaf 4522457) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4407791)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4555263)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14228217940))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483))))) (.fork (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825761358)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726)))))) (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 16308928564) (leaf 136351522422836))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))))) (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 13825957966)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955086458956) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 13825171534)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37716295688)))) (.fork (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39327498320))) (.fork (leaf 39461732434) (.fork (leaf 40401535092) (leaf 4964915)))))) (.fork (.fork (.fork (.fork (leaf 5046879) (leaf 5128809)) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599)))) (.fork (.fork (leaf 5456529) (.fork (leaf 5538459) (leaf 5620389))) (.fork (leaf 5702319) (.fork (leaf 47518786119) (leaf 48324190793))))) (.fork (.fork (.fork (leaf 49129595467) (.fork (leaf 49935000141) (leaf 6177513))) (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6595163))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7fe07ff03ffcbf0063b2626d03efc0fc007e143f103f180e540e56074903a4c0ec00761079581e580f500f5203eb03ebb1c641ff81ffc63a831d0227d80e740756078d01e59c6aa1e6a0ffc0ffe074701d780f2807a607d738d547db41ff81ffc0fff2fc018e281f7e07e003f0a1f881f8c072a072b03a481d26076003b083cac0f500f5203eb01ef977303f1ec6b6637d31c223ffc0eb4e37ec68f07fe07ff983a8c4a687c04587e347afc02f29afc00213cc698636171aa21600c6e42f2903ff18a6d15a58dc6bf00bcaac69c5f8031b41370913ec0e37079703ce90bc13566bf00071e078d03d4c0f60858602f04dcd87ff83df80e80075a078f83cfe6aec1ff81d3c0ecb079b01eb81fa4cdc2c1d56347442798d30c53e8e8e03af01e500f4d370a178c0e9603b103cbc0f5535760ffc634343b1183a87e541ff8bf00633a449301c581cd4075603ac01d7b134414510ffc60ea3129a1fa00e5c0e5e074d03a6c1d940f3303cd01eb01eb407da07db01f90c4e462a642b211328ab0e07b847c738bad099c04d0028e028c80a3409f330e3a17780bb40b6e46f9a37d90d5c06b106b781ae81b6c06f6038201c201c3e0d7e070d818b9c5500c7b7158030cc1934064c03ea214991696853405078282cc5c0877e47cda1a191a1c86580659819a81a9c066e0673033fc0d2208da446da22a8116c881e94832ba0164b027ccc59e07fe316838ae4c5b607d4429a18b191be686ae03840317dc3917b7e186c0b6e46f9a37d90df886ae035881ad00d740d7e06b3cded83ff62cd83ff18afc0c5c87084357035ec1be662c303ea387205e508b8bc58162b905b72176b0fb58ae45b758ae4385c86ae03840317d172d8ab20b5087fe05b78177816aee1e9426901dc910ff8802099c61c745cb0177816dc86fc435a0359cd6bc2c9817bf024a207c61dc027d0317d0c5c8b9602ef0b6e83ff18a641d340764079981eb26e142b48c5066286314498a30c51e5a3b44fb01ce81e35370a113c0e76073dcdc28527039e80f19370a1c540e3a071fcdc2839a03ab81d65370abf000926038b039a80eac07580767a40f8c3b8299304d50b49061c2a5d45a05a1ac41c177e320ffc0ffe2fc018995124c0716073501d580eb0076043b223b3d15a57e121ffc6253712bb83a81f7e07e20395039581d240e9303b083cac0f2c07a8c48707fe03f401eb00fc9893a0ffc0ffe2fc003f4dc1d43f1e0ffc0ffe312081f850e540e56074903a4c0ec20f2b03cb03d480facee620ffc60ea0397039781d340e9b076503ccc0f340f5a03ed187b9c40485d202df0315cc42a84ce02ed02db91be686fa46fb21bf1207c86ae06af81ac40d685587035d036d80dec070406f5835f81ace1ad7046d2236d90524a130613a2c985a5c1ff80bb40b6e46f9a37d90df8903e435701ac40d6805642ac381ae81afc0d6707c72ae801f36cdf2b40309f304d3e1e98535017c87584a8dc466b219b11966065c068d0345dcd5430d818bc8708470ba1ab80d680d5b06bd53ec83ff01ee18994103e226ab6f583ff02558161e594603dc3871c207c61dc062fb87741f1ca39d4c3d055ac3b7337a0e15260243588364c1b7e070a062f3873416dce1cb45cf82c980c8414df05334deaafc001841366c2db94cfe8b9f36b507fec357051443ff01590ab0e0f8e70d2a147051b8aba0164b0335919ae866c55dc8ae64579a0cb3065b0197018be8c5e468d019681a2e338e30d501f51c34e85811f370c3606198e8645b741ff8c1e63e6e080087fe15dc9535c57322bcd062fa31790c10061430b902db917160c37061b030c80f1487d4463da14d0164c0c1f05a5a3e6d0efc8b2e02c0983e95e508a5b1d0c21a191a1c8658065996538195e0689034603498197c338e0579a2add116e08bf04470235d080888aa0497882a8200223790a2885a843ff02dbc0c200c1e05c3817000efc8f9b463dab4fc45800c8e0619819300c340c9a03ea22d2d0f148526429a01604163e0b270278827fcc1f4e105309721b211b2486ca43570357c1acc0d5b06bd81b400d7006bc0d6b811f911b488db42440b249116e09170455022d91336881e049d8273d0a2c2ab50ad7a1718736004044657a19600ce40cfe96b10400446f214510b50863043ff03ffc09608967449d86b5d10b40d5b435821ab80d620d6f035d035f8116c047e446ba12d8091008b704e7a1458145e2ab51693a56bd18d6852e02e30e6c008088caf432c034fc0d540bd30c8306804340a1a090cb00cb3065b01a181964068a06998346f07a416a1bf000b576258834c952762a3a671c040042d422b280a680a8b45472e8600a5c5ff316af0fff2fc0026a8c0d08ad2056703dec1efc0f7f03e1039181c8e074003a083ad80f200f3f03d003e1913e605e00587982b10b5838d0155218314c18c86ae038081c2018be8c5e45cd018010c84b50e1ab6ae3611bc8c3205f5831790e108709438521ab81abe06b106ad835ec1b2e0dfb036701b7070e43a7c4207228980a24049a023f225ac087012fac134870147032381d0d5c06b106b3037cc0e18070a06dd02db918be8c5e460f031ed1934318f0a4d6081304701801c11e89363049a18d969fcad1018be87085d155f869c870b6e85ed817b016dc8df346fb21ab80d620db603840386c18bc8c7b464d374f828a23ffc133c076c7038a1ab80d900d9b1deda17b0126c06004258213280990318f12fd0df3038602db90bd8093603002e8a80bf03a1918bf08de47ff97e00bfee60593026a217c08f808fa07150391d1cb40e5b039918024733c23791ffe5f80044f023d811ee071403a0a3a5c0e9807503004875287ff97e00c0826023471f039e81e3607a047a783d581ebe60090f63051447ff97e0016cc05b405e3031dc0c78072c074b01ea816be0c7207bfa3f3d89d0dae004f9817800e028e065bb921ab80d62099e038301c289f2c8c5e42720620afc017ff1c0368eaf03ce03ced13e605e042375f80300a22dac1fac89f302f00ae652c9d8040c01c873407475a3b871581ca2d1dd7e00c0108ebf076301da10bc0d042bf00600342f00407d1f7c40fabf005a3b47df36e0913e60def531206f887ff83dec0f840eb603c8299687ff97e000b005ff0532f05c60202221ec2ae57e00bf0408de6fc017f9508f80e5a072d81cc81cce8586873d5f802ff122c3c7e7d7e00bf025f802feba22780e280e9703a801d490bc005866f635f80179517e00bf705fd145878e66afc017ee4161e07b0079d01f780f620fd603f501da08b98c43902d437e000f74c39a45650ae80592c05d2188f82a3d16ae8a5b1f3f5f805da305146fc002678bf5c5fa1476303d581f960fce6fd40770afc0038ac1c7c07300733238bd9c0009f302f0016180bdc259f5de83504afc017e750ed08586bf255f802fcc216180bc20fd6bced5f802fc901ec41fac07746f92439a84f9817806f62860606070965462dc149009f030e1575e2b4900b58d05a0d5c0dff17ef101e081f4dee85878fbe85878f3b831821ff81ffc0fff031097ce50b140c6a0727839480e8c0e8f075d83af81e540f4b07a701f591f5e07d803ed23edc0fb80f7a66e1032b815a409aa2f22a16006dc485e1080fa2ec817740df3437d237d91bee86fc43570357c0d620d66035a035bc0d7406c806d5836d80dbc0dcf037b01c040e080d6e03620363c0db006e10707038981afc06e6070d836a81bbc0d6704f902c280ad93a860ffc0ffe07ff97c85124c0716073501d580eb0075a43af01d810ec407644765832b815a45a3b670017c8d161d79a60bdd7a7209a809f2bac9051442d4218c10ffc0ffe07ff97b450b540bc605e38179017940634072b839680e940e97076301e601eac0fb203f223f2c18cc0fbf47bf33708195c0ad22f7d21338133c077042f704040bd385a7b4f6c90e7c80f57be10b017bdebdde103e080f813505a4830e15c680e2d4719a44a29c000f8b6f6f2a3710cd48b0e0585027c80cb009aa07b723e99bac886860565014d00ba42a3a13545ed60ea307b645daeaee903b830e7dedb417480bc20f6e55d002b29768416a10c6087fe07ff03ffcbd188b5603020302818160c67072f81cc40e9c0e9f03b303cdc1ebc0fba03f301fa10fc487c166e1032b815a45ea22f56a13c013545a3b4585175919c002f3342e94df7826a179150b004dd56f538e131bd8c17480bc22f2606292aa147b941451099c099e0773217b8bcec85e1080fa2ee81be68df66a5021ab80d6205f8036f0373c0dec070103730386c8c8431ee0ffc0ffe07ff978b913ec0e37071d039cc1cec0eae078b81e301e3e87940795a3cbc1e668f36065702b48bc885e70bceb379b6f6304d41a082160009a83faf86b75e6c03c72410d4a6640fa14fe5e456700026a8203e8bb205dd037cd0df48df646fba1bf10d5c0d5f0358835980d680d6f035d01b201b560db6036f0373c0e02070406b701b101b1e06d806bf01b981c360daa06b3815440bdc09f20d6bc0b3881f5db3842793565bc8005e10f1d0a7f04d50407d17640bba04f9037cd0df48df646fba1bf1207c86ae06af81ac41acc06b427005d858200214510b5087fe07ff03ffcbb628a4e0527814a00e3c0e3f039e039ec1d640f1a079fa1e980f5087aa03d621eb8195c0ad22d1da16009c0007a16eec2213c13e409aa19e5217480bc2101f45d902ee80f3c8df3437d237d91bee86fc456501ab81abe06b106b301ad0151486ba0364036ac1b6c06de06e781bd80e02070403620363c0db00e0e0713035f80dcc0e1b06d50359c161406864344319081e8c87a4432c0197018f6861106a701a988cec206e07772279a25f4bcd914fe0514458503d190f48d79e2edd213c013cc04f2077721e093ddc89aa080fa37cd0df48df6437e21ab81abe06b1035a01ae80d9006d806bf0359c35af726e0a8c86864344219600cb80d4e03534dcf84d50407da084100108dc87fe07ff03ffcba9c889e044f8114008a20e2a039a01ce81cf40740474703a491d2c0e9a474f032b815a45d734427968edbaa2855a0587026a813e44d60480fa2ec817740df3437d237d91bee86fc43570357c0d620d66035a035bc0d7406c806d5836d80dbc0dcf038081c101adc06c406c781b601afc06e6070d836a81acf1736135409f20743b7541160e5d6442e90407d207c8b0a2ea8a3a29159405342eb05d63977ccd608547302416d801a1ababa0a8e42e9206c82d421a191a1c86580659834981a64069105792311c185c15cf0ae544c40e850e7e42f0b6e3828a21ff81ffe5b362e1021600b4f484f0028d028d813cc04f22e11b74d8ba50871403a0a1d301d368750065702b48161c42ea1cff08de43ff03ffc10be047c047d0391d1cb60e5e4399032b815a409aa05874ea483ff03ffcba38881b075783ad91d7e0ec7076523b38195c0ad2af0507fe07ff972041fa4072e03cd03d681f6c0fca03e021df90f148b0e058501ee11f36db5a07c73561cb9ec8a4b065396d05168c070c470d2386d898606ae06af81ac40d7406c1036401b600d601ad72e44bdea84d382379b9aa2ac02e6f06b5c35b6cc490364236490d5c0d5f06c381b08b912046a422d022cc93a6840e423f2168808840a1f123f0d5b435821ab80d6206c106db035f8914c5cc511bd08de6e5b2356d1abc86b043570357c0d6206ba0360836d80db00e0e06bf1730d08c4047e42835106846f372e9095c5cbc1b59228f8143f441e172c48c8187708de4235222cc914c11fa35ae5c964358835dc1b260dae06d9037d81bfc5ca5023521168081c894e04afa26e826f4277a118e040e449b8257d0b9804ea02760274c0bc485be8fe13dea63d9372251b6e8d5f0d850d7e06c301b701bde0e1b24a7023790b4cc5fb059d831ed08fc8509a20d08de42310231c08d0047e420722c9c0a0ce36a1ffe0cae04d5171d518f4072807a783eec1ef68ad2058714b3ac09c3ffcb8da0f7f03e1039180f200b0e05854ed785691711116d4060606070303c18ec0730077f23c591f3cdba06dad1712cb8b21ad70d6db31241b26c9638fab0d5b46af21ac10d5c0d5f035881b201b5606d806bf074f48f981ae4423104eea79ea234835ae84ae06af227791abe1b62b866871c071f01cb037dcc682579a22c280ccc8ccf456501c990cb00cb6029a034c81a1ed44a70a485d202f0970b4b8568f32abfb0f3e5ad550b0ae1323dbd16140f9a602cd2c9a175137590ab5020a0ffc0ffe07ffdc16828a21ff81ffc0fff2db7213c00a3409e60279170480fc007e147e301caad15c1ff81ffe5b7f2e0203dec1efe07c043e10391c1d6c079003d0032b8b6daa65a11bc87fe2df5a2058102e085f023e023e81cb60e5e439902b48195c09aa19fa217840ba4101f4391237cd1bec86ae035881bd81c3737fe0ffc5b6d2df0a206c1c560eaf075f83b1c1d948ecea8fb07fe2de283f480e5c079a07ad03ed81f94077e43c536ea0b796db4143862386d1c3c86ae035881ad00d7406b003605ba183ff165184c3c07b847c736d687cdc2379195c09aa2dcf22da80c740c76039803bf91e2c8f9e6dd036d680f90dba805a722d3d16760b27023f235ed1afc86ae035881ae80d601ad7046db201846d41bd91bde86ae03588356c1af60d770d6bc94a87b9a1785bcd56e650e380e3e039401cb2d1dce1490bc25b8e463b818f089d08f6f6a6596b800f8cdb451f4f5b89479f36a60a160db5a1e8f101f46f9a1ab81b6c06f62dc106e86a3ec23791636058e0b4908de43ff03ffc0818081a02290229808f408f6047b81c500e82874c074da1d40b6da0caeb58d5b32b4f507fe07ff03ffcb6cc87414749a2b4874dc1ff81ffc0fff2dac81ef90f808e46226502b380f648f7647bbb6d2828a41ff81ffc55872da9a1d8515a43b2a0a2887fe2d9fa2b488994072e07c721ee11f368b072d1a21468592c20ce8067051445830b6ed0a3568d219540ca718f707fe07ff01f800fc28fc6039501e581ea40faea6c50ffe0427935740e5551ce0ffc0ffe07ff96a2cb5e00fd2072f03a6c1d94079a07ad03ed81f9407e143e036bf114940caa0653831ed0e188e1b470f21ab80d6206b406b781ae80dec06b0036016c400fa8daf3b61d07fe02c10f9b83ff16c15164e0f9b458381ee14aeacded6ab1a557846f21ff81694859c023f23e6d160e07b86d7c2575ad7a040f84c0486b1b5ed4ded4459296183ff167eed7941ff8159e07b845838f9b87ff03ffca8548fff065716b6518ee063c072d81d301efe8ad22a6636b801f4e85821f3508de4380a381da77086ae06b3016712af43ffcb5a2874807dd83ded15a4581345838f96846f23ffcb588840c040d01148114c08f603a0a1d4015a409aa29cc341087ff96af110360e2e075783ad91d9c0ad2a8fb08de47ff96ac908f80e47439902b48135433f442f0cde3846f23ffcb54489fb04ff03c6c0f20879c0569026a8b54a0f1e45838f26853f817846fcf57fa1ffe5a9743d023d7c0b620ad2081f16a601354104d68210b071e8f0fff2d4881f08532c8ad3155487b28569026a8a8fada8c18900f7382f0d80183ff03ff81ffe085f038a038ac0e380e3e072321ca00e54872c039721cc0195c0ad2b47709a67b6d04004237214510ffc0ffe07ff968d110be0430021881c501c56071c071f039190e50072a439601cb90e60040126e1032b815a45a380390b69451476051c04f916964207c101f518f4682458502b280e4c844c6048214d0174cbc460b508fff2d1db1a0915940897433323339199e86580659832d81a640d4e06858343c1a9620ce10370da640c54addd151f101e081f0407d2cfc29fc5e68101e081f580d83ff03ff81ffe54732bf8968980fc007e147e3039581d26076103cb03d4a9b241ff81ffe59fa43280292814960cae0653832a81fa40e5e074d83b280f340f5a07db03f280f808f8e463da1c311c368e1e435701ac40d6806ba0358037d80d8059fd03dc22b28b4002bcd42e910240a7d81f520ffc0b0a2cf387d4a26502c3889db51e60ffc0fff2ca083f481cbc0e9b076501e681eb40fb607e501f011f1c87fe04ab16781161407d46ba2214510ffc0a7f2cdc2267814744e551f37051443ff165180f708aca2cdc21338133c099f051d01dc913e459bb42e9102400fa8d9c903c523e6d803259660315365a0629c2528143c08ca0af486b5c11b486ba435e21ab81acc0da706d7837cc0d95435a57722bcd2ca759b7964bd814828a21ff8130c597545d301750419c8d324699a1a691a6cac96432c032cc196c065c051d0145814640672067f01a400ce806810354019f81a3e599103c521358143c4f7d6ccaa30687cdc100141ee84da4413093283ff166140efcd986672a830680fa88ad62cae222a86a0015ca0ffc3e6e08008630426c024cc141609ab1160014990a240c7b431f031ad0c2c09cb4273220f84a3414510ffc5640451d03e6d8032596603152314d1834077e6ca181e2971a80c2f870705a8435221a996a308658032e029a81a6406881d3c8b57846f2235d11b688c60d6ba356d0d6086ae035881b041afc047e450782c9c895c1ae90d7886ae06b30356c0d941ad72ba40967a265040f889db54be12660a0bb1ef051447ff9635c1ef60f7f03e10391c0e820eb603c801e801eecd8f242e9163e514fe0aca05d301750419c8d324699a1a69592c89aa032c032cc196c099e028e028e814640666066d834280d0c0696068d0351819ae0d1603b62ce38b1f604004237218c10ffc0ffe07ff827c8a9ae2c2603de339540a680a8b452fa209c08240897443f011d1120e8b1f02c8a2d2d0c620b2e05f38ab68585027ca735c3ffc550e1eca12940a1e02582149992c6364e1ffe58ef154487b2828a23ffc14fe5814456501338133c0a3a03b6302400f788b0a04f90b099203e8df346fb21bf10d5c06b1035a01ae81afc0d67a7d908de428a22b48b01809aa2c5ca2d9818ee063c072d81d300f8cc4e84380a381d0d5c0d6606bd81be0b1740f6f6ac822b281474409007d3a2c28a770c4db169f05e18349589345b502dac0c740c76039901d400f90d8af42f0d802828a23dcdb0288aca051d102400bdc0fab4585113810d6206b006bb827c835ae08da66f6a236d08c80d7b46bfa10390d5c0d66020c020d81b9e0dce5a5908de428a361c90818081a023d023d811ee0e866bce160456d9ed81445650407d133c0a3a06f9a37d90e6c86ae0358817b81b9e0e1f03730386ca940855102fc031ed164c05087f0f5869463d0394c1e9e586a07b5b0438a0c2967a0bc35fd2b0ca85e1203da38eeb0641451b0c0d81444cf028eac2dc1c881e3c0eb3079f1020a1adc2379821c584a44fd827f81c760eaf078d8df9d203e85ee06f9a1ab81b360db604bf22578dd0cd04117645830440b0205c1c94901f4565102400bdc0df3437d237d91beed4a0472721ab81abe06b106b30373c0dc206f0070d837788071025611bc901e29f590bad0a540a56052b814b00f448ed7646382b28812005ee07a5218090aacc4e042fc02c9c0d620c7b43788383c1c3c86b403600bc7e02ed4e5ea3243dad161d139a11bc88f6047b95e7073fc410d2cfc1748affa8b6a05b581cc80ea007c844d515ffc1ee68b0e12cfa27c9bc348339ab88b25a135457f8472d81d3013e4e14aafe8407b471d839deb064394c0e9009f2716f08de43ff03ff81ffe055a2be722058102e0866021a011f011f40e47472b2396c1cbc8732023c1561c195c051444d50cfecafa285d205d90178485f4872245f91574d133c1c62682e0c7b5724b4d683ff03ff81ffe57b707bd81ef91efe07c043e101d041d6c079003d002b38195c2996458703ffc0f6489aa1514a2b9c13e54b5211bc851443ff03ff8ab0e579a42060206811ec08f70749a1d301d368750065715e701cfed79e2ae9a1338133c36cf439b22fc80bdd54fe0ba409aa6d9f09aa02f0b6e283ff03ff8af1a8f1b07a783d491eae0f5a47af832b8af1c8b0e9bb750a51e7d07fe07ff15e011d5e0ebf03b0a3b1c1d948ece0657151f5161c42f01d6707fe2ac7358d41fa4079a07db03f28ab06d74342908291c14940a4b0653832a8168e0c7b4386238691c3686ae06af81ac40d900d9b036f0373c0da206b006fb014510ffc574a42e9113b4ac80899e0d6b81dc9aea48bde049b0257d0984894b0439840e85b7212980b94099744afa12e812ec049a284b2b424d6b82599126c049a15a78b6e858707b8828a21ff8ac8c84ce04cf0267c0a380a3a028b028c80ee48b0e03ff01ee1add285d2058501f51a2720f9b6b6735a5c0d488d4a4353219601966065c0335034981a740d4e033701a801aac06882b6895c48ae2a88872b8c02db952f4178a0bf4544f45cbd6368a55053750bf42dba080085a8431821ff81ffe0b6f05ef02df816ae8bd30617014d8ad4cb51842a3211280a5c0404441d15bc9163e17304200211b90c608b320324811d117268907441f02b78579416990dec8dee43570357c1ab606e80207221cc559c1ff81ffe5691058501f51a27209f21d1e83e6dad2e56ce4352235290cb00cb30335035380d400d562b689593cacca8b6e45b78bd3859702ce80b455b3218a68c2b9e7704004237216a10c6087fe2700a1a911a9486a6432c032cc0cb80cdf069301a880d58066e034881a700d1056a605aba17d014b60c172b3302a3d0a8c8c6b4224029b80c7c0404463db4961894c8576047f46028200211b9185c0536057722bcd6a308546422502b780a5c0ada02022241c08bc11d21a64869a432c032d80d4806a8897d063043ff03ffc419c8ba602ea034c91a66869a432c032cc196c0d3f035201aa81a8c0d5a066b81aa017a605f404f902c28747a07d447cdb5995165c0b3a02d11599818d6c383031f018a118f686180386312990f1486ae050782878a70430ac64b5593c16dc893615a108b00acba14ad0cb1a2b88237218c10ffc04880288811d10a4c85080505831ed0efc8c8e060d11124635c12980bf4544f4a90a1b410a22178f435702348c6641ff8161c07b86b2021748175758fea9a951da419c869a465b0335c0d5028dc1037027c84876a1fa25402b1e11bc8cae2b0c22c6c0b1c0b1e063d03ecc1f7608f32b10a17b86176904346f9a1ab81b9e06f602ab215282d2414511ed6d61b2ae9a1338133d3e0e0ba409aa29e6935a846f357f113f609fe079901e70ac060f1e6b05026a8ac1685d204f938c5a9cbd3dd828a21338133c37e743b52407d17e4474a14fe55ff426701785bf3c178413e4de5685d43c7a11bc85146adb22d6c0b6055d22aeb21338133c0ee745f9017b80c04870143812381da99686ae06af835981af606d00370037580d840dbe0374036e8161c09f2058513ee5141e047e459d8497d110e147f69ef55d442f0b75d87b9b4e5ea10c1748ab9e8b0eab790f735067226a81a64869a432c032d819a60cd7146e156f54b3e870143570356c13e427f44d6bad84aadd9532d2cfc2c281f56c4aa04f909c9943f5560d89888bcb02f302f3c16b404d4227421c050e048e0743570357c1acc0d5b06bd8361c0da00dd6036101b381b7c06e806dd01be0ab3609f270b3051442e902c38ab20899e03b8b102112bc095a27dca28f9fc4c3dbda72f52160ffc0ffe03f001f851f8c079607d7542283ff03ff8159605660fc307fe2a6215348aa7c86500290829281496554546570329c195407d4463da1c311c348e1b470f21ab81abe06b1035a01ae80d9006d8035801b501bec06c015e6a174889db55829052045a14b088da828a21ff80f70d4d444cf01458146407724d6b8236da1ac08da445501e291f3688b72414818609062877e4c0c03529183409cf4659824ec19ff54360ffc0ffe03f0b54ed17f405fe2a50101f83ff03ff8aa7552527b2d52860a2887fe081f101e80fa8d50c4267028e80a2c0a322a9754d899bd547983ff0174889da07b844f9141144c04a61e43c521ac40dec8f9b430c120c50d600d7706c981ab830300d4a4d6b8236d1af60cb3046d222a819fe08b724148273d0efc893b060d0aaa84dbd53650a400a460292137844c04a61e435881bd90d600d7206e38382c0d5c0d9703861539d0ba454d44268825ac4af6a8d82a77a2f7816fe04c1421d021cc45b42db9a9d005ca05cb137c1164c0bdf530328d8184d07fe1eda01ee1a9a8a0ce469921a690cb00cb606698335c51b844aa139328c5aa6b0987913e48e760ba444ed03ff14e5c3dc41ff81ffc0fca43f0232b8a99604d489d108de4380a381da77086ae06b302ced2af414510ffc0ffe057395265099c099e2a5ca3f290fc08caea77708de43ff03ff8a94207e143b922cd8a89885210653832a889860c7b4386238690d5c0d5f037b01b1016948b27023f2221c118c247ea8fafe721be68df6435701ac40e020e1b1c6e060283ff03ff8a9268b3603f0150883f0c1ff81ffc548342f302f381f9487e04657152110ba4548545378158126f8375aa8c83dbea77096461ffc547c6a3e8f6e50ba405e1a8e90cae80f507fe07ff151403f0c1ac01b8e135b89af07fe2a3207b8aa3207b683ff03ff81ffe084f26ae81f800fc28fc6072b03a4c0ec2079607a903eb87c141efa0ffc0ffe07ff94fa0a87c0fd2072f03a6c1d94079a07ad03ed81f9407e143e021f511f1c8acb059b02c28a8935132094c05fa092f952184f909879a7e4980a14940ca706551130c18f6870c470da1ab80d6206ba035853ec87ff03ffca85a8ca60657019500fc00fc6072b03a4c0ec2079607a903eb80f7cbdb967f10c7b87ff03ffca84207e007e3039581d26076103cb03eb80f7c84d47f3908de47ff950091636058e058f03afc1e9e0fb307dd83ded0fa287c4456902c280b4886f646f721be10d5c0d5f06b3037581be606e807038aa0c16dc8bd702ab22df92cfc3ffca7d28b6a05b5831d80e64075003e123ead0f908ad2059b02c2813e40b4e627021bd90d6206ae0358035dc1af61ad79bdb0dcf500d402184d553cc82d422b28592c2ba0188f82a3d16aeba7945bb832bd8010196a11bc8fff29e62163818f40e5303a403afc1e9e0fb3047983ded0f888ad20a90b41840becc37e1ffe53a529e003dfc1c8e0eb603c801e800f788f76458502b394cb42b48a16053b747d3a1f1989d08b0a059b0b578703c237985d453ad44fd813f81e4e8791459b027c8547e2d3a85d6c35b440b039391c94901f459b04df06f9c23791ffe040c040d01148114c08f603a0a1d301d0c85661b71309b813e5424a11bc87fe07ff03ffc15ce51391d770b6eca6f8840c040d01148114c08f6047b81d051d26874c074da1d401d0c8566065710ba8135409f22849435b83ff03ff81ffe536e478d81e811e9e0f5247ab83d691ebe07a242b3032ba852c1ff81ffc0fff29b081f800fc28fc6072b01d840f2c0fae03df226a9fc0c1ff81ffe5354471d83abc0f208f3203cd21e7015a40cae04d5027ca0cf54ab9195c08de47ff8255813545343440b023e81c8e8e5b0399011e01c948ad219fd942d21cb427c80a2885a847ff94b5116d606060607831cc0c7407c243e422b481f3ccf3c289714c6940dc865206a72353d0d5086580659832d80d0c0690034b01a901a4e0d3b06a301a68a63c0c524617148f45abc1001870685362910d23a828a218c19e7686a446a52352d0d4c86580659832d80cb8066a0673833e80d000d32069d01a881a9c0691034e01a100d100c6b430514bc90a140a3e028f30e1c0a040efe4499813851b5686d643570357c1ab607029e7104006974a14d8a47485464297010112ba604a19ec9040042d422d5da3e60a5b02a3229b80808d2584575815d8a4e20f1667b233c701dfc8a0b04998db3509c2cdce1b6f0fff296714b251d6c8ec7056942eb87ff83ecc1ef68ad22830b85287ff94b101efe0f7645674f9b846f22b4885d68bcb02f302f3816b40b5f03e3313a10e02870243570357c1af606e006eb036f80dd03813023f22c9dfcfc1ff81ffe0fd2072f03b281f6c0fca03e023e3912ac0acb04f914510a53ecf3c1f37040042d4218c10ffc512e291994948a3f20f9b679da1a911a948d4b43532196019660cb6032e019a819ce0cee067b033e80d000d3a03510353819fe0691034e01a100d10523a0635a2d5d17cc438328f30296c0a8c8a6e02023496115d605762937345c5139c892f135707fe03c521358a08ad261678e01df9134e0a0b27bb34085129c0b3a347507fe03b921348a4b8892f9efb063045bd231fc13673df60800863042b922b7d104c0c7e16f5051442d421ff840dc865206a72353d0d508f9b432c032cc196c0686034801a581a760d46291d02d5d2ed2c383052d9127d15d6151a0ffc0536061701519a2e4852e0d0c0bea820021ff8a3b644a8290e281b91a9c8d4f435423e6d0cb00cb3065b01a901a4e17694629214d80a8c852e02b701011107d0e8a0800863043ff0314d0d488d4a46a5a196019660cb603350339c1a4c0d4e034881a700d080c6b68fc214d80a8cd1f907cda14b80808883a0ae9820f8094207724579a1e29165c5045450f1a3a8290d1ca82d421ff816ae860907cda10010a288630452d947250a8cd171453701011128c8826050b0db38573411b90a28850a028f30e1c0a040504025a026ac08e8a55f4fe505a846170186016aed1cc428a21ff8145e206e43110353d1f368cb32234019d025141ff8a3923e6e149747069e768a5b035221a990cb0065c067381a228c34291c194e0caa063da1c311c348e1b470f21ab81abe06b1035a01b040d9006c4036881b600d600df60360016a10c6087fe0d6b83e6d9e78512e279da1a911a948d4b43532196019660cb6032e019a819ce0d3a0351035380d22069c034201a2018d6860a28aa946111276096644afa125816fe0b6e45c582d5d14b6517102a3229b84a3c10010b5087fe28b181dc917d4517205aba2dbc14b60b6e42a3212980bf40a6e04cda1011110ca6560a6c2e4e0800846e428a218c114b60b7a42a3231fc18fc0a6e028f22b9908088a1771bb08de43ff13c703430877e440f024cca20c040e44afa11f910960442059d891f8200216a10ffc061406170186016ae878a45b78296c16dc854644a7829b86d6484044463a99583ff034c90d348658065b01a9019ae06a8146e081b8a25d44be195e865a465d21960196c0cbb035201aa01a6e206e8b6f4f3b1f3705144318232380c620651061586060871a44a80629a1a911a948d4b432c032cc196c0caf0665819a819be0cee067d034981a6406a206a701ab019e60cff034881a700d40068427bfa1590a19c852105250292e882c11f9164e9e321ffc0fff04ab143dd195c07e007e3039581d26076103cb03d481f5c3f7a0f7d07fe07ff03ffc1fa40e5e074d83b280f340f5a07db03f280fc28caa063da1c311c348e1b43570357c0d6206c8036c01ac00da80df60d6b83e6d9ea605ea2868940cc0ee4878a44a50257d12cc893309bd4022828a2286ca0aa147a0a2887fe2862a2558135404d203b9341681436147a11bc87fe07ff03ffc12ac50b028522205808f808fa0723a39591cb60e5e43990392986e2b6cf42fb017f0177512ea0ffc0ffe07ff81cf81e3607a047a783d491eae0f5a47af90baa6edc27c811bc87fe07ff03ffca122840c02290229811ec08f703a0a3a4d0e980e9b43a810ba86d9ecdf8203f051443ff03ff81ffe503a450d8147913fe507c284001f800fc28fc603b081e581f5c3f810f7d0f2607ff83ddd1f3d41e20ffc0fff27a9817aa82ad416970b28bba2830a2f2c0bcc0bce063b913a10e0287024703a1ab81abe0d6606bd837580d840dbe0374036e80df0380f0a4d08de6175b0ba81636058e075f909c02d241ff81ffe503c02f503e6d0800846e42d433be90be20b57452d8305c0a8c8b7a4537010110822082621bea2418573498794c0486f6435881ab80d600d7706bd86b5df2f41ff889583e6e0ffc4feb07e903b281f9407726805211b90a28850c028f340a008e8be780240826ac112c983a139705a843ff02cc8117c0c964579a17202fa423794b08052646db236dd0d5c0d5f06bd81c300d8406ce06df01ba018f68b2605ef816991676047e5c71210e854780936284b051443ff013580f148a1e04a513df51f36cff044ff828a80a4cbe7846db21b71166406ae0358832591ab60df306c9817d135ae0b8b0842095f8237214510a3ca5860287047487ff03ffc9fc207e007e301d840f2c0fae1fce07be8eee901f846f23ffc9fa888fb075781e411e64079c0477023c818de38c5482f91e4828a23ffc9f64863a05ad81f090f908ee742f702fc80c04870143812381d0d5c0d5f06b3035ec0d840dbe0374036e89f7289ff051f014790a193d9211bc85264288811f9164e043a1a1d1425828a23ffc9f34850c028f227fc9f3e8bcb05e7831dc1efec4e84380a1c090d5c0d5f06bd81b386f0825fa1ffe4f8307bd83ad89daea65a1ffe4f9627c183ada7c9c1dc50f128a1e9edb0fff27c183dec0ed88f7643c22a65955020bf2050f025289c2414e7492e8126871ac266e11bcc2eb42c71044c3e24113975ce226e0ffc0e9b076501dc90f14877e44a5024cc6d9a8db6436e21ab80d620d5b06c986b5c4afc1798179e44e843b8a1e250e02894a035701b404cbc1ff81ffc0fff06070303c1fa48fc643e121f211dce8f16456902fc8129405ee04edabef4301414518958096a27a4014794f48850e052d854bd0a8c8a6e08810400423721451140c279b423a214d8166405464579a14b8ef0d200428a5126428a418a918a68c2e8707051442f7018090be00bf20773b3be89e140efe460d0d6e451b84f1c46a72353d0d508d52432c032cc196c065c0352033dc6b7806780315212d0145e262a08dc85144318281b8897c8c6b4352235290a04065806598f65119f40cff050d0285808e884d64b0b09330505813851b5686d646d721ab81abe06b106bd8361c1b2e0dd606f70367812d710220800846e428a2194418560a1b0629abc98895006a446a52352d0cb00cb3065b019a819dc0cf6035601a440d0804b4064b21479098c898a4244820ec08e88404422b024180a5c054642ba0570a735a2b486d7c8bb205dd13a909d9c8ebe07a74ec7a765a3cf985d41ec69d8e8e6b0759b0bc03b44407d1be686fa46fb237dd0df886ae06af81ac41acc06b406b781ae80d900dab06db01b781b9e06f6038081c101adc06c406c781b600dc20e0e0713035f80dcc0e1b06d5037781ace0ad79d430e5221cf30ba8391411b90c60c642063da18449ce2858c058d03a3c1ed487de43e821f290fdc9ad707ebb19d81fbe8ef643f8230680fe28fde43f923fec1fcc8ffa07f3a1ff00fe88ff707f523fd81fd687fa03fb23fcc1fe44e0007c3a29e80aa20aca029a01fb11fb48fdb5ab58feea73681d488b989ad78b9d42ea073fc679828a23ffc1ef40e4703a083ad80f4007b247c321ef11eeece3944cf028e80a34076c672a83dd9159c4e03270906b5e717410010ffc0aca029a10241419c8ba60699234cd0d348d37432c032cc196c0cbb0343034681a8c0d16065d02a2d671c052e0202221ec156e855c45978be787ff8b6ec1eec8ace27019384835ae4e1b4357037cc0e19389e17e40c0647032edc10d6204a606c98966a71203019526e78521c0ca7f4435881268126c0d93020722db90950259a0d90070104b32259d180e8c0642e102fbc5a94a5de1ab686b046b3a40410d5c06b1035a01c041c3606fc0603217d817de0b6e45eb0c7b82e90a751540c2c1db4cc156a26242d39169e8b260725a31ed80b20b3a1c95459111af0f8f43e723ea915942ba002c0814d0547431ed167455725326967e11bc88db5ee688da85a7a1bd91bdc86ae06af8372c0dd0dc721c968b070e450d9b436721ab81abe0d7b0386401c82950295814ae072026e607a2a2620f66830201cc41d3e076607af113107c7c81ba25f4357c36b413521adc98790dec8dee43570357c1bac070c03741231c511046de0b50863043ff03ffc109e4d5d45e302f1c17940e57072d03a5c1d8c079807ab03ec80fc88fcb05a983df9195c0ad2028a22558135409f226b0217480bc2101f45d902ee80bc00f6e46f9a1be91bec8df7437e240f91f9c84281d7721ab81abe06b106b301ad00b000b0a0657a32c90d7406c806d5836d80dbc0dcf037b01c040e0806c406c781b601c1c0e2606bf01b981c360daa06b383e990f98865806599190818f686a4033a033dc0c224676077d226b8183409e6031523149145e0a3a030a01860128e078844c5014400ee0894a13b71ed90ea30cefd463425588b1e45a625644d5784d502b499dec23790ffc0fff0233135111636058e075f83d3c1f660fb647dd83ded195c0ad204f9026a80b4cb8bc61bf051443ff130d09a4a8a4a0525832b819540ca7226d21fa01fa4072e072f03b280f3407da07e501ee118f69f641d7721c310d5c0f9b4364120a913cc04f203bf27e683c5414510ffc0fff266e83de81efe07c043e081f081c8c0e47075b01e400f64baee66152214813e409aa0657a32c90cb48cba42c002c3c161406580659832d819760f8643de23ddd0cd00686034801a900ce00d27066b81aa01a6e1f64146e081b86692cac705158279809e40f76477921e11159c4c490fcd2ab0091120d9246c9a11a91abe06b104599274d0dac06f4036e037bc1c0c059654d10c0783ff133591d5e0f3203cd21e7015a5308213e4051443ff132240fd00fd20397039781d9407da07e501ee175dccc2a4429032bd1964865a465d21600161e0b0a032c032cc196c0cbb07e9a1f511f368668034301a400d48067006938335c0d500d370fb20a37040dc334964d3828ac13cc04f207c721df90f148acb04d38237998922ac022c587e69911206c846c9a11a90d5c06b1022d022cc93a68d8706eb01c300db8040e423f21688164c0c7b44a70287c2deefe3e13540ad22641131fd1c560ec7076733ac842f8396c0e64ceb211bc8514661521600161e0b0a2621930f50c080c0e060781cc00fb80f7347cf23f591f56baee4fb202148195e8cb2432d232e9905486580659832d819760a36051b828ac13cc04f2033401a180d2006a403380349c19ae06a8069b83bf91e2caac026249222408d488b3023f2287c09dca8c91b5f0d7b46bf21ab80d6206c803581ada839601f9816b40f6f63d4a7d907e7c8ae967589ed90ea311a0912cc855a131c8bc21a8641ff81ffe0e3e078d81e811eae0f5a47af82b48195d16320ffc0fff260e23abc0f208f3203cd21e7015a40cae04d5027c8833eb8c46fd307fe07ff930451c560eb6476383b291d9c0ad20657026a99d641ff81ffe4bb707bd03dfc0f8087c2072301ec9195c09aa1d77227c85772239d065921969526a8cb3065b02b380ce00cf7066b83dd951b84bf146bda35f90d5c06b103584ad2a5e2a1ab81ab60dea25ea235dd0d7886b106b3038180d94096644b3a24ec308c851447ff82538129604a803c221db116dc899e043f828580b84098e42f80600846f2236911b6a39346c92364d1abe06b1037a01b7094260b4b4485816597e2241b211bc86ba0364036d811b488db44b3a22dc96ea0b4b4485841b109182e850a4d07fe04f912eb914960cae06550329c1fa40fca5a8708de43ff12bfc0fd00fd2039701f681f9407b85d7732b64085008520657a32c90cb486580659832d80ce40cfe03380346819ae0d1603540a370671c4b6a46ada1ac10d5c06b106b781ae80d900db6037b0386c4c0488da446da2b2c116e0f8e44d38259d08344b7505a5a2c98164e0c7b423f222d9144c04de0a4d046e446f22cb812342ea7023f2149911fc050a023a221f848b414510ffc4b0942b202b2c1f1ccb1707e9b2cf07cbc08da446da1e291154482903bf213c448b2051443182269c579a2b9915a728e4d18be86ae06c92364d0c100dea06af81ac41c1406dc250982d2d164c0c7b4613a323816de0c6b4281026dd096c24ca0d748d77435e235e90d5c06b106b301ad01be6070c06f781b281c2e0c5e462fb2c9416968b26063da30c816dc8b8704d3896783ff02cb80c980c7b460f02db9186c0b9f03ea225990a6804d2055ba21fc3b941ff83ec84a77435e235980d944982428a21ff813cc04f203bf21e29134e7e6a0ffc26024358835dc11b488db641483e6d4d6e9f6495a308de456912bbd0e6005b0256c826a8473a23d245a722d3d90500b27023f224786332149a518c89aa05e582f3816b444e851ce92b6447a48701438123819905006ae06af81ac41ab60d730361036f80dd00d778ecb0d7b46bf21ab80d6206b004f90269d5a7426a95a7414510ffc072e0824b20a913cc04f203bf320183c54174a56342b2a4b1414510ffc0fff249801fa01fa4072e072f03b280f340f5a03ed03ed81f9407c043dc2214c085008521d77232bd1964865a465ba32e913e406580659832d80cb80cbb03340336c0ce40cfe068381a180d2006a40355019c01a4e0cd70354019f81a6e28dc253aa194014960caa06539136918f6870c470d2386d1c3c86ae06af81ac40d6806ba036401b600d6006c0253ba1600161407d447cdb172d145609e6027901df90f14c8897bd5051443ff4a018237223790a2887fe250583f4d0bb405de058782db91be686fa46fb21bf1207c86ae06af81ac40d680acb035d036d80dec07040384037ac1afc0e1b06b383e397cbc08da446da1e29116e08aa241481df909e20f9b6516228bc14664a4105a5a2cb812344a13423f2134811fc46030ee5046e446f218c10ffc0b1f059302c9c18f6847e464710ea009100c6b43ea211d10c1c05810483a2b99136e886e30a5046e446f214510c6087fe04d39284c16968b1f059302c9c18f6847e464710ea009100c6b43ea211d10c1c050202c08241d664604490a3d08de5753824680a4c847e464f022c8556c16860a2887fe10371264493904a00130121ac40d600d771f2f4984846f214510ffc058005851269c8b9687d447cda3e39145609e6027901df90f14c88924f2a2c9c08fc8a1f24f421ab81b6c09a76d9b0df3038601c4a4d34237993a6046a435d235d91aee86ae06af81ac40e1806c206f78169916740b3b063da11f9141c44ae11bc88b3022d011f9143e0b3b02d321bd90d5c0d5b06c39528828a21ff81af686be46bf21b010d5c0d5f035881ad00dec0e1f0713037d81c3c499742c002c288b9687d447cda279809e4077e43c5326980b4cc9a707c722ce818f68a0e05efc4488565497282d4218c1164c05a2063da32380a200c6b4305031390c280c2e064fa2d5d0b945f3e0a2887fe130f03e39159449819315051443ff0159015960f8e64b9126200efc89e69305051443ff1260492e2078a4279120a87cdc1ff81af68d7e435701ac40d7406b0046d2236d08b40f9b420722c1c92c404640fa907fe92e109a792d90580058503e6d92c41f520ffc0f9b4583925880fa88b0a24a5325591aee86b10db905a84318214d015148a5b05aba30b8189c860a02b7031ad165e2bba929486ba46bba1ab80d62070c06f792531164c48c818f70b4b62fdc949900808de835d235d90d7886ae06af835981ab60ddb06ef837a81be6070c038801b288f64056c063da28380a4c9390050f82db90b428b9705cb057e828a23ffc195c0bb205dd0178013544905456903de81ef60f7f03e081f081c8c0e47075b01e400f4007b247c32407d75dc8df346fb21bf10d5c06b1035a027c80d7406c806db035f81ace490744f3013c81de4878463d947bc87ff920a87bbc14511ffe485c42950295c1c7c0720078d81e811e9c0f4f07ab83d781ebe0f3e43d8a214c085008521d77232bd1964865a465ba32e913e406580659832d80cb80cbb03340336c19fc0686034801a9019a4067006938335c0d50067e069b8a37040dc4860426c123151af686c0435701ad01b6c0dcf070f1231c18f6c8c80783213ca42ec1441b66c2f68164c155a11bc85146436a1600161445cb47a523d1d14560518027903c19911248a5023521ae91aec8d7743570357c0d62070c037401b701bde48a6023f22c9c2352855662fd9108850fb6cd823722379115408b3023f21220143e0474423012230912a09074435017b8141609332a730630458f816400b4c8c6b4597030ac0af08adb189d0df2435a036edb66c11b911bc85a84318222dc08c4047e447f011d108b0487746238305c0c140b574635a14d816642bce0b508c4e461702d5d14b60572457502bac122c888f151508de428a298090d620d77046da236911660f47423f320a908c404f21e0d05144777a279890543d1e0a28c7a923ada2dac0c08060606070303c0c740c76039801cc80fb80f7347eb2214c085008521d77232bd1964865a465ba32e913e406580659832d80cb80cbb0334033f80d2006a4069381aa00cfc0d37240292058905e0efe44f3482b858301860629c1451903a0f16427903e79160f00667a16237a11bc86dc46dda1ac40d680d7706f90236d11b48b4e4459a1caa3ef236d90db886ae03588356c1aeef97a0a288d7b46bf21ab80d6206ba03580236d11b48f9e45839006513cc04f2077f23c5908b472060a28858005851172d13cc04f2077f23c598fde8d7b435f21ab81abe0dab036c11fc1147c04e24270a11a012b4277a8fc213ba8fbc8db646dba1b710d5c0d5f03588356c1b5e06d606bb8364c8f983dea44eda11a012b4271a11bcc7d523e42356d1abc86ae06af836ac0db11f3a11bc86c846c921ab81abe0daf036b11f306536149a11bc8a3e050f8803427151ec88f7886ba46bb21ab81abe0daf036b013b913bc8a3e04ad04e1846f211a91166045a023f21039143e094e0accaff382934237908c408c7023f210390a0c09370293213a84afc23790a288fff02da02f2c179c0c77031e01cb01cb607e607bfa3dbd89d08fcf4429810a010a43aee4380a1c091c0c8e074657a32c90cb48cb7465d21ab81abe06b106b3027c80cb00cb3065b0197019760d5b06b9835ec1b5e06c206df01ba01aee0d9306dd01be00cd00cfe034801a901a4e06a8033f034dc8eca858005851172d7f3e89e6027902c9c1df687895fd5847e846f22d3911b688da5f2f0ba9c12343f0f0465ae004293423790a28863047ff91c35102c085f0219010d008f808fa0723a39480e62080b03912399d16dc885302140214875dc8df346fb232bd1964865a465ba32e90d5c06b1032c032cc196c065c065d81b781b9e06f6070d819a019fc0690035201aa81a4e06a8033f034dc40dc471c05a7a2c7c164c0a660725a31ed68268b07200ca32380bd005182e610514431821600161445cb45330392d0a3034134557217a017b40b1f063da3238b9843ffc8dd20f7b03e0839181d6c079003d923e1910a6042804290ebb9195e8cb2432d232dd197489f2032c032cc196c065c065d8a6450cd00cfe034801a901a4e06a8033f034dc0b000b0a14ea45cb828a31aa5124e04940495838ac1d5e0ebf03b303acd0ed0885302140214875dcc2ff4657a32c90cb48cb7465d227c80d908d9246c9a196019660cb6032e032ec0d5c0d5f0358819a019fc069003520349c0d50067e069b836bc1b96070c036b036f80dd00e0a06f7838184c048580232102c2818f6861122e5a279809e407544755a27190a20046813b50b6e46f9a1be91bec8df7437e21ab81abe06b106b301ad01ade06ba0364036ac1b6c06de06e781bd80e020704070f835b80d880d8f036c038981afc06e6070d836a81ace468120cf840f90b0009f2233f3173889881c9211bc8b1b02c705a6a33983c78207cc642063da17b80c048bef800d45fb2300afeb0a554214c085008521d77232bd1964865a465ba32e90cb00cb3065b0197019760668067f01a400d480670033a0349c19ae06a8033f0347c1a6e1ba1028a240f98bae851a051b028dc14564642063db173d0a2889e60279118e08bf4c634030882c280fa0077a631e1110a300c2f68164c3f9f430121699157c15460c608608030511891943416a10c608c0a06058c4e8237216a10c60c61f062721820182e060a05aba14d88c480c7b4647031ad162e058c15dd0bda05930fe7d0c8caed60aa3046e446f218c10c280c470617030ac3c6a09470635a18f818f686112300826b81dd4851002772276d116e046204a5011f929548ed2447f02cb874e6887f048b0474a2fd852a9144c0526464fa17e1febd17d046f416a10c60c5d862f2a302c185717c60b3c0c9e206d847e846f218c10f940ef34785a31ad7bd48462031f011f92954c07d18f705a8431823139181407ca0779a3c2d0ad43dea4231022dc29548b2e0af10b0a1f2705a843183174518140c0b062907ea85851172c8b98855a02a8c0b4a2620f928237214510c60c5ba59a4b16d9162c058c03e8230680c548c52456fa28cc0c300c2e1b69a0f183e5087d01f26c4c618a7046e42d4218c166928b16058b8163008e21ba843e821160182e057045aba1508185c2bba11bc87fe07ff81030103404520453023d811ee071403a0a1d301d368750065702b48135433ca44f90407d08d48df3435706ba853f91328161d160a1354cef61ab68d67435701ad00d9006fc04b32259d129e6bea0ffc0fff22b3a292814960cae06550329c1fa40e5e074d83b280f340f5a07db03f280f808c7b43862386d0d5c06b10364037180d600df62276ae8f83ff03ffc8a04455507e9039781d94079a07ad03ed81f9407c0481f098090d6206b006e3913b626bc3ffc8a92454d03e10391c0f2005e104f9316da29d23c6c135409f289ef08de458d83afc1e9e0fb307dd82d3d135405e106f7a4c6d61be86b105cd8371c54dd143c8a688f5707af816c47f96cdfa8a5c451a45b5826a80bc209f25b6f05b405e582f3c135405e1227421c091c0c8e075bc32357c0d620d66029101b381b8e06f802a722d3d155413028a1a903e1301214900d6206b006e39140d1c5605b20826b3bd842f826aa275c40f84c0486b103580364c1b8e45034493816c8209a698a2087135e11bc87fe02290229811ec08f703a603a6d0ea009aa02f0b3af83ff038ec1d5e0f3203cd21e700bc237861bc68e31186642ef8176c2dba1cb6073202f0b3ac85e5817983014237916360e53075f83d3c1f67134e11bc8d7e06f782d3d169c8b275e3f07fe032b032b87e9c15395d42dbae17660bbb16dd0b4f437b237bd0d5c06b106ad837cc1b8e10437b6907fe07ff82b4c159e1f020b50c392204104d4888306c04d2121ad0164c0e1e18f706304629a18a918564f9a16dc8df346fb21ab80d6206de06e781bd81c37062a0b5087fe02eb22d5d41d234fa89304496892f08ce5fbf88cf83432e17c344423790e188e1e435701ad00dec06c05da7046e47ff03ffc0ae48adf424005928248163e8cd7c4768cd7c48d828a228a814560a2e05178286c335e440e61c1c484a241a30ac0c3043831adc911a051b8206e21c3aa9083154100108dc8514579310e342d781769465b019c4881cc38745030e9a423a4100108dc851442d422d48185c441c579310e3411be043e050d02259086d00d60800846e42d421ff81a9c8d4f43542354d0cb00cb3065b032ec0d0c0690067b835180cb4069a0aee8336817cc0b5744c72296c087c087a02a3211d108088aeb022b057282c806418318218f8164c06464635a18221bf41850627510e0161c443b060327b643a8d0e7e86964398203f0a7f5e650bef02fb02fc887f40c7b4386238691c36870e470f2d3590d5c0d5f0358835980d6805fc06cd81bd80d880dd70358037d81b3406c005b7225ac16ff102208dc8514600c8572488288cb6066b8aa9e207416a10d3435bc05aba30b80a6c5cba0a288cd7066f019e80d0806a85ad308de5fbd825fd12fc8873023f228f8081c8b3b022101699123e8aa60213056185ed02c98878643ee0f0bb0ed90e02921b435702af81be6377916dd43e521eda410d0a940df343570373c0dec41870aad0d7b46bf21ab80d620dcf06fb02db916fc14b2455f0556a1e7816990dec8dee43570357c1b2e0df30367025ac16dc8b7f684f08de459d82af808fc850921e4104185b742df8272085564388a35986e9c1c311c368e1e5a6b21ab80d6206b4037b0387c1bec06c005b72bb589c84785d0a10070143812486d0d5c0d5f059d82af81b7c06e8038807619871cfe7e11bc8c330463018b908fc88b3184f05a8429b02e4857950cf1b4b4217c1c540e6742f0435b873301d461adc37cd0d5d0bf20c424338459d10d561b0418c118a6862a4615c08385c3064683332333d0cb00cb606a70352d520c14510c6086840354191082d4218c10c140c1710c38c6b86158c4e8237218c16b7228dc023a210f8112c86665b632196018560d4e18d708de442f8219808680e2a21adb0d911abe06e8070d031ed17b40b26812b06e106eb8d3f5172e158a86b4885f071510d6d17650bea6794db3e869a884f217f90d2c8682301a0d908d93435701ac40e180e06063da2f6830150bc08686901f46f9a37d9207c86ae03588373c1c36470e180c9dab0ea301c050d5c070c063da27c835ae27f4531c8966a195830190e028e06435701ac41ab60dd606c9841e885dc101e486a3696a18b22a7c864886ae217e30bc1109f0c061be6101f44938125085e0884f04f90257d1b2686b106f7838180b4c85520c0542f9442782ec885f44301435701b801bac0df302b022b19203e884a04938125014fc89f205850257d2ab488c632c706c8217e2249c092809f212bf101f60c6903e840b11a4a17bb04e883d42ec8177442f005b7237cd207c86ae831b0e2b039a42eb85ed02c982436180a80f4895604d5104390ab44175213da14a814ac0a5702db01c800e7c0f1b07a7816b86b8436be42e9027c816140f4747a530a95164c0b2702d110b2d0d5c0dd60386078502b0436d81b9e07012162831ed17de473e11bc8514470d238791abe06b406eb81b000ac08561423f217c0209e85fc043b8246c155e8526443502259096c0a0b03332333d1dde8658065b0279819dc0cf61ade012d04c5d0a0d16760b3a2141023791af60d9706d981c3008fc8c7b45ed014240aac86e846e92374d0dd48d5f0358835980d680db703810382c0e220d9f0293218090c8c8bf20613225ac75d2289e84fe86ae06e7817b82ab437580ac085a642fe1581846f309b91636058e063d03afc11e6135a42fb0c37d0b4c901f54bc86f6a0c31069d124e04940495024ac1cd60eaf04070102416bc05b21b5f2174884548b3b059b01688167408de44f9108cd17b442384357035ec1b5e0db30383011f9187605092121818090e048d5f036b036f80dd00e0a03880509570dc191a17e40abe211d2357c1b240db704afa149911a4da6e1b7c06e87f3f06de06e781c047f3e8abe0c0508de463da1c311c3c86ae035a0366c0d803f7b08fd412044c31077d091041f9459301d710bdc4200435701b201b5607010382018090c220bef063da38691abe06d807070145113e40b0a04afa3ae9187608d3046902778138c0eab43aa213c8142c0618060d0572418a4be785b6006a4846f236bc1bac07060386031ed17df079e243605a6437b237b90d5c0d5f06d7837580e0c070c0367107ad17de05fc743508de430122f6818f6c1d5051302b1d13e40b0a0aae2245c13b430fe088c196309f0052c0088841ce099222b1d83a614b1037002c2853f42379164e0552023f2dde83014237917de05fc20e422c98164e90fe836408de44afa2c2811a41a4202d3211f90dec8df2435701ad01b5e0db3038301c301b760c3b063da27780a120a270a4d052204f7016990dec8dee43570357c0e180e0a03880508c63dd06691cee41a304f9384b880fa37cd0d5c0db604f91ba19c2ca6e85203ea9791b6d36be45dd0407d1be68df6435701ac40dbc0dcf037b0386c831811c3093b952182fe02fbc18f68b261fcfa2af82d342379102c047c023c0daf967f60bb208d22407d0bf80df346fb21ab80d620dcf070d8427a04ac23790a28899e209fa1638167605a2059d1051082ca8816023e01c616d7c8bf205d911a4a0aea125012540eaf040702d7820a211f21d4d08de60aa227ec13fc0e770477031bc6fce905f23a708de5b5f2407d1be68df6435701ac41b9e0d7e070d8470d0bf80bf2055f015610e6cd0620a540a570827817b83afc180a826e8a56052b8413c0ac085ee06eb295583014237982264131440b011e0821e1c6211bcc12644fd827f81cee0eaf0477023c818de37e7482f9521846f2daf98240411e44779043c39b4125020a24aa2203e8df346fb252a90d5c06b1037b049dd1c3605a645931054846f23afc11e60ede45f91521846f303e881d28b1b02c701f111594410261750df3435701b781b9efe7e0a28adbb451d01468812085ee02e90486c603c23790a2889fb04ff038ec1cee0eaf078d81e4515940b0a0793ab6ed1474051a1bf3a174a048414516d7c85d205d902ee881ba87a25ad522b281474051a2048358ea05882c2a06d41418293427c881acadbb20198f9387430392880b08eb706f9a1be91bec8df7437e21ab81abe06b106b301ad01ade06ba0364036ac1b6c06de06e781c040e080d6e03620363c0db00d7e03730386c1b540d6702a886b5c0bdc08de5ff40602828a226781474051a2054a3add159440906a61101f46f9a37d90d5c06b1036f0373c0e0206e6070d82c280bdc0602604ba17e018f68b26204ac03983b73024476d42379086404340ab105080c8d0aca02d4218c10a680a8e5a8c01a1918a6862a432c030b818560d3206a73dc783048c6b84d50407d1bec86b1070dc01b828303278293426a9b7142379207c101e203021c311c3486ae06af81bd80da2070012ba29878169c891e02cf012380bdc4061424a024a80b6409aa0301226585fbc407db85500848064405a4b3f057c457d2232830f417ba02bc2c1e019c3adc80fc407d124e092a05af016c8209a89aa02f081809808e8bef063da98791bdc8d5f03673427875bab6ec1d74a6024358836fc0dc406ee0378900e0169e86f643570372c0aa2fe7e164c0c7b42b63fb5820226488ce34c47d726c1451099c099e1a08217b80c04901f4753217e018f68b26028402d3d530409270495097e84d709db86e7a1ba10d5c0d5f06bd837b880bd003d80203cfa195e865a465d21960196c0cbb035201aa01a6efdf20bc2de727f60bfca1fd78dec50bf805ca20033fcb832c032d9fc042379209a8bba04f90404035ae0df3437d237d91bee86ae06af81ac41acc0d6f035d01b201b560db6036f0373c0e080d6e03620363c0db00d7e0373036a80aa23f9f459302c9c0b440c7b4308811f90bf0064e02932ff5c6a7c091f423101184081c84aa2df13fce04afaff447bd4091f421204aa823401188135e271a09bc0937122b846a881f104d82c00d041207c05fc02e50410c16dc8f6742df016080f68a602435881b880ddc06f102b60fed418f68b2602842981859b8325c0af88afb4213053e82f73faa9b712410d161c40fa187e84627bd506024380a381d0d5c0d6606bd837cc0df0101745870407dbd8c15590ab0883314cd0ffe07df81f880e540e9203b003cac0f500f5203eb0ee601f8ebe0a7f0308de42932141808fc844202d0128484cba25cc293415590c8c8a5a030402a3d33f218aa13e4fdea0d48a8ea08dcafa3422e38f79037369982f738e2828a23ff87c4a3e3842e90407d0bc20bb205dd037cd0df48df646fba1bf10f6c86ae06af81ac41acc06b406b781ae80d900d9b06db01b781b9e06f206f381c041b1e06d1036d0375c0de00e0e06bf01b300dcc0e1b06ef0359c71b8386a0d6b8fc250ac8056605fd82ff81f1485511f970236908d4ba7b44cf03b7d7e70849a0439820d8116404c2455921420595c2379081c894b1f98811f90a220441133708de4485810e9dd7c14511ffc3f1a046dae9ed14743f1f02072231c08c80f0f43e9218600a68351818a708de424d0e38808fc88c60b1308de5f878103908300836045902ac908fc8b2b42460322c2934237910140461023f2242c0908eebe11bc8ffe1f1f8fb817c363ef2046da11a974f60f8a5f7a2211c08c204261d74011f90a0c05264513a1938193c2b1e081c89377d2308de47ff011681166056c0207211f908c208da5d3d816251f148b3f053b8110815fe8ac7464b861e87ff01df17ce40f0f5f620236d1f2e8c1a1f69281b97d1e8d4e430c01961521c23791ffc0c1a1adc818a951b82a8507c52fa4d101408b65d740242812d6e33a0800846e446f214511ffc0fff1d3d83e291f2e8589460d02b9c6b7228dc1f47818a90d488d4a46a5a196019660cb6065781a380cc80691066782b587d32046a423202318081c847e440f023f808088474450b810f07b2888964280086f8200222a80ae4852e0202220e8081c841a04afaeba0255414510b508ffe07ff881b90ca40d4e435421960196c0690034b01a901a3c069a062922b58185e0b57452d815c915be88ae0b25046e428a2314d7b2886a4428093f0828a213907cbcbe594519881b91a9c86a8432c032d819fc0cfb026b03ff81f2e8589460d0232809b488aa08d508de446d2236d118e04627b97051447ff03ffc1f2e8589460d02b9c1194062a423521a911a9488aa032c032cc19f4068e067f81a441a5c04d6056b015c509b4850102810592828a23ff8133c0edf42f7018090bf0f01e0a288ffe1edcaf431133c38dc476fa1c311c36ab425d1e81ab80d620936036401ac016dc9ad702530966828a23ff809e409e60787a1df17c363d0c5ef02aef1c6e4407d0bc20df3437d237d90df886ae06af81ac40d6806ba036401bc80db00d7e06b386b5def7c14511ffc084f1eefa13c009e409e60787a1df113543de0480fa17841be686fa46fb21bf10d5c0d5f035881ad00d7406c8037901b601afc0d671ef522328118e0589148f040e846f211a908b408b30207211f9129c0a1f04afa26e84ed4807de86414511ffc3dc91ecb0f6e5133c0edf44f90f43177ca38dc43862f59c0d5c06c80380825997a1e259e08c808c60207222c823f43ff80bc2f71618d6860916af07b65d77232bd0cb48cba432c032d8197606a40354034dc78983e5e7b2c3d7504f93db38603aa4e9e23cdbc1c6c4f43171b8870c470da1ab80d6206c8038081ac01bec3d925ed08f67d1ffc20ce564b03e297b40f55e1ffcf4fe17e4e3661ffc07b649ad8f545228a894b04b3a129829fc103a149605247a1905145ec0851e87ff0f43171b8870c470da1ab80d6206c8038081ac01bec3d7842b4015980f6c8f8a5d3dabcd8683a1a110cb00cb60699035381a96062a59998c538d6b8ad097a1e259a109e09f21e862e3710e188e1b435701ac40d90070106fb0259912cebd0f47ff015a00f6cbaee4657a19691974abcd432c032d819760580035201aa01a6e33491f2f0ffe1ea0a7d900f6c856804f90f4317a9cabbb71b93d0c46530e3710e188e1a470da1ab81abe06b10364037180e000df67a3f0ffe1e9da15a00acc07b6564b8f8a9e9c827c9e84c3ff814940ca61c6e21c311c348e1b43570357c0d6206c806e301c040e0006b006fb0f47c0f6ca0ce564b03e290bdc060142fb02db9126ce39626b6114544b3af45871d88bd705b7212a00ba0e2e60b9c0b6e45fba14c012740a9a4539040e82f7024d83dec180609a8f42608b408b348b10ffe1e020f1181dbebcc845b7816a11ffc3cd51e7581ed979d23ced42b2015981f14ac9605aba29a87584a8dc466b219b11966065c068d0345c671cf36e3db21ad7256705680f6cb86c82d42ebb91964865a465d232cc196c0cbb068d034581a6e338e05abae3e11ffc056402b303e2910fe05f25a810ffe06ada75190d5c056802b301b200f6c8f8a5e652213c959c16a11ffce1a61ffc05ee1e3ca2e2c71a03c7a03db2f2e0797a85661e240f8a8f6c8301d1c0e8d6606dd38d182d42213c10a43aee4657a32c90cb48cba432c032cc196c0cbb0663819981a0e06a4067b8335c0d500d37146e081b816aebc9f0ea33c8987ff015900acc0f8a443f8226910d43c9004b321b211b2486ae06af8365c0d9c4fc608dc851447ff8ba35145404811e25886f87ff07b64180ea2ba44b323819095006b10207235dc08340937046da1df10b00c0de0ad0e49e1ffc0b6e46f9a1bf10d5c06b4036401c041ace0c074300215900ad0056602f801ed91f14887f028a2aee535ae3c4d44b32214808503aee449d832bd1964865a432c032cc196c0666067b8335c19de098e44c5aa370143404b4444d221b881bcb259e0a42c1d9a4c24ec5d1a896e09892e4d1f2f34d671e33c30442786b5d1ffc0d5b46b3a75190d5c06b402b4015980e0206fc03db23e29592c20ce1e10a16a11ffc0b6f1c330b579e14a356d1ace86ae035a01b200df8421e783a3c2043642364d0d5c06b106f98381876e22dba12cc84a61df28b6e85eb8f0540c008e0643588364c12ccbb6612cf05f8782720ce74f7093604b3a1b211b248d9343570357c0d620d7b038601b380db80c7b42840ef68293423790a288ffe04cf03b7d0bdc3b9e1dd72159877a03bdf1df282db9126c09674364236491b2686ae06af81ac41af6070c036701b701c0c38e20300211f90bf005114afd0df3437e21ab80d6806c806b3ba369de8818010bf03bd61d1e8b6e846f21444132438ce08fd09360d6ba1ac10d620e1b747f1bf30e0308de42d602fb8094c3a754380a1c091c0c86ae06af81ac41ab60d7b03680372c0e180dbe03740364c0aa2096642582537c081c842002662266d097405120288831ed08fc8b2a05330ab28f6c8301d0e028e074357035981be60dba1dcfa2e2c0b5838d0025302599109ee34671f02dba0ad02d4c4ea307b640934135b5af3051447ff032ac75d4884f1d7c8ee31099c099e076fa27cc0bc0ebae1ffc3b1103db2214808503aee4657a32c90cb48cba44d5027cc0bc006580659832d819760666034301a401a340d160354034dc671c3b651d758edf82f73a758380a38194fe886ae03588356c1be60d9305b7225991274e8d21ffc3b3f1cba21600161607d247cbaed543db234d6190803ff83c2e0c0647c5217c0dc3c11b90b50863047ff015900acc0f8a443f814d011348ab742ae22cbc0b3005f20635a40dd16ae8c1b0241023fc14b62b9a08dc85a847ff02e2c0b580b575cba21600161607d247cba296c764e856402b303e2910fe0534044d22a29156e8b7202cc06db481bc751845749ed902f702599180e8b9f025401c091c0c840e46af81ac4126e0837041901ba01c14070a0559a316d190c309e0ad00bbf027d01620721a28e34358838181c363afb05b72ec0418bc8b9a0619044205ffc1c211c2c86ae06b30356c0dc8ba8617ae053074c30ffe146e2335d09f40cb6032d026a80bc03aee03db21621cba4100110a40428080905ee748f05e075c505ee6d990bf2239f0400454722a3d083c04120809051447ff0e99d09e0051a051b028ac13543a7d03db2eafd0ac8056607c52b25857403aca1d198e5d116dcb8af45350eb08747a3b7e0b508ffe05b782f5c16ae8a6a1d610e91c76fc21fc0be439ae11370ffe0ea307b647560bab50787a6b5c45748966449d1a56828a23ff809e2077c424e22ba828a23ff875300f0f427881df135ae22ba449b82599081c893b16a50252c09500edf45b7237cd0d5c070106032785c0be038b61f153a9644a7912f87ff02db969ac0df3437d21ab81abe0701036c01c00180e8c064f0b8e3c470ca05f007c522fdd1dbe8aca030d0d6b16f70093b0a6f840e82b43a559c68052682c00c47dc57c1001151c8a8f4535aab784d302fb8300411b90ffc0cb2432d232cc196c0cf706a30335c17ccd6be087c0b323bc90ffe1cb88e93c0f6c856804f9ba5685ffae97018bc8c5f464bba198384238590d5c0d6606ad81b91c7a426a83a8c1ed91c360bc7816dc85886f1b051447ff0e85d099c099e076fa17b813e63a3d160f02db9126c27f415a1018010bf00c7b42842c1586f9a1bf10d5c06b403640359c35ae0967596d096684a5840e82d423ff817160b575cba2160016163a18429a07d2838421c250e148e1643570357c0d620d66038601b381c0c06ca0300212c10bf004c81a138c7b860f0c7b978485a882d423ff809f4399745c582d4812ac09aa1cba21600161607d247cba14d873be1ed91a6b08ae93a8c1ad704b32e7b81f149e174380a38190d5c06b106eb037cc0e0c070a05b722e1c12740c5b42072253871ec0620464b947f8200216a115942ab5188fab49d0b8c052e1cd80101173520c064380a1ab81be642120800846e42d4218c11ffc0fff02b2015981f14aab5188fab49d0b8c052e1cd801011195e8cb2432d2196019660cb60663819980ce40cfe068d0335c1a2c29400227224c8671c086f455b217b811fe04810597831ad7366893303be218384dbc9fd0568439a90c011791443d819990cb0068903460ce382ae418c11ffc0caf4659219690cb00cb3065b019981a340d16044dace3810fe0ab6476fa2cbc0bf077d21ffc397545858e2bc1f14856604d508ae93a8c1ed90d6b82599126c39384380a38191c0e86ae0358835981ae60dd606f9835dc1b740b6e5c68017d80ba0094f025401499081cb8d5611709aa1c912e340565ce52a0a2885a847ff012400922051c146e219a919ac8cd74336213e80cb00cb3065b019700d0c0660068d019680d340d1719c70e49416ae8b6f1c8481ed91ffc09aa1ca4a15981f14b8af15e68e48957322b2e17550ae2d5bc43ff83a8c1ed90d6b825991276392942c002c2c60be07d247c52e4d816dc8df3435701c04180e8bda67f3040047ff01298129e04a8076fa3c3d081c881e0202221e814dc08bf107f392255ccad428ea307b6578f42e2c7230858004d50e43857320b6e462fa2f5c170e0c1e13fa0b4fc300416a11ffc390c05b7237cd0d5c07011c8681ed97208967e1354aee60ad0e3b61ffc390703db215a00b10ba8e0b508ffe1c7ca15900acc0f8a588fa29a80b8c0a8b42ae221ec206e852e1f2f09aa049b22ba845584748326015e83104c53d0a9c88464ab50bd705ed02db96a2231ee0b10a4560e188e1b435701ac40e020df608218601852381950194ce382141e043a09850c7b43862a8ac3874115823a41950194c31ee10e4243e0bdc18060d600dc752c90886081d385b11bd0514432881858629ce2b8293427fc0a44cf320bdc9e2e11bcaebc45f5831ed0e18a5744357024789bdce14879dc213c374286dc46dd21ac41acc0d930703af13898da173834c0259a081c8531153538521f7d0aca6b590db646dd21ab81acc070c07039a8782c0305f846f214511ffc0c074380a1c090d5c0d5f06ad81ad81af60dd606fd81c300d840dbe03740bc780f6cb89144cf03b7d0a2205121619211f918f6849a0595386f846f23ff87108047e448f0246c1f2e8b07172183e290bec0ac742e83873846f223a870fa0c7b5c3581039095044be1ffc064e064f0326870e40f9745838b90c1f1494770a8804b0825401745108c259a08745096090804e0184d135b64430b2a68750ffe5a792c9605aba83385a78c47e17ae0bda05b7231ed1be6864e6a1f0658032e035380d4ca906123c091b158f385244fb01e501e5e37b15a08229fd299ce12d1e6e0fba03f30dec568208a7f5e6708de428a2ded514fe37f345b3816d0179605e605e702f3c18ee063c03d501f6016b40b5f12c8a1c050e048e064703a1ab81abe06b106b30356c1af606d00370037580d840dbe0374035dc1b7406f81c07814996326b7f60585011f91f4eb81303e32b6ed133c077144cd2110435ae27f4448b81039083411aa1676056045632110853f42379147c380107d3ae0246ff811fa11bc85144288824780ee2b7fa04cf0b6ec3e342379161437fc05a72247823f42c9c6874479611bc91a905632246c23f42379164e04860ab108de5be1a27ec09fc09fe075783c681e360f2a1bf3b7d386db2c3406dd41451133c076a42f70967d20200701438121ab81abe06d006f981b3812fc849a049b0103916dc895205f7115c8293236d91b7486ae06b3037cc1c0e0c07460322f5c16dc8f2645c5817d8160e2e430f2308de5bd8a2c6c0b1c37bd12cc85a4846f216006d7c8b1b02c730bb84a7025990842277e6f5e0f6b07b783c786d9e8580682105145bcaa26786f3c8b6702da096450ee28701470321ab80d620d5b06c984d6c228ab2da12cf25af1bc723d3c161cd0420a2884f204f30db803ddcddaa6f248a4e07abb76a9bc78dda91e34db8e0c780b0e51e10df3437e21ab80d6806c806e30359d747c1c056eee381a08dc88de428a224cc0980843a077da11f90a02048808e929830e030bd702981d7f835701ac41ab60d9306e3ae8f846f21c051c0e86ae06b3035ec1b7406f86ea907fe07ff8dcdd16d40b6b031d031d80e64075002d803f490f848f7345870135011bcb74e149221ac41afc06dc06f782d39169e8b27023f224786296149a13de05ee0603a1c050e048e064703a1ab81abe06b106b30356c0d700d7706e381be052c8a55905a7a1039164e08570213295983ff03ffc6e368e3b073b83abc1e36079043cd23c79161c292e42920967d0e028e06435701ac41ab60d7306f9835dc1b8e297512ac82db94b16103a0aa2155a11bc87fe07ff8dc1c0ffc0fff1b8703dec0f808e47075b01e805450a65a11bc87fe1b7fa23e9b80cdc090b000b0e6dc908f703a0a3a6d1cfe8b0e026a3410872f2dba43914dbf11ed68b0e4b3d07fe1b7503b281eb407b84587040f84c0486b103580371c52c8a55902072215c0a74054e42980b6e9b7322c3868208524525d218d42c001351b5f42c39474cd041161cdb3e0ffc0b6702da0396c0e980fca52c8a3dbd0f128e064587013d80d62a492080085a8420a016f0faf4daf9a084190028f427a94d1c237913d40a0b029321301143ed0620ccc8ccf432c032d81a9c0d4b67e7206e432c0d4e9a3c0d3b46c6085b102d902e2c5ebe1ed91b398da546d6207226d3509eb13bf36af471d369a828a2da7d133c259f4380a1ab80da0070c063da2fac11bcb69a44330219c0e3084a60999369a472901cc45fb4392a13bc289e6d30d052668c314e17d60c0644f92ef2846f2bf600bec0c064380a1c091c0e86ae06af835981af60d97036801b801bac0df3038601b380df00c7b459d016992352047e45130d41d173e1280493d8497c154c096b17d2214882604100111bc85a84527814a014a40a53071f83c5c1e96040203cf2d9510bec0c064380a381d0d5c0d6606bd837580e1806f8063da2ce82352047e45130d41d173c0b9f5ddb046e47ff81e8515940a8b4343234391a1e86580659832d80cd4068c0351019900d220ccf146e0bcc10a2887fe04cf03b5952748bee025301c0524ba06ae0386031ed191c051205f38266d10ee15720800851442d42d735149c0a4f02940294c1c7e0eb2078b83d2c1eb60402040381e7969ac1ed9063da32386c1235eb44cf03b590a2405f812cfa751824ba070143570361c1be60b6e449b0d431167435780ab61525828a218c1092004910249028ec146c28dc48032335919b48658058782c2819660cbb034301a900f6087a447a3233481a4e069806a982a2d18d6904143050cec0230411b91ffe35d503d0a2b281e8c8a8b4343234391a1e86580659832d80cd4066403488333c089ca9400437a23fc090415c217de350b460321c050d5c0d5b038302c3daa3cd5fd0a540a56052b81c800f180f4e07af010281e7cb5ae682905144248028d816140f4a4b1f0f478aeea1860127e5da60cd48cd7466d21960196c0cbb035201a681aa620ce52c1257c08e935851ad587a2843fae9182f735a99ac787b1846f2301d0e02870247032381d0d5c0d5f0358835980d6c0d7b06c381b400e0c06e806c9836e80aac8b2702d1011f9144c0b0f03d8ad6345b760b0a1e95051444cf03b5d0bf0347a4585027c82afe42ae17de0b3a0603215810e0286ae1bad356a471d03ab869ac1ed9063dad5d1798cd3d10882091f4425899b8310817b8180e870143570356c0e0c350c5aa3b50b83fc0fef85878d05111bcb54545f782ce8180c87014381238191c0e86ae06af81ac41acc0d5b06bd81b801bac070603670364c0df0107a08d4811f90b4c8a261a83a4a01154c05521aa3a249c125425fe161434c45de5350e1aa0839281d6ed4326a6e0eb30391350c846f21118122e088b440501080116c11aa6a508494049501d980ed0b52f16dd82c2875d41451133c34f64753228fc0bf02c374b3f08de428a2d43110cc086703988399d6a36899e038c214480bf0125d13352c9617ed2833988fc1a910d4c8658032e034c80d1020ce151d05f806f9a9558603439481d7c09f26a110b3a1a83a2899a7a417b9a82c2fbc1674d1ea180e87014357037cc69fc2dba0a5c0932136f09365a7708de4433010d0101e0e4a453f0562853f0ac7828a22679970423792954323605b7211f917ae2598235308de428a210301034047a073b039ec1d1e0e9f0204023bc1cfeb4b31a682d35818f68bef02fc03a190e6c899e18e92b6eda42c1c311c3686ae035881c041becc332180c87014703a1ab81acc06b60370037580e180dba063da27c9a61c13d861fcd3046762149a0a288446064f014480e6c844404cf02c3c161407524745a29f85b760ac71d0d051445c5816b069103486060321c051c0c86ae035881c300e140c7b5a4d8d27119340512062d81cd90ea4899e03a22b90d7db4d245a4a428fc69220c064380a1ab80e180c7b577983a2d5e50beda0a28899e039b2a4e917dc125d0380ad0090d5c1ada161e34845a4002c28745c30190e048d5f07050611828a22fb80bec0736474322679794430194aac55720c6c0bda05930d05c180e870143812381d0d5c0d5f06b30356c1af60d9706d98372c1be60dfb036101b380dac0dbe0374038280e200dba037c0d0c8686085b205c5816b00b4cb4524291019190c5809ef184d08de5a2421148114e344b44ff828f985cc1919161e1dc3184d08de4284019190a4c891e023f2d0e8081c8a66194c21545157c3437462b3433843902acd106c243e0a7805d144a90254c513c9e30613414a814aeca6211bcb42a473d83ac816dcb41f0b4d34264493824a80a1025fa16dc893604f909fd167620526561a297b828401919170c32984559a15451676043a08fd32ed11bd0b9a06138c5a98300c7b846f210c808682abe11bcb3f442290229813e4b8d268080c7b43862386d0d5c06b10380a62185f5830c99fec1118094c2fb644cda1568445430195270317a17de0b3a26b50c064603a2fbc17ae2d4a18f709f267e5206e0c5133f019c833ef8493b1889997023795a4825d44358837d8679628c742190219c08680e3a07290b8f5525c07224725a2c1c67a60b6e45eb8301d0e048d5f036701ba0155e85c412ff051445c58bb241c94ae434519096a1147cc32a1c7ea31e109e33bd4527038fc1cf60eb20f6c8cf0413e4a31a3a8c09f204b3ac9484b3423796758840c040d01148114c1ed904f90259908d48d77574f31f1851f3208830c062892ea21ac41aee235a11bc851459928ce4909e0218d440b0205c086404340f6c86ce04ba886b106bb8b8f512ce89665238a236d09e423b5426f038d90938094f643b338059c7a1c810c6cce290c6c11b90c608fff058d0a9e840b0ce0d13e425d443588b8f5160e392e0e44a90e429125a899b90cde50a540720079f295b02a741ac5301427c846e2290e19ba01c8949ac249c092812c608008852021401011195e865a465d21960196c0cbb035201aa01a6e332e19af0cd591ca40ebe07a7027c90d6411b90c6089f7071d03ab80f181ed904f93309999e227bc668aa5d451b881ac41aee070a046dacd2466528c5f44df89678fb2081b82b94b3400c5509ef11b88690c1e8e0e4b526b05a8431821828182eccbe66569f641037018a918a6b33303aa038cc1ddea5da0b508630581b8305855da2d5e0e62076607af29769994a13e936b41da00f620e6704f928c782c0027c9988c100108dc851442d4218c10a180a170635a11d10b2008ae057321905120e89b7440f82dd810dc24ca08dc8630597fa27dc1c740eae03c607b643a8c096744b3298e44b3e87015923a1ab8147c30ca641d0514596c8cb49133c32d0046f2cbad0c6c0bda0ed58301d0e0286ae06ad8cb8012ce8966531ca10c808686ce265c01ed90ea30259d12ccb251438c2967d126c04a60fbe070184938125034c48ea64a73a17e0ed5c252cc23439481d7c0f4e0f6c8259d12cc9d4664a532d01132b29682950295814ae072007af0ca604b3e8400446f214510c608701470321ab80d620d7b06d781c301b260dc7063da2a68191c0f3e4429010a008088b0a05878259d195e865a47a521ec51e8e8658065b07d900d4806a80cd7a31ad40dc04f204f3018281e0c8eef46272c8f10a2004dc030a0141809dc846208fd0bda05931d7f820027b6464a08a7f042982148085004044657a19690cb00cb603550335c0d5028dc650b1bc018d708de428a218c13a8c096644b3ac94c64b48432021a0202c36700b0a05878bba81c9c8e674725a66bd40dc05180279027981c6c8e3344a78127016dcad4a06f9a31ed0d5c0c8e036f0373c0e020c6b45330301d0c140aae42f402c7c320c98e46428324706032301d0b9c0bd7643b0731131c8bbc92cfcc850161c072219160751812cc8967531c884390e028e074357035980e180dba063da1499144c064e064f12228380a381d0d5c0d660386036e8e0c435ed0d8086ae035a01c041c3c0c064603a2f5c17b47f1e1be68df6435701ac41b6c0701070d83019180e8bda13b88c7b85eb8c8300a602f15180f2d4a05b7231ed1be686ae06db01c040a4c864e180d09ff051f0c3284b3e87014357037cc25662dba228aad2b449d02138207423791ffe040c040d01148114c0454023d039d80e828e8f074b81d301d3e07500204023ac11de1ed918dc0c7ad109e046a435d235dd0d5c06b106f98381986642c381cfeb1d106032301d19140bd705b721be91bec8d5f035881b840de00d7e070d831ed17de0c9b064b841810a7c0aff0745ab6ec161e1d4a0e0287024703a1ab81abe0d66035b035ec1b2e06d00370037580e0c070c038901b380df00b0a058783a2d0ea48508063dab6ec4e523a1a0a28899e039b214200bdc259f4380a1c091c0e86ae06af835980d6c0d7b03680372c0e0c070c038901ba01b740c7b42fc02c28161e1149083ba2ce80aa2295244bb8558846f23ffc62ca315318c9a20598a6cc63d16d40b6b0639aebd98b50c5b56314318747aba18d849383b1c46e2698a11bc85145870a1798179e25914380a38191c0e86ae0358835981af606d006bb81be0169e8b4e4487011f9091c099a03b8a267862ba884f5d4f0fff075b01e8189743ffc15a40f7f075b01e8175ec3ffc178c0e5a074b83b181eac0fcb189c0f7e87ff8c5591c5c0e6b075b23b1c1d9cbafe11bc8fff18a721148114c074143a62e3682980a9798a5a205c1cb6bb32627a314218a30c51115a4c3e60c0807dc626f0fff18a0312a87a703d7989bcc3850fb007e662650fff03c603c7d1e5e0f36056930e187ff8c4c90f408f5707afaebf87ff8c48c625a8ad25d7d0fff62550fff18930c4a41efea4d661c2a59154758f6f87ff81f095d463dce61f28ad2188e2ebd85838f9e85650ae8014d42a3a11bc85e605e7896450e028e074357035981af606d0037c02d3d169cb0f5048702cb80f8c847e47cd22b280b38048e07d3a26680a68058103b8ac3dd10fe05f214a722aed51b88d1a46598cd687ff83dfd75ec2b4861e2baf611bc8b4f45a722439769423794b2287014703a1ab81acc0d7b037c02d3d169c890e023f2167016760fa7579407c6880f040f9866423791ffc0fff058d816381d7e0f4f07d723ecc1f760f7b4569016990dec86f84357035981be60e0705b722f5c603c23791ffc0fff05af816c00b6205b205c5816b061728b1b02c703eb91ef68ad212cc85a6858507d187ff03ffc5d9a858017ff03efc0fc4072a072b03a481d260760079581ea00fac07be574a8c1640a10308947ff0c17c1f1485f602b3030193db22f5f0380a38190d5c06b106b981c301aee0c7b515d26b5c12cc8b9f02540253c2ab8840e459f01680083408cb08d508de47ff01ed90ad02f5f1830830190e028702470321ab81abe06b106bd8365c0da00dcb06eb01c300d7006ce037401bd01aee0c7b45058283c0bdc047e45958c1980aac8ab342a8a25e975ac14c4152c040e445b011842354ba8951921c321ffc2f2803e922c2c1f2eae431f8f040042d423ff81ffe084f1800215900ad0056603db23e2910a404280202232bd1964865a465d2196019660cb6065d8341c0d480d1a06a30335c1a2c06a8069b8a370153c0b5742843032828a2833840dc060c04f3062a828a218c11ffc301507e3a833840dc2e8d04b321b210d5c0daf0370037ec0e180c7b464702fac18d6860903152313909e406140787a174513be88ca02130a7b87ff02c2c0fa48534180421ab80d90070403840259d12cc8b9f17190c5b83ff01c3018f68c8e05f5830c82ab88b2e5f4f1ed90ea32eda846f23ffc5fa2885f0219010d01c540716071d038fc1c8e8e52072d01cc415a41ed90d9c0bf601c94ae4c17ee2213c12cc85ce05cf830190e02870243570357c2ab886e802d1017b82ac4bf68161c1c8a5e500b0a1c9d05f6060321c050d5c0dd60386046a883d423791ffe2faa444f01148114c07140735039d81cf60741474783a5c1d3e08ef056907b645f562fb202842fbb8380a1ab86d7cbed9161c0b0a073fabca0745c3a190bec0c065722935a8427825990b9c0c06470321ac41aee11aa5d9614521ffe2f9a57b08f7a855ba2ad910fe2f9e5eb2237a08008d32469ba196019760cd3065d02339117410121ffe2f6107bf01f041c8c074003ad03c7c1e7e2f7d07bb217d8159c0c064380a381d0d5c0d6606bd8372c1bac070c038901be00aa02ed6063da2ce824f0327e1ffe2f651514210010b508fff056502c28161e07bc47c323ddd5e508534042907d90085004044657a32e90cb00cbb0343034dd79ac14511ffe099e1623076c856907b6577e4356d0d6086ae035881c041c366a1e0bec0c064380a1c091c0c8e0743570357c0d620d6606bd8365c0da00dd606f981c300e2406ce06bb81be018f68b3a064fa169923520b9e093d811f9158e89170221010395d6a841a0417046a8587079e8ae78a8a8587072185870f7285872f2085878f3a94a00113910de88ff0241015c07a342c3c3a8c2c3c767c16a11594bc0a0a288a3b146e2314d0cd486580d490b0f0f75059c08fd2d4c48a2a4d6c095005ce02e801039180c883707032879054d425990b9c301a0b5086664667a1960196c0d32068782d5d5dfa2a2e5e0c85ce225f0c064380a1ab81ab6bbca592c2ba01693a14d016ae8b73151d2ef842e7025993a8c6b5e180c870143570356c0a10bbca166eb37a1614278813fa26b5c4cb8259a158e84420941040e939327e88565014511ffc087f044da19990cb00cf60346034bc098c855c455d228680a682cce12cc89674254184685870f6e846f2322c0a1205a6459d847e85878fce8547214d016143e9a5d74ae855ad1099e1623073682fb030190e028e074357035980e1806f8063da2ce85a742b490c6c2b4c3d94b8c56b442b48203c301a1ffc0fff072b03a4c5d3a1efa0acc05a00aae22e78173e0ac7492f8110812d6040e4439897f862fa3179190eaaa211bc88db446d224290e549b7549242fad545415391536853152bf05ce44212e9715e68142018f68beb02f706008380a8e6c703414511ffc099e16230edf84c72b15444dc4d6c5b5845160a288ffe04a7812981e1e8edf42790285828f4100111bc851447ff8b8ec5c62885f0433010d01c540716071d038fc1c8e8e52072d01cc40e640ad20f6c8b4904ba8893603588371c1bec0e4b45b722e2c5c7aae4907252b9305c9e884f04b32b5280b9c094f02e8031ed26360e36454d82d3909e40722459b82c1c3ec80852021403939335e1012525c07224583ae43828a22678588c1c620bec0c06498e82b190e028b3a2a6b05a8564b0ae8015940b5750672d418733a97f1310c23791ffe0452045301d050ea00ad212ea21ac5625c26f8613c100111bc863047ff8b6f41ef40f7e03e081f081c8c074003ad03c7c1e7e293542b202b4c159c07b247bb2b7385bb8884f0429010a008088caf432d232e9473a2b9915dc8af340cb00cb6065d834280d0c06a40354034dc5ba80f865067081b85bd22dec03de2af4d191c0636059b831ad57b60b4b45b72243809382bdc477921ab8182c0d7b06c381b801bbe0c4f483621851625414d0160c2de11515051447ff813c813cc078447792ab0009bc236e0b508fff0315266bc16ee297e1ffe2bfa564b083381f0cab9915dc8af3418be8c5e464382e1c18f68c3216dd051447ff826780ed8ac460284024d812f60b6e46f9a37d90d5c06b103808386c0c0085f818f70ad216dd28c685652c9882d8018e05aeeb6923e1286ae06ad87c4012ccadac46e3a1ac41bde0e0616d40c07854da1539109c0531081d0b4f42aa015393754371e5b1c0c06446f28e7447a48b4e428301378126e08db435d21af10d5c0d6606ad835ec1bfe06ca0207211f912cc894b4d0508de4380a38191c0e86ae0358835981af60d77037c2d51828a226781dcea59f424d01c051c0c86ae03588356c1b26040e44a58966846f28e7447a49ad745a72141809bc0d5b435821ab80d6206ba06bf0872846bc81fd4a9c3ff81ffe2d21439901d401f8c87c245690b571519270ba1acc06f8169d08de44b3a1b211b2686ca435701ac41acc0d7b06f781af0169c8b4f4487011f91234236a0ad01d465a53070c470da1ab80d62070106fb07bd86034af3463dc2e7c62f4296c547c29a82ae4ae64579a16fd18bd0b071f2f10100f6c8301d096089674380a1c09084406ae06af810391b9606e80415820bc0aa22abe0ad010100f6c84d6c4b3cae801594053415170b2605ed096605a7c14511ffe050805078b365588c2ce45678217b81ef40f7e03e0839181c8e074003a081d681e3e0f3f149aa1db10ac80ad30567026780f648f7651ce8ae64579a0c7b567c21ab80d9004b044b3a2e7c109e0c5e15fd2b25c7c34356c1af61ad708362259d0b3c0d9256318b4b846f23ffc59d0843204338391d12fe8ad24aab0fff167281d0566ecb14446f43ff81ffe0e56074981ef90bdcb3760c385572579a27f4063da2fac30043ff81ffe0446164083efc0fc4072a072b03a481d260760079581ea00fac07be42f70b2c9579a27f4115d231ed0c00856602fc0326c592486ae0364012c112ce84220d6ba21681abc9a5546af823181adc06c42af70ffe03e9214511ffc2b9915e689fd045748c7b4300215900ad0056602fc0325c0f6c8f8a476fa3178133c0fc7564921ab80d90096744278abb1419c869a5549a32d819aea37211bc8d5b06bd8365c35ae047e44b58259d1b2486ca46af835980d9c06bc04bfa236910e6915e11bc8fff163ba10c810ce0e4742f702b4812fea554528d0fff162981d04473a2bb915e689fd016dc8c7b42f6018010bf00c9b05a5ab1850d5c0d5b0d6b8259d1b248d5f037a05968223035ac0d900d9b04b3a6b5d10b406b0443b01ac412fe86cc12d70666432c0cf6846f217b815a425d44822a1ac408a408a606bb88d7846305609123e884a0a7d04a605f70b0e8096086c846c9a1ab80d6206d007030265d0978180212f6097303002265d0e0286ae0da1093602f60b0a90d620d93025821328131e060052aa097e86cf0381812fc89920c012bb915e68b01058168bdb160aa24d816dc84a605f7018010e028e06435701ac41ab60d93225f27f41160018010a4c89920265025f9096086ce46af8d92863da2cdc0a242bdb029322db9126c8b02147c050815e9a2cdc0bf02bdb05b7224d80bd827f40c0108de47ff8ae410a440a3e15d00af201f0caaec03de28e7457722bd3431b02cdc1696890e15ed82db957b886ae06ad835ec35ae106c4463023690d788d66036512b386f38596830e02fac193e955c471321ab81abe0d5e5769239d15e6831ed575e8d7b55e58d7e83862386d0d5c06b103582bb495d98aa9057320c5f462f2321c57720b6e45cf830c812cc8c7b4d6ba386d0d621ac21be686fc435701ad01ace1ad7569d0fff15d201ef15732aeb21916050914a38b4b862fa3179183c0c33063da1c310d5c06f656990fff029a02a390b023dde0d0c8d0f432c032d8195e066a146e2aa68384238591c2e86ae06b301ad01ab606ca06bd23969588227cc5716239d15a62b7886ada1ac11ace86ae035881ad01b6c070103840386c0df80526462fa317919340c7b4321030784b1e180235ae2b4e4357037cc0e0c2b6346bba1af11af486b106b301ad00db806ca070b8149912cc8c5e44eb03268173e188211b488db55aa216b047268d93436521ac41acc06dc070b0149918bc89d7064d0620955202db912ce8966420d012a020741ae80d908e56565c2b1f062fa317918662b3c05b722e1c183c0c7b43862386d0d5c06b1036401ac115c437cd1bec86fc435701ac40d6806ba070d8359c18f69ad706430236915ee2d2e0b580c361552031790e108e17435701ad01ab60d7a0d6b8236d12ce88da420d2ab68384238591c2e86ae06b301ad01ab60df30365035e835ae0b6e44b3a23691274aada1ffe0f8655730abb00f7889f2028a23ffc55a405a8431823ffc55f22a8515498aad416aea06e156ea3ddd160e060a15768c5382d423ffc51b8866a466ba1960196c0686034d02d5d14d42aa9151d0c2a18d70b06151c214d051b88a8e549d866a828a23ffc55b88a3b051b0a3710cd4865803522ab987ffaab887ff8aa14547007bc555a881b813e4051447ff8aae909e409e603c223bc911942ac0046d2235d35ae88b306ada1ac10d5c06b106db035f80a4c8a1f20d906ba435e21ab81acc0d5b03651adb87ff8aab0555218aa14bc101208c8103a1a9c86a846a9a1960196c0cbb03330196819b474aa1ffe0c171eef049612bf0b071eef0c3218f70a0608e90ccf066b9d2a83642364d0d9486ae0358835981be6070c07030385816dc8c5e462fa2e681864060043210c7b869921a691a6e8658065b032ec0ccc0cd7065d1d2a82840c7b856982c394cb42b4c161ca5da0d48a9581a970a7602fb056087ff8a65d0c422a3715362a9e91914a8ca141e101f46f9a37d90d5c06b106f381bd81afc0e1b0836231ed0b3c05960b4d051447ff8a975133c076c480fa37cd1bec86ae0358836d81c36052642890a90063dc3ffc203e85e106f9a1be91bec87b243570357c0d620db606b70375c0dcc0e1b02932154054800c7b464f01448144c064e099203dd95470a8a60d48314a196c352e40dc314e17b6a8ca0a4c8df2435a0dbb821c022c8487c18a90d5081ba1594a57a0a288fff024802c2853e61ef20c6c2a2c030121c050d5c0df3203f05ca544f06ae06b3297d858507bc858707b2828a23ffc203e85e105dd040401be686fa46fb21ec90d5c0d5f0358835bc0d7406c806cd836d80dec0704070f81b680dc20dd706f581c001afc06e602a80a7fd133c076c4284014990a2209920836225f90b28093328470fff14f92322c0a1205a64836212201676059c07bb21ef12b5e95c91eef0526446f22c2835ae29df02d32165020d8851102460246c17ee846a42b0a29f91014084e0acca24cc45b423790b44091e0323241b10b428c26445982fc808d4a9af144f051447ff813c0203e89aa02f0037cd1bec86fc47c321ab80d6206b40279027980d7406c806d5836d81bce06f60380835f81c360d6703c223bc935ae29a603012a6b1141c0526450f841b11166046a42750231c3552257e18f68c9b0288016990a4c85060b2d29a2063da14401416149a11bc8c8a0322019080a4c85a6448f041b11166046a44e904e285878f8694ca2976840f040e84f9299185db82ebc5b74407d13540df346fb21ab80d620db6037b035f81c360b4e45a7a959052f0149a0d5c35ee2a6c37ba169e864646f72357c3884366c1b34096b12fd06fe43570df392b408de949b8c7b84f92935846f213d852c88b9b0539814e8180c840e4703a216c1acc054e437c020d8169c88d6448d08cb854ba2a6d105e0857081d206e0c55053a081d05340583056bd10fc0598529d08b611ad0658065b032bc0cd40ccf3a55206e0a3d044604cd2265d0848222a1ffe089b4333219600d12068c054f0ab782ce106c826a09751180e86b106fb017b05b7411b91594089b4227221f8a96419603434269817dc301a2a60381a09a80bdb180f09aa12ea28dc4471e06b10d6b835dd1cac1ff81ffe291607bd83dfc0f808e47075b01e400f40a48e1b8ea4765242a9201b8f291d4358813512ea4116846dc1ac01aee258e02072216c0a9c883611b725af521d0df3437e21ab80d6806ba06e30359d470423790ffc28f5440b0205c08640434047d0396c1cbc89aa042f0975146e228f904b321ac41b8e0df6054da17405b742f5c0a600c074d9a0aaf9478214a814ac0f4f07aba56d83ff0a3a50b680fca52c8aa38d0d62381a11bca8df1471a1ac41bde21ad4c0506b006bb8371c4b1c956a0ffc0ebf10c68eca8237214510920049108e908de437b237bd4af686ae03588116811660d5b06bd835dc081c847e442b8118446d41ab80e02967e4d0c09aa439307fe1457039781d94079a07ad01f681f6c0fca07e9a83391a64869a469ba1960196c0cbb03330335c19741d2a07c72916530f426a8512625af145283bfd1cce07b107df03f3d44a483391a64869a469ba1960196c0cbb03330335c197427e61448a74a90b140f4e03ec03bd946e29e221d5e0ec74f9725af144123d3c1eae07a2480f0301d180c8bda05f7831ed0e18a574435702cec9bdc9a18473a0b4e542423a082c002c3816140b0f13b80a12050e607fe07ff83f48507e1f021ffe285007bd03dec0f840e46072383ad81e3e079003d003e191de487b244d5083393ec80d32434d234dd0cb00cb6065d8199819ae0cba0e9503dd9126627f40603a301917b605ec05f79de093f522da816d60732077f226a8126627f44b3f07fe05b3816d01cb60fca477da9645135409334fe907fe13f501cb81cbc0eca079981e681eb407da07db03f4d0f708f9b43ea21df917560ba6106727d9040d80d324699a1a691a6c8d37432c032cc196c065c065d819980ce80681066b819f8197409ab0e9503e39134e0a0b049988b000a4c850a13f922618500686ae0364036ac12ce84b0446986b5d09c086b24274035981b5426be1ab60d97038606b5c12d6096746c92357c0d9c097e425f22f7c15560c7b459d1a608380a8af870341ff80ee48a1e03c52186009cc89cb445f894692d789f2c135427e44719a282d2d449f391ddea59f42f70282c126607014381238191c0e86ae06af81ac41acc0d9703670364c1b74097e425821499131e25ae4f9627b2077ba6648493812501c560eae075f03afc0ed08eb3506727d901a64869a469ba69890cb00cb6065d826a80ccc0cd7065d076ad29ce9d2a05f78eb7846f29e291636058e02d3269800dec86f844d501ab81acc131b46ad837cd0ad411b90a28863043ff03ffc18d68bd20287054b04b94100108dc8514431821ff814540a070503031ad08e88c2b0599032590be8887e3bc908b32257043a098104d40f6c8751845749ad7024e024dc12cc840e531c812a010960b6e46f9a37d90d5c06b1035d036d80e020e1b02352301918f684de03270526846f218c10ffc0fff02060206808a408a7023d023d811ee0714073b01d051d1e074c074da1d4011d608ef0737a39fd1d16874443a927d90419ca06c069921a691a6e89aa032c032d819761ed9033301a9019ae06a8065d081b83a540e8652cfa1c050e048e0743570357c1acc06b606bd8365c0da006e006eb01c180e180712036701b580df02729063da18f8141c0c6b4271230ac0c1018a216740bef099013428200211b911bc8514431821ff81ffe04d8136da1030103404520453023d811ee0714073b01d051d1e074c074da1d404dbe8580058702c28161e0e7f4745a1d110ea49f6404f303068419c8d324699a1a691a6c8d3744d50196019660cb6032e032ec3db20cfe03520198019ae06a8033f032e840dc062846158186018d684d60281026cd09b484960457822b809608404423a224ec08786c1a11ae8d774358838192cfc3ffc4b1226711313898a80ffc0fff136683dec0f808e47075b01e400f4097d20ffc26bd439003c6c1e9e0f5a42d701ec54b6609aa0603a301917b42681063da806933a423790ffc26b7423e023e84c06397a44ca26b34593091645a7c1ff84ce4079a07db03f4d207c267f42d609a510d5c0d5b06bd836380e181ad7080ba31ed1bdea39d4358813481aee0d9303850236918bc8c5f430d02e1c0964884b095508de435d01bd80e100b4e462f2193018f68e1b52ba21ac4123406b00d6b88da846f22c6c169e89aa473b0b3b17ef0c9b064b953385b7299d10d5c0d7b03860405d18f68def461901ac40e14317a0e0807084b6909aa47a507fe07ff82c28161e0fd3473381da01e7607b107df03f3c1fac0f8644d50751845749ed90d6b825994c72259f446f21c050e048e0643570357c0d620d7306f981c300d7006e806bb831ed4c860b6e449d02f5c0b88040e4425811a9116c848405938ab385cf817380950094f02072106808d488cb42cf02898aae42c9817b40c074380a1c090d5c0d5f06f981ba0126c0b6e425401039106408371567063a063b098603e141ff816cc25be1f9506b106b30381c180e8c0645eba5d285a722d3d16760b3a0593095d063dc2379181c073207eb2964d2a6687084384a1c291c2e86ae06af81ac40d680d7b035c037bc1af40b4f45938980023f497f12cfc35f81bde40e2123408d7446d2105845b41c051c0c8e07480f21ab80d620d6612f98e6792f58f86838601c280df00c5f462f22d39169e864c4b7f08de426a097510d62070a062fa975d0e028e0752e721ab81acc0a0f0643835ec0e1806f8023f231ed0b3c2d3a180e8c0642f625d286f7891cc5a7c37d80e140b6e45cd0c5e8380a38191c0e86ae0358835980e18070a06dd01be018be852645a722d3d193c0c8618f70fcf45ad031b84b22870247032357c0d620e0a03850309c62fc3819203c86b10385259383ff01e6909a805ee0dd0a301d4b2c36ea11bc87fe02190219c1cbc84d402f70301d4aa8130209a86daa11bc87fe058d83ed9169e84d44ad706f84603a3598703c135037541c2a0c0c0c5f1fad0bcb02f30bff85cd0b6e842b82a6d084c236a10ae05300a9d051444f30898d2a843068115c136a0dec8df2435701ad00e180dbb063da1420293410f84c741bd91bde86ae03588356c1aee255211b708de4386238790d5c06b4037b01b012ae42a5d3e44371a0df08d6607039b6a848f0327820d8859418f708de46458243818f6859e20d9043e098d0d7b037c011f9164e2d3e081c885b0298854e842d88b6835707018603a1b391abe1c0a10ae085b081d046e428a218c10ffc0fff04ab094c913ec09f7027e038e81d5c078c078fa1e501e5e0f33479b0147913540d074f6c875180cb01ad7069902599419c1efb4587078e83ff03ffc49f28e3e039003c6c0f408f4e07a783d5c1eb48f5f04d50863108dc8514431821600161c0b0a079f23d291e8ea0ce4fb2030681a64869a469b234dd0cb00cb6032e032ec0ccc0cfe068381a9019ae06a8033f032e80c509d2a0615818600f448c6b426b014080a3c84da4457011d109100a1a082791978237223790a28863043ff03ffc48cc8816042f810c810cc0867021a011f011f40e4747290396c1cbc87320405811d813541ed90d9c092c90b000b0e058501c891c9c8e4b42ea083393ec80c1a069921a691a6e8658065b032ec0ccc0cdb0679033f81a0e0d3f035201aa819ae0cef0354032e80c509d2a0615818601c948c6b471b21408470a851e5242a12580b2004b0423a2252814341c620a2886305238a2c7c1c968c1a1239a1ac41ae40d77045b0236d11ae884f042f01c890ba820ce4583834c90d348d37432c032d819760666066d833c81a0e0d3f035201aa819ae06a8065d018a13a540e4a5242a140818d686160615838d91194393a0a28863043ff03ffc0a3c850a0324031ad0c8285e805e9a301d40fe0701438c21ab817e406d013350def11db8b4e85a7a1bd91bdc931b43570357c1be6070c0374031ed3da015620ffc0fff1132890c01fa4072e03cd01f681f6c0fca03e0290ec48ac89a7473b047e4230840e846f21ff8169c8b4f459382c98415407b8506727d901a64869a469ba1960196c0cbb03330335c19741d2a07c722cec1674047e463da1b010d68387a0800846e428a218c10ffc0580058702c280f7087d451f98f9b828a218c11ffe09aa120108f291796072c03ec03dfd1f348c0751e9230680e028e0642c002c38161406ae035883dbd1f4e8d5b06c98833935ae0d32434d2259d0cb00cb6024b033c819fc0d07069f81a900d540cd7067781aa0470a86284281030ac635c100108dc8514431823ffc0e6007dc03e128f490b000b0e058503dcd1f568f9e45d301750419c9f64060d034c91a66869a469b234dd0cb00cb3065b0197019760672067f0341c0d480660033a0335c0d50067e065d018a1185606180635a13580a04051e5167a0f791ce82d3d375286b103580364c35ae23b512cf08de47ff88d90473a0b4e45a7a16384760079011b888e3c35ae096644b3a8edd0d620d77046da8e4446d438181c368da211bc8d7206bb8236d12168e86164e23a04dd0a36d91b6e86dc516021ab81abe06b106ad81ae01aee1ad7046da106845b48d99203c0c9b180d06f646f7a1ab80d620d5b06bb8364c35ae08db446d2259912ce841a0425840e86ada1ac1202086ae035881bd80e020e1b05a728d9c5a7c11b90a2885a8431821ff81ffe051e44dba83dd142e0a160286011d112d40c6b4240023fc0c8284b802dc0bd383642364d0d5c06b10386037bc1c0c0b4e45a7a301d43e4301a3b561d46438f0514431823ffc0b000b0e0585089f046768c1a0623030581ece8f2607cb01f281eee8c6b506728ae93db21d460699234cd35ae06580659825991a0e0681049d88d000a3c89b204e58126834ac3c2e0a28850c050d83c2d12943b6e08dc851447ff88ad445f620ce078f01ec91ed60f6a07b3a1c840f689ed90ea308ae935ae049604b328c580c5086a446a52352d0cb00cb3065b019a819f40cff0342026dd1366851e445701359142e11d20b50863045c70186018560b574783a31ad16de094f04a7018f816dc840e46f9a37d9083406ae035881ae80e020e1b02352301918f68462064d94aa8200211b90a2885a843ff03ffc1a648d33434d234d91a6e86580659832d80cb80cbb0339033f81a0e0d3e0352019800ce80cd7033f032e80a3c862845c708add092c05ba05d728b00374222c4115d03de81c8c0f7743de27d900c3004d6026d222bc115c04044499211d108bc0a6e021e08238094420fe11bc8b1b02c706980d2ec36d90db886ae03588356c1b268ae23db21d460d6b8967907ba27284d9c14510c608ffe07ff814040a0405001146a83391a648d36432c01970198e0666034801a580d480d1f031428a6818d68592061581c9815ac22931f27046e431823ffc162c058c072781f290ae29f64056fa22bc150e086f089d0fff078f01ec91ed61d460f6c817b835ae096744b32301d093409360380a10390d5c04a83ef70fff06a721aa10cb00cb6035201a68419c0f1e03d923dac1ece87b44ea307b6418341ad704b3a25990c5086180783a2538c2341ff81ffe89620a2887fe07ff828bc14660624062588830441e22531120a249c1d6c8eca4d31226a8dd5c1ff81ffe052a052b01c801e3607a047a703d3c1eae0f5a47af881b9135406a8465b01a68419c7c9e11bc87fe07ff887ed08640434023e023e81c8e8e52072d839790e64206e44d5035391a9e86a84f6c86ce00cb00cb3065b033f80d020cfb034d083380e448b0e042f084913e12896744b3213590d5c0496049d81c30136e89cf463da22a8116e08db4aad235dd193606b13c6d0e3a075701e310fdc100108dc88e6047381004100c206e46a721aa10cb00cb60663019980d341bee506708628215486a01f3421f1506721a69196c06a803c901f29037419110e143ffc43cc89aa10f1a3d9d13ec0f1f43ca03cd8161c085e435507fe07e920ba83588dc7846f226a81ece8b0e042f08719092c096743642364d0d9486ae0358835981af606dc06f781af037420b4f45a72236d11b48b1b04858246823f475183db21efb225f0fff05870217843823dde193631ee3e1286ae06bd81c301f3c08de50d6081b91a9c8658067f026dd115408db46bba1ac40db80def0dd08405d16362d3e0b140f2a0f6c87bec4b3423790ffc218645e5817981e5e07d807e522ffd40dc870247032381d0d508d5f035883598196c06b806bb8371c0df0069a106703dbd161c085e412704d402f704078603c16a1174e0baa16af16350d510400423721ff842d88f3603ee03f4940dc89aa06a72353d0d508d53432c032cc196c0cbb067f019c00d02065a067d81a6819b420ce109f8f73846f282e913542156508e22c6c0b1c05a6437b237bd0df0931b435701ac41acc0d5b06f98364c1c0e1ad704b327bdc603c100108dc8fff07bd03c7c40dc8d4e46a7a1aa11aa686580659832d819760cfe033801a040cb40cfb034d03368419c07b2442f02c38424884d65097826dd115408af04570101108e8883a021e022ec2ad68b2e122d05a8424b016e812ce8b57436522e3c1acc09cf435e022dc46d426cd09b4849604550259d11b686ca46b306bc9086a6e851b6c86dc46dd21ab80d620d6606ad837cc1b260e070d6b825993df0301e41541d460f6c86b5c12ce8966424b024ec3df68b0a1074083c041ee20ce07b5081b91a9c86a8432c032d819fc0cfb41e30d32469b219600cb80cfe033f013584d9c11b90c6089fa03c7226cd419c8cfe432c0d328237218c141c089fa04e5a26cd0d00865819fd04005066883381ed407b45037235391a9e86a8432c032cc196c0cfe034081968136e89cf4457a0bb905605a88200234c91a66869a469ba196019660cb6065d833f80d0206a8065d026dd139ea06e445781f41117e10120b5087fe07ff83ccc0f3407da07db01f0140dc86a8465b01a68415407b845d3017505abc2178161c209843570356c1af6070c080ba37bd0d620d7706e38236911b68a9b42a7220d8084c103a11bc8d6f035d037180dec08db42a722d3d106c090b116d05a842ea07d9016ae8d32434d234dd0cb00cb6065d8336c19e40cd70354032e80800846e428a218c114340a2a050d854bd08e88c6b443d0261c0b20086e0202212e1104c241e0a28980f0c6108de428a21ff81ffc0fff02780279c0a340a36051b828ac0a3004f40279027980c4c0c4a0f77080d01fa4072e072f03a681d360764076501e681eb40fb607e501f850f80878a43bf27ebc0f708acf042f02c38406e2017435701ae811b488db42310231c08b408b30207211f90d6086b11afd0a4b0653832a900ec3ff84018201903f003f180e540e56074903a4c0ec0076103cb03d481f5c077c4787a7ebc135407b64ffea2178194c06540fcd231ed0d9086ae0e190cae04d51fef846f235ec0e18101746f7a1ac41aee08da446da1188116611fa1ffe2005456982b481c8c074003ad1fb087ff03ffc0e540e9203b001ef90ad01faf0f6d0ffe07ff87fbc0fc00fc6072b03a4c0ec2079607a903eb80f7c877c4f6d8f0f846f23ffc3fb08816040b8217c08f808fa071501c581c8e8e5b0399038d91c669ed90fee87ebc39142c3810bc1f0944b3a7df84b3423793f988b1b02c701d201d7e0f4f077ba3c390b4c86f64eb90def8fe3239dc1d5e0f1b0ebd87818f678c7b87ff87ef1113c0734073721ce11cf40740474b03a78f6dc3ffc3f240f7f03e1039180e82075a075b01e800f088ef24fd701ec93ec87bce161c085e0fcd236491b2686ca46cb2357c0d620d66035a036f81c0c06bc06e50301d11b6854e422d01704533c6b6d12ce896646b3a1270129e06b4037e0b6e846f27de90818081a0229022981cd4074c03a8039c91cde9ed90fc12213c10bc1ef31cff046a44b3a25990d74849c04a781ab81be62dba3e821f30442787db50a540a56071f01d601eae0f5f0fb203cf9161c7c923ed61f2e3eb50730076583bf91e2c9f6407b9a2c38f8a410010b508ba602ea010a010a40b574202234dd197632ea0800846e42d427b643a8c09664f7807bed161c1ef545d3017500850085202a202d5d1a648d37432c032ec0ccc0cba0202210c00862226a124e0494049583b1c1d9c0eab4d312770829ce86c84ed5a658d0d5c0510064b811881b5e13ba3e5a8b670ebb87898f8e214a814ac075807af87bcc1e7c8b0e042f015313e128dc7435701ac41af6070c06f790178f81a3b2c1dfc8f164f7983dcd161c085e0f84a1ab81ab61adb46c9a36590d6206b406f7838181b947c1a1b8c06f6038081539169e8554180f1d460d6b87b6412cc9ef00f7987bd5161c101e0822a40f8180c8bd702e70b6e8783a6b6c3bc429fc174c05d43d9d0eaa4d6d8ea783ff03ff81ffe0a4e071f839ec1d640f1a079fa1e980f5087aa03d621eb80f048eee4569032b813541d460d6da1b211b269dab435701ac41be60e060603a301917ae0beb16dd05a843ff03ff81ffe0b574699234cd0d348d37432c032cc196c0cbb032f019980cd00672034801a580d540670033a033dc1a340d2706a30356819ae0d160354032e837dc1cfa0e8d878d43cc80fd2072f03a6c1d940f3303cd03d681f6c0fca03f0a1f010f14877e4e9503e39134e1e974653832a8f2a411b911bc863043ff07335165c0b3a059d879e50d5c0d5b06bd81c3035b6847e463da364911fc0506045982c9c0c7c0d5f023a231ad0d840c964487a17d110d476b208dc88de43ff01b040d900db60d6da1ac10d620d7e023f223f80a0c08b30593811d10a4c890f450f021a83b581dca13540ffe0f26a3298195c065403f003f181cac0e9303b081e581ea40fae03be23c3d18f6870c470da1ab80d6206c803581adb87ff03ffc3c6607e007e3039581d260761079581e581ea40fae03df21df11e1e9d2a0ea303e2935b68d934ed5a1ac417de0e06180d046e4e210630846f23ffc3c268816040b810c80868047c047d038e81c8e8e5b0399026a83a541b3807252720116740c7b43862386d0d5c06b10380837d8180e9de6180d0c07460322f6817de31ee11bc863047ff872010b1c0b2e0eed83dfc0f840741075b03c7c0f2007a003c223bc93a5409aa07bb22ce83be486ae036401c0435b68c064358217c00d620c96070d831ad0c7c31ee0c608d5b038606b6d18f68d93431f01ac418d68e06064b217c060342f5c0bec2dba112c8916421b01178202417d818f68b6e470da1ac46fb4237913541dc20edd21148114e08f6073b01d300ea00e6f4e9503a1916741b6b435701c3018f68bda05070301d0e048d5f036b024cc2704249c09280eaf076383b3834c494e7464d9dab8ed181e241e2c0780078301e041dd49d2a0ea306b5c1e148b3a0ed5824cc4b3c10f844b41b211b2686ae035881c301c0c0c7b45ed0c078200211b90c608ffe07ff876490f1804700319075f50b240aca0bc8811390808852e02080ae68e95075f50a540a57078d83d5c1ebe07a2459d82ce83b0c86ae36d708de46bd81c3008fc8c7b459382f68180e9b340aad1d770eb721dd937428db64eb906dc85e583bed180e8701470321ab80d620d5b06c99adb846f275610d908d9246c9a1ab81abe06b106bd81c300dac0e060603a301917b40c9b063da1818181e0efe43e422cece98410013a5a1d3d0ea306b5c35b6096643bd224ec129c094a0d54210391da4881e021f0101108bc245a1ab686b046b3a40410d5c06b1035a02f5c17b46a2e11bc8606060783bf90f909adb459d8356d0d6086ae0358836ac1afc047e4283022cc27142c28166c07c83a490400423722b282f22089b4e68044e8822a40f817ae0bda05b72253c096089664d499ad78200211b90ffc0ffe07ff82278113e04510239038a80e740740474703a491d2c0e9a474f069cc1d148572454f032b813540b0a0543815043900901e059702cd8180c874242f80ab683ff03ff81ffe0564044da113939e08740474922b4874d411b90c609cdc4e210100108dc87fe07ff8738c1e6607c04565873447c74100108dc8fff056702b481e3e1cd11eed0400423721ff81ffc0fff03f0a3cac0fac07be42b303e292f22087e0202221ac23a41ff81ffc0fff0e4001f800fc28fc6072b03a481d260761079581e581ea407d607d701ef90ef88f0f44d50728111941ca90d6da35790d608d6748082357c0d6206b405eb82f681c4c0e1b037e1b3a836421b290d5c0d6606ad870ed0d781ad70459846a8e4a21ab81ab61c3b4d6b822cc35b486ca46b301af01bcc058911b706ba036401bc80e0205890603a2f5c17b41c8646b3a6a4c0d6804b0437e1ae58d6b8236d11b48967420d0231c20741ff81ffe1c550e2383f481cbc0e9b076503ccc0f340f5a03ed03ed81f9407c043c521df938da09a738d306c84cb1a1ab81b0e6de235b88400423721ff809100a1f023106de108e89aa2036226ddd2cb60d5f0202235780df4087a0207267303b94100108dc889e044f811441c540734039c239e834e60571474522c7c34b2705e08dc86304dce8710438788b1637510fff071d83abc0f2089aa37d509aa387108de46bd8361cdcf43ffc38641c2d471d03ab837d43c7e1ffe0e53075f86fa87bdc356cd6bc3ffc382a07c2075b01e800f088ef24e1221ab8dffc35ec1b0e070c0dbc041b10a0c1b6946c9a69810d620594036e04ac863dc2c281194556a11bc9bfe440b0205c086404340399038d936701bff4357037cc0e180712063da6ccc16dc8bd70603a38190d620d9336d306c836d31bfc45b59bea8df926fa9124e04940755a539d08c40a1f0b849b788d781ad78df52249c1cd6196334c504004237210c00862225a11bc9bab0db4a295814ae073e03c603c6c1e9c0f4f07af83c191dde9bbf0de821ab81af6047e48d4a14181be49b84035a03b5d1b760a1e0a4d08de431821bd80e0211a902d32301d08fc8b1f0593017a00d808641035a031ad1c3c0c8e18f7046e424401188143e1b78423a2361d1b169b7743570359810ee0701037601584180c87a24b84a21fc12943b5e1b2686b107031b6a8237218c10b18047102b8a2b7d0a5c116211bc89fb027f05268dbc047e846f23ffc179605e6063b818f00e580e5b03a603cbc0fb00f7f43c4a2ffd0e028e074357035981af60d87037c06de08f9c2b280a68087f0ab9046e447f022cc23528b27023a237b9087c0d5f044b21b0810d4243e36ec11ba36e011ba09100462050f8247d08e88877044da2259150e0482047f8ae68380817b8603c23791ffe09aa0d6b06b90369e1b30447b01c501cec07414747839c91cde9b59049984b0849d825280e6c9a6c421f0226d131c8aca02f804d68743423791ffe085f023e038e81c8e8e52071b238cd126604b0449d825280e309a6c421f0226d131c8aca02f804d6872542db9366631ee17b40b260603a156129661c0a0a200c3a05f58c9f846f23ffc363c8b1b07bda3c390b4c86f6437c21ab81acc0d5b06f98381c35ae0c0744b322f5cd72c23791ffe1b0404b3a12c108441aac4d6ba558411dc0d5b46b3a4041295a06ae035a01e111de48dab037e0253c0a0c09c742e00b6e85370117841fc3ffc35f2885604b3225380950078443c083ba92954049c16dd08de4d77a27ec09fc07764293224dc1b6c840e43570d5b87ff86a7835541ad7020723ba91de48966449d052a8129e2dba1ffe063a063b01cc80ea007c2477f23c59295a1ad704b3a2599126e695a10ac55b211bc8fff0477811e011e408f30244023a835688c0e060781f091dfc8f164d5101188143e04ee46d7a1b610d5c0d5f06b501bd80e020d5e02d32301d081c8554055582168126e045a08391aa20d5626a783554040e442d0259912766aa212ce885a350b1a9e049b840e8775238c81dd60ef604a5069b0769420e810ac09470d4c896686ada4041352686ae032211c484a5825381da6871a03c001e18d364356d0d608d67480821ab80d6206b402e101c041c3606fc05b72301917d631ee12ce84b0442b010391ab68d67480821ab80d680de7037b01c040df805a64603219100b9c12ce0b2d040042372227c08a004510579215042b94100108dc84744d0c810110a5c086b022b020a9096c1262092809aa09610d934358837bc2d34394c0e9009aa04b3a21580b4c95562adb094e081d08de47ff039581d26076103cb03d481f5c047e44d5035ed1afc86ae035881b200d6009674a9484b084d510d486bda1b010d5c06b4037b038780b4c8caa18f7040042d42632c27c014aa0a56852c0081c881e0cb18682134121a1845d30175016ae8d324699a1a691a6e86580659832d8197606660330032e808088a6e043d020fd08bc163e0bc897938200211b90a2899af0202229b810f41a0e42480237cce3416a12c7c15af0ba686638bc9c24eccae410010a2887fe03b926730335e04044537067f9092057260ffc19cf0ad783e3933ee65ae0d4c865c0d11046e446f224ec33be0474447f011f91af686be436021ab81abe06b4037b01b841c1c0e26070f01699164c0c7b45fb0327d173e52160b50866a466b2335d0cb00cb3065b01a181a76069a02a32296c09a4152145aba17c0b90411b911be19a7338d05d20cb32129810b404d20a7f09678200266bc08088a6e022f010f0107e8cbf4330219850cc486580659832d80cb806660343034cc33168d2a044da1519166440920a2886304657a19692b948658065b030acc7e41001127619660cce01011196495ca465981860185c0674094904004537020ec107c199245c582db91274085a0269095f82d4265c51856198b465b0343c0d34574208dc8514431823ffc19940ccf034201aa0113688964635a21bd0ca4060a0503818a90a3c86a44353212280cb0065c0693034c80d1010240a8d07fe0bb4a32d8199e179107c72216809a4152144afa17e8a7f4174810b404d212cd08de43642364d0d5c06b106bd837bc8f9c100108dc851442d4218c11ffe190d42480237c1434043e0c9d22e980ba80b574699234cd0d348d37432c032cc196c0cbb0663819981a0e06700354032e8112c84044437a20f83222245a080085a847ff8648808088caf4659232e92b9486580659832ec0c300c2e06638199819d60674069b82259128e8b574437a24b8256410010a28863047ff824f8093c083e0aeea32d819940ccf033881a100d500896448b221bd16640c6b43290281c28f4100131ba19070ae5063a50940101208008514431821860185618f80202232bd0cb48658065b01a900d500c6b4329170a823722379093c15dd442d032d819ae0474447f0269c0934047e44afa35ed0d5c1b2208dc88de4b5e011d111fc047e442d035ed134e049a035701b204afc11b911bc85a842e902e980ba80b57442d01a69196c0cd7023a223f808fc8d7b43570269c0d90259a0800846e446f214510b50863043ff0122011d4163e0c07222dc08c408d203c52186030fe85d205d582e980ba80b574699234cd0d348d36469ba196019660cb6032e032ec0ccc0cdb068381a900ce80681069381a6019ae06a8033f032e808e89885449d86241142c093e0273210111356886b022b01404120e851e42c811b883ff03ff80ee489464269029b82f2209664579a5661191c166a0a2889cf44e7228bc13568c1a0c51046e428a218c10ffc15af0ae503e393030183803b926144139e89ce4515028bc0a180c534352235290d4c86580659819700cd40cfa06a7019b819cc0cff0348835580cec047444d5a31ad2ae608ae060d016400c828ae644dba241d12de052e052d8932849d81344308a125f436821b450d5c0d5f03640357812be849a081d0bf602fd0566012be8966424d024d8081c85e246ada1ab837f41001107611020800846e428a218c1142c09cf449f024fc080896bc0bb4a207808e88cb60207221ac08ac0cde03540356d0d6086ae035881bd81c3605a6458f82c98120e8c7b428203238635c14510c6086804340a1960196606a406a78314d0ca2451a0ffc17ac449d85f182b5e0f8e4be701dc930068c2e0ae5177d82d421ff82fda1752465b0343c0d24069a0bb4a2d5d0c300b6f060b8296c0f14854644a782bac16dc8adf46f9a2c7ca58c10010b508877043d0247d1b0e86c4436321ab81abe06b4037b035780df40e1a071381699081c8b26040f031ed08088cba4ae5232ec0c280d37064fa2d5d17e60b6f16dd08870b490247d2b3a8d8b42e8035980dd82b1e0800846e42d421ff8174c05d405aba34c90d348d37432c032d819760666066b832e808e8965b020225e441f1c979303b92221c2d2404a62b3b04004237216a10ffc17120bc6a2e980ba80b57469921a691a6e8658065b032ec0ccc0cd7065d011d12cb604044bc883e392f240772443d17528269178f8565021ec44dc221c2d245b960ffc15af07c725d980f1486180ae505df40ee488870b490247d1b168d6603690134492fc100108dc9773429b05d352e5c887a065b01011199e5a520800846e4b5e011d12ed28cb6066785d492cb6087a080905a8434d0352cb5ac10010b5087fe0b858573910ee088703b925d342ea48cb6032d0343c0d340d4b05aba5c7c14b6040445370546828a21ff819de067c06a395728237214510b50863043ff03ffc16a40536061705cb9196c0ccf066b833bc0cf806a103540355c2a5e0896423a212d017a6048202408262d098885f10517831ad0c1419060a28863047ff0343c0d28069e06a58151917268c534629217c40ca4056e2a990c2e172705a8440f014b8081c854646af214d81abe0b57436c0305c13be861418a507fe0b44856bc1f1c96ec03c525bc92dee5bf20c1418aa1b0e86c446c521ab81abe06b1037b038681b6405a644efa2c98192e31ee134e15e90207221680934257e0d90959843570325c1b5e277e0ffc09560ae7221dc110e16330ee507fe030c057282d6816e403b921348adcc56dc92fc100108dc85144318224f8142c093f020222078081c8d5b46af21ac10d5c0d5f035881bd80d880e1b02d32247d163e0b26043b831ed191c16bc023a221ac08ac165b4333233390cb00cb306a7050ad0cdc0c6b4505090782d4219a919ae8658065b01a900d3415ba18a504004237216a10ffc169203b9224f8127e0404440f010391ab686b046b3a1ab80d6206b4037b0386c0df805a64593031ed17e60b6e45b782d5d1a64869a432c032d80ccc0cd70b2d8474844382fd8123e8d87436221ab81abe06f6070d15928200211b90a2885a843ff03ff817560ba602ea02d5d1a648d33434d234dd0cb00cb3065b032ec0ccc0d070348019d019ee0d27034c0335c19de06a8065d011d12ca6078a430c0596c0808883e0537020ec15e6889b444b22b280902059a43288143028f4207810d6040e444b2357910ee0d5f0362091f8237214510c6084e402512251d130c087a0a978226d112c84b405438120811fe16334573217c00c1404c6450d8c6b8237214510b5084910ae4a11d1174c05d4066ba2d5d196c1a6a0800846e428a216a10c60960c45d30175016ae8d324699a1a690cb00cb3065b019981a0e0690033a0349c19ae06a8044da2259128e8474454382a1809040481047f820f815cc8c4603050312c15e68c6b4325051e823725775196c0ccf066b8225908e8886a047f8269c2bd2040e442d0126812be86c846c921b292b30957a43570357c1acc0c3a030a0365c1be606b8036701af016dc896b025f211a916de55421ab68d5e435921ab81abe0d6606db01b601b54052644ed2282c4d7410010cb40cea068781a682ba609474202214d80a5c151a0b508a6e02500151914b62d5e123e95a746c3a2c98a58c56d028a411b90a2885a84248828ec08e8866a466ba1960196c06a4034d0314d0c548c2e060b8b57892fa221c0da4891f46b30d8b8657a4fb90cb0065103520c538565014d02b22887b044da2a39199e8cb61a1f091f4acea1b111b148d5f0358838681b640c7b461d09df848fa55551b168d660dd9085612bf06c846c9a1ab80d62070c06f7855d063dc100108dc8aca029a02a390d0c8d0f432c032d8195e066a06678101108e8886b089d08c615fd05564a598dee8223030fd09d8094a0445891f83642364d0d5c06b10aae237bc164c169a1756255e2a5e04b402622262d14362f9a1ab6085a081d0b0e05a721bd91bde86ae03588356c1aee040e442d88db820b0234c081c8b4e4aab0d5b838601c48a9342d3911b48def43588d77835706f68563a247d14fc8d8a435886e28aa6a2078141622da1416551e15dc8c6b42cd2353d19661a620ffc077e460d012d818a486a446a52196019660cfa0673033fc09ac0932136d05264261236dd1abe1b3a0d5c070c18f70b4e462f237bd0d621c2a08dc8ccf066b952b84370474823a221b844b41088207410390884247e193e31ee180c8e0643588364ca3c423790ffc14dd44fd813f81c760e7703cd249742636131d02d3227c829fa950808ae053c0180c8701470321ab80d620d5b06c984d844b3451fc12b40c064380a1ab81ab606b606f98103928ee093a16dd14f24a3f8538c180c8701470321ab80d620d5b06c9852f02074457029ce901f46f9a1be90d5c0d5f0380835b80c04855226490c064258238190d62364e203e8df34357036d829342599105c12c20ffc135a0397039781d360764079983ed80fc813e00a39a51fc294614aa0a56810392960147705b7224e80a6409f2046f252ec297e047e48d4a37bd0d620d9329790d7b435701b2010b4259e11bc8b7b0a5b852c823f446a510e40dee4559a357c374435ed0d5c471211bc86b649ee8d6e846f2356d294e1ac211bc8df346fb21ab80d6206f606bf11f3846f22c9c164c047e46bda1af91afc86c043570357c0d6206b4036401bd81adc06e10707038980d600df6070f051dc081c8c7b45b722d3928fa8bbe02ef02c28088c0a7e0563a11111326094a264b084e02120ac78405051dc16dc893a042d027c84b3c1118094c05d002220ac789bc2174827b285800a1122c9c235286f646f7237bd1be486ae06af81ac40d680d5b06d3836bc1b660df3038601c480d8406e803880364c1b7609f20a2922dfc27ca095f49ae840e828a21ff816dc8b8b05cb02e5c0bb413804563a15811fa6850a051f021dc2848040e49ae8211c110c095f43b924e21133c0c8e028801e2909e407fe025b024cc0efc942b432c01a90161407d447cda18601834314a0ffc0cee067b01a8809680be6098d0a661567087227770c260c8d08de423f235ed0d7c8d7e46bfa1b010d5c0d5f0358835980d6806c806cd81bd81adc0e260358037d81b340e1e04f901699164c0c7b49fe8103928060b6e45bf821684afc1118172c0b97064fa2b1d0a24111226ba095f45bf82db9172c0b97064fa1581147c051202a902a9812d6130208e886580cd506304657a19690cb00cb6035201aa018a4860a18d70b7f05bd82df812be882b156708de46eb2375d0d5c0d5f037b01af88f9c2379273e93b809ea04df423f42c9c23528872081f01bd91bdc8def46f921ab81abe06b1035a01c300e2406c203740364c1b7613bb451f04e01172c0b6e45bd82df8559c4d7c121e841612bf08de451f81488169c903e037b237b90d5c0d5f06bd81c300e2406c20374011f9164e08720487a20d815668b7b05b722e58193e0bdf18f708de49be811f92352903e037b237bd0d5c06b106ad835dc1b26040e49ae827c89c742dec0b7c191a12be8b7f05b722e5c158e884711b50c7b4513a2779135c89bb04dd01919154e243e0a4c8c9f02848c7b86bda1ab80dec2d3a16fe0b9616dd08de44f904da82352047e46bda1af91afc86ae06af81ac40d900dd703581363837b237bd0d5c06b106ad837581b260966425824d74105c103a10e4041a121f042004230ac782171142892e84c6c2352131d083d04c8023a60c064380a1c091c0c86ae06af81ac40d6c0d7b06cb81b800e0c070c038901b381b260b4e446f211180b4c8b1b0593017b808fc92a8463da1020130c096b099221110154c0ac7499602c2814fc8b9e064fa28f8260416180b08053802a48259913d60a3f061f8c9f822301581158c884a088908de498aa2c6c2d34375924b6375e0dec86f84357035981be60e0724af08de497722ec80bc205e0080fa256c095c0df3437d237d90d5c0d5f035881ae80dec070106b70363c0db006e106eb838381c4c0d7e070d8180917b40c7b48d4811f908a408a60236246a011bc88a6045381020966c2379180c870147032381d0d5c06b106b301ad81af60d8e06d781b801bac0df3038301c300e24122246c9836e80df008a604538102011d612bf05a721699164c0c7b496212cd85eb8b6e822301110158e85d0053f212a915ec09eb028804ee8253025280a240c9f458791a585a7211180b0c0584095881110158e853802a482db9095489eb049b09678288052684c30129812940c3f02d322c9822928c7b451f8c9f895302c3894f4295814ae0ed748e72158124be8dda435a0da6846f2491d11de1256093ba1ab81ab60d8706eb037cc0e18101f0603238191c0e86b106b30364c0df005a64593031ed144c1282020721108158e8426123f09f2042d096685632158108840b9e057b0a7e85eb8154816dc8b9e0ac108de437b01c040b4c8602460322c980aa40bb2080fa1be91bec8d5f035881b841bae0e26070d82b190ac08c7b42210246c20f629fa110e0511133706d04368a1ab81abe0701037d0407c603424a81d4c88870288826690da08da6435701ad00dec070106ed016990c048552158d123d43862386d0d5c06b10380837d8180c901f473591fa891c01cd81d4c122243571225890c048950d5c06d006f98407c180c8e064703a1ac41acc0d9306dd01be00b4c8b26063da144813e442ae1b9e070108ea8c06846f235ec1be6047e480f82c9c180c85a64703a359837c4237912540e6b0903a1ab81af606d0023f2265d164e051202d3231ed0df08bda06b30381c301423791b6c06f603808180917b40c7b42890265d0da28d5f035f041f423f423790e188e1e435701ad00dec06c008d4847e88f80475863dc2f680c048701438121ab81abe06d006df01ba009988abf05330556846f227ec09fc0f1b03b52407d1be686fa43570357c1b6c06d108ae2256c293447443864470c239c101f46f9a1ab80e0205ee0c0508de452b0295c0e7c056048db0375908fc86ae059381bd82d34168816740c7b45ed018090e0286ae06f98407d0a540a570aad065118d711aa0ac10d7b435f21b010d5c0d5f035a01c041bae0e1e03012158117b40b3a18f70b270b4d094a02890327d161430fe11bc88170433010d0101e101f437d2357c0dc20dd7083d21589166c29fa11bc8c064380a1c091c0c8e0743570357c0d620d6606ad835ec0da00db303700372c1bac0df306fd81c180e1807120361036f80dd00dfa070501c401b260dba037c0456422e8847c08a99141846f23ffc22ba89fb027f027f81cee0f1b03c8231bc0ed4899744a581298081c8b6e449d014c817ae0b8a4293227cc13dc184a161c450611bc84fe04ff099784938125012540ea64258228fc4cbc23791ffe04320433010d01c8e907a42b1216880a902aba0b440b26083b8c7b83290c6b825822599105c042c081d08de47ff8435022420ed7038c01cd80ed8847e4593841f516740c7b428482f680c8c912a04f9012c112cc882e042b040e821d090f88938289c13e4149a129e094e05b721039170c0872156708de488aa205c10cc0867021a0203c20f484cc42b122cd8094c29fa11bc8fff0874011f9220e852a052b0295c0f408560459382ce80aac8bda18f7107d459b0168816740c7b4284843d9129604a605b7229f817ac10ce02a80158913e409930a4d10ea451f812c112cc90d1041701919081c8bda0443021180aa0158a1336888621c908de440d023ac2116430211bc8fff023f2436d0a5407a04593817b808742ace081c907d424d010e00b4404b1420b090f84938125013e412c20a4c90c8450f10c184a581298081c8b6e4439014c8559c12c112cc8b87041702db9081c853c0ba30c56187d08de4836211f908180e6a039b239ec1cfe8e97074f8101816140b0f04f903a2d0ea490a105b722998094c10aa08370526850f0144818f68c3e05ed02c980ba285a642af055685b784274126c12c2164c31ee0a2885a8449d825281ce484f2050b81860117c09cf4340a341919660cbb0699834ac16ae853615e70b2e083d041f4210641b212cc89674253024d85b741699164c0c7b458502c3c13e441de0b4c89f220d10af6193f08de4433010d05634237908fc8736428901499193e906e44a50129861fc12c112e6265e11bc8fff072381d0423f423791ffe0b270487016500ed8852642890c7b882b88de846f24144203e8df64358835f81c36105403c8839281d0c11fa17de0bf203b50c7b875322fc875bc1e8917e43b5e0bc20bba075983cf85b7410010ffc076403d60404880f040f8805417700bb02dba161c10304565079e86f9a37d90d5c06b1037b035f81c36405e0800846e47ff01d801e5607a803eb1028831823ff80b000b0a03d222bbd15e48c8f0b35047442022335d196c196a0b508540052d82bcd185c2d5e1764401e0e028e074357035981af6070c037c02379169c8b4f459302c9c18f6859e08fd0d5b46b3a1ab80d680701037e0301d0c0485ca05dd0b6e8200211b9195e066a020223c5c1e9611d2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21450 25545 == neg 8 ||| neg 65 ||| neg 76 ||| pos 80 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 65 ||| neg 76 ||| pos 80 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21450 25545 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 63, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.scInitC)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 0 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scIncC 13 4 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 65 ||| neg 76 ||| pos 80 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125)) (b8 : f 8 = true) (b65 : f 65 = true) (b76 : f 76 = true) (b80 : f 80 = false) (b84 : f 84 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b113 : f 113 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 131, 153, 160, 169, 173, 193, 212, 227, 251] := by
    by_contra hno
    have : (neg 8 ||| neg 65 ||| neg 76 ||| pos 80 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 106 ||| neg 113 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b65 b76 b80 b84 b86 b96 b106 b113 b125
