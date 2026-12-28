import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 43433863667727)) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 1220629))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121508719730843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 17044242358287))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 55528894308389)) (.fork (leaf 29140078338053) (.fork (leaf 55528894275589) (leaf 88255274414891845003001860)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005338427527)) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743823) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 93089501971846011145191444)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)) (.fork (leaf 134702859460787) (.fork (leaf 99517816152213) (leaf 103915996881045))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 105015642841255))) (.fork (.fork (leaf 100617327796375) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575601)) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (.fork (leaf 125907571875973) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 127007083520135)) (.fork (leaf 127007486173319) (.fork (leaf 1646665) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729259986953)) (.fork (leaf 57729259970569) (.fork (leaf 57730333810761) (leaf 57730333745161)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59929625468997))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 61028197523471) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 114912858267791) (leaf 131406606508239)) (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))))) (.fork (.fork (.fork (.fork (leaf 123709085573321) (leaf 123709085573265)) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (.fork (leaf 1744981) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 1761367)))) (.fork (.fork (leaf 65426781003847) (leaf 47834326425623)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (leaf 142057860602721072089546950))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426767385)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 69825364353055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 123710025179345)) (.fork (leaf 141302345490649) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15772475619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 16309379299) (leaf 15772442787))) (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66528037642313))) (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))) (.fork (.fork (leaf 61030211084387) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773255855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 70926084202605)) (.fork (leaf 70926084186217) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (leaf 140204310192311))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))))) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16846315739) (leaf 16846250203)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4292895) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 4276521)) (.fork (leaf 4210987) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4211015) (leaf 4260167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (leaf 4227445))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4473225)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4424085)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (leaf 4440509))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4522431) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4407759) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473305) (leaf 4424157)))) (.fork (.fork (leaf 4489693) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4473337) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (leaf 1335435))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (leaf 1925131))) (.fork (.fork (leaf 1138795) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 14362001427)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 942099) (leaf 1990675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 16643981331)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 112160387203096)) (.fork (leaf 117657945423896) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (leaf 1925283))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670)))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 14698512460))))) (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd313e48248c3e460d8d19148362c10360b3b0bba85b4c7c530bcd057985ad415661feb0bc585aea64531e890fe9838ac2fd60ddb06a485f0c1ae20af30b5a85b4c2eea3471045d49f26100217db0fed820ec1b16178b042582eac3f56082b04ec85c243e820d389f64c20043d12179d0f6e85d6c11b60adb06c58212c1c9617cb06958292c761233f1058485c245e930b311d44835224e930ae506fc8301256930de506e18952246932081070987a625a93179d117887f4a4a93179d063c831ac14d60d8b0bc585f6c16761f5b04918a9263da63249859e87b724493179d0fe982cf410c60ab31c24c37941b860923063c85f6c5f130d8b06354de2617860d8d0b914ee262f3a1fd30715834ac2e560d8b04258392c2fb60b3b046d836ec55e13e89847a85dd41b1a16b49344c598c3db93a898f388aa263e6217809944c30e418f12289863182aca79133a090f618d2263fa617cb0415828ac1b16084b072582aec10760cbb10844ec263d1217a906d48352246131fd3071585cac1b160e4b0bed82cec1b76210984918f8262da61ed30609898263f660ab29d04c5e742f9634310bce828ac49e20e4b059e832ec3da528098f4487f4c19920ac90fca837941566086314a84afc61662170899f8c20043cc217610bc04b7c62f3a1fd304c587e2c14960d8b04258392c2fb60b3b0f5d82b6c55e31ed30f6e88bc6167a08631678c248c69e30dc30559493c62f3a1fd30be5820ac14560d8b04258392c2eb60abb041d832ec3dba09230f698370c4ae3086305594e5c61b16084b0bad82aec10763b109738c200418c209610bc04e9c610d21f8d0fb082c2411ea2c7186158d1c618960e1a9238c34fc116e0bff0f978237c13fe0c0f1498825ba4f63179d0f56823d410360e1b06c58312c2eb608bb1cd8c7b74536316630f694c6c611b216791f58c7ce41bb12eb187018a4c26d630d3f045b82ffc3e5e08df04ff8303c7c62096e9a58c2c442f0124b1868c8246411c928b18bfe838643db120b1872585b2a7e631f9d0f6c85bf411b12731840087e2c1b5632110bc048cc616620d489e98c7e343ec22bd116e8823d27263084b0f9d4a4c63f1a3e309898c5d6c3db9213186ec879e27c633c6116b08fd843e9616cb06c58392c2eb60abb051d8ec4268631edd1218c362c2eb5383184918a0c651a21f3a9818c244c3db92031863187b4a7fa308690fb08af447ba217089de8c30d43db92bd1843487d843f1a1ed09ee8cd74410552dd1850d8d74610960cca92e8cfb442e7539d186c582cea53a30b3b18e8c362c11d521d18fed8fb462f160b9a9768c79ec1a0e17489368c79ec100d3ad18fce833f411fa090a9168c7dd479a3083b1668c212c143534d18b8e87aa249a31edd04a187c8a51a3084b041d4c3466a8217489068c262410660d07065385d9c2e2e26510ba4836742d521f1d056a87dcc17653951865382b5252a30e4304b94c54615aa2151860a82eca7ca30e0b05d94b9463cf60ca69b28c7c74176526518bb385c5c6c020b9c9928c7e7415ce0a17069e8d1461ba60cfd0be94e14610021e890bc08352411420ba90f684de4610021e8904088304415a133918fe98d7046bc21f2296c8cd704156535918448835224b2308db042587aea5323087b06b34c64618020d671e60821ec19c21ee116084ea462f660bb29548c5e743fa6098b14488b5825923179d0fe9838ac78c2289186c58360c170635809f88c7e742d7a0dbd0be949c461bca1fb89d88cd70440212b118bce87b742d6a26c10fad4b4461be20a150f5449446100234010f444a44610961f8a9888c27a43d81211184008598446812e11959082f4a6c230bf50f7a4984610021681069b8804264231f190bac4884614f60bc69e08c21ec58231fbb05204d04610021fff065a82a84103a1f289008c5e743fa62be105c1897847b820ab295f0c5e743fa60d230b918360c6bc3170b0559497862f3a1fd305c18f68263c3179d0fe98228c166e1ff7069785d7c2dfe3c6116b08fd843e9616cb06c58392c2eb60abb051d89e827ec308010f448e9842f0209910b3087b4469421fa906a44b5862f3a1fd304c587e2c14960d8b04258392c2fb61ebb056d89e8274c31e8905b08e28444c334a106a44f1862f3a1fd30715834ac2e560d8b04258392c2fb608db06dd89e866b820ab30b858f7042e463da18f6187b725b431e8904af835224b4309ad0b874e68656420cd894d0c262414d21e690ba44fa861c0e0d07043d879ec182e0ae7159085f4a45430b1104e84f2863d122c210fe94d28617520b910f684e2863f520d1104e84c2862ff60807043d879ec1a2e17671d90cd8041b392b218fce8220c16060d3c9e90c20043d12179d0fe98d0842f0209910b3087b4417521fa90bca87c8c2e4609830f6187b74584308b306a44d08610021e890bce8204418220a37069b85b443dba17950f6185c8a57831e890fe98392415653dc18b858390c3e4535c185858370c2e4539c18400823d412ea16610bc085ad4171626c18bc587faa75830a890b4485fc42f620a409e60c7e741ace1767043d879ec3f7608e704038211c1a7a168905818b9042db12b4185b0838d411e9234185b085e027a830d8b042d4b5062f161fda9aa0c21ec1c0d25418f6e8e5062f020adb07258292a42830d8b059d85b4a5c830c010fce821642dfa0a411920c7f043db1224185e482e727883087b0f3d87eec100e3841852085fc41511304186008201c108e3b810b4487f0411b13b818600859ec100e0a4105f882a225b03087b0fdd4d6062fb60d2292c0c26f411b139818432827143f2931818600859ec100e0a890b4482fc475030bb105204aa0613121f870623821ec1af60e07060385d2413e20a889840c379441030dc3053c4fc0618021f9d0b3d8211c3d8e17c70573823643db216fd069e87af43d0a0c8505d885fe42f320a409700c33e41c7136019200820ca4c030c010b3d87b1c2f8e0a410bfc82ec411093401940085e0248030c8b0b4582eca50031f8b0425834ac1a91) (ReplayFast.packedGroup 6 0x93b041587cec16122c390b69482d61002179d0f6e8f2242eb61f5b05848362c2f160ca10bb882dc42e420b3b0535834ec610234389f1ac20042f3a26d50f6a890d443ca1f690474820bc70aa2a5513ea490d61002179d0b40828dc3dba3c890bad8b4e42e1127d5840085e7443ca1f690474820bc70aa3a5506f287f4c166239b90b8487b4c2f960d8b186c49b5610021e890bce8e0542ed21f6904748215c105e3855152a8e9541bca335506c585f2c2f56170904648b80266ab1fd3055d82acc18c61ed312aac2cc47371395586e382f1c10f60a7b07038345c114e29a1146c4e9567aca1f94952ac7a243fa609150664859942e1221950be54e1563d1235950f6982cec19760d8b0725838ac18d60a2b06a482c2413ca0e290bdc4d6563fa60c63148a824544d2a219586c5831ac157634f10fdc49a563d121fd30fa585f2c2fb60b09138a82acc2d760dbb0bc58392c14d6172b0bdc838a41a9127158f448370c12461fb9051c829ac2f16092b1d5283522722b08f305d94a4563fa62a150559837941b861f950fdc8be243dd52a158f4482aec1b760d8b072587bac2e5639649c0ac20043d12179d0fe98c7943d020c110508828dc3dba2b490bad8236c1b16084b059d87aec53cb22890f694c79659ca21e5840085e743fa6178104c58b7c41b160d8305c185f6c12452ce5840085e743fa60bd50fef8c8944aca0c631e628362c15760ab306f28f59418ca1f949eb2c37ac1096082b15f84959618c631649cb2c352413ca1f9498b2c7a243fa62465055982aec1b760d8b072585f2c1676172b05848eb142da5246586f28370c3d122aa506c587d2c2f961eeb0bed82cec16121f95049185b4c1c260a13051c8ba9410960d2b0b358e8941a912ea58f4482f2c2de23aa5871483342554b1e89071585aac18d60d4919928ff64124634e9041d838a412e2084b1840831e43d320dab11624cc963d123a250fca837ac1096082b06d587cec161216d3071488d2418f208390fac4e89618722a2585c8831e2644b1e890fe987b4c1676173b0f9d832ec73720d8b0bc58212c1c960e2b063582aec17360deb041d828ac16120b3106a4827941c521f95136282acc1b863289049149b167db21fd29d62c352412e20d71108248b163fb21f589e62c5f2c57e12cc58f44820ec1476084b0725820ac2d9617090464827426e8b0801154885e02768b179d042e8317414ba165d0f2e8dae474120b090b848e81410021e890b8085dc416e23d8506648be143da60b3b0b9d87cec1b16178b042582aec17760deb14044be162f3a0863059e8c0147fb221050b6948e1617f20cc49ec2c20042e021e71103c496163f76167b043d879ec1ace17171d904ba162f4a08049b42c20043d123a09058485c2412620ac1103c827941c52097106b88350c7e0920859e8c82aca7e0b3c0504318c0142da6210506e18248c2fb6083b06c58212c2d560c6b06d587d64469121058fe982acc132616bb1302c5e2c1a753a0598bc8f7e2540b09d11902c7c6c2f1608ca9e02c20043da63bf9065d82b041c962bb89802c2cec3e760d8b042582aec10762d489dfcc7b4c157a173b0bc587b6a7bf308010f4487f4c10d23cf90452832943f2a1eeb06f58362c1096098b041585e043e6217089e7cc20043d123a0916f882c242e1217810fa0824c440f20e29066887d2c199616cb06c58212c1c960abb0f9d828ec5a921ed298bcc20043d12081106088284412920869066887d2c19960d8b042582aec3e7622490f694a1e61c960a3a983cc82c4147520798f448ee241a912fb985c68250c4f7308f51e6887c8a57730a2b0b844cee62f161f1a91dcc7f4c1b8625e112c882aca4b730d8b0bed4e6e616760cbb06c58392c1c560a2b185c4dae610021e8904c082f442fa20e4904fb85fdc7b3134b986c5838ac761138b991848d22461733b090b84482e6100216c1066085c247ba209d09d9cc5e74117a173d0f698f4e650621f22969cc362c6a730b3b06a687b4a727316d30fbe82cec1b1609da9f1cc32d42ee217750fe68f50410352a39863d829ec1bf522398b8282b1278730a350bc04b0e616e224389a1cc264c2da524398bb88264a70731663055e4a0e61b1617ca981cc2cec536120398f9087ee27fb30de506e18248c2fb60c3b06c58312c1c560beb1d8487e526bb31fff05cd8796c15da174c98ecc7ecc14e60b4c9f6cc79cc16992ed98fe9838ac2e560d8b072585f6c16760dbb049187b4c1b860c7305594a3666c020ad4986cc2aec451120d98f4482794122a0d490564825ca76b31ec3132c8cd662f3a1fd30b6987b4c16fa0c13043c831ac14d60d8b0bc58d2642d762608932cc7f4c16761f3b06c58212c18d60abb041d831e412460de5182cc5d0c156520598fe98262c3f160d8b042582cec69321ebb1f0448e661b16098a9ecccf2241a112d998bce89a642cfa16d3059d832ec1b160e4b0715828ac5531269991848d22455333b0905844ca6612521f94914cc2cc4793317810f38835226933179d0bed82cec1246167d0b69482662f3a1fd3168c8248c2cfa0ac30b6982acc16763d1986c582aea5a331fd30bed820ec1b16084b055d87cec15660c130b694d8661c520c78930cc5e041ae2093106a44c8661002179d0fe98218c167a08bd065e8a7a467e234e91e7485e0415421775040d8286c1c360d8b04258312c1576083b045d8aba253d31fd304c587e2c1b16084b0bed82cec3d762ae984918cba62da622e9857982aca79d3080105008c9a269d31fd31ab48362c1c560abb1d8482acc1612082b05158212c1c96083b065d8248c15e616d29ab4c7f4c2f9617db059d82c24124616d31d8482bcc2e563a6985598392c1b7532698fe98e2a4635227a906c58206c2fb60b3b047a85dd4124616d306c68f8a24f531e89071585fac76120d490494835c43f2a0deb04258286c7d1131a98fe985ea4126217090be5820ac1b16084b055d837ac10760ab30fca827cc124538a98f448325456520cc90b6485c243d821fcb0bc58352a5653)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1d04ca828b42e46167d0b494ca8e5e461f9e9151c28dc17ae37910fa58332c1b16084b0bad8286c69fa2afc9791c200411ea1f75157e828d4196a39409191c20043d12179d04348ef0c1b161f4b0be58206c2fb62bd104e8823d43eea08a1066085e044a220a4b071485e441c960b09056d8265455fa0c350b91879f456213bc38f4485e7413160e2b0bad82aec1a923b1d16618332c2d963add04258392c14360a3b047a87dd42e4622c38b9e879f43db92cc3840087a2457a209d10f48838a42f020cc10fa0823d458e20e089da1c5e743fa60d8305c18348c2fb6083b051d8362c10960e4b04c5838ac143616cb047a87dd4146a38509921cb24455220d23183c8fd8268871797065b8e10e7c6228439dae8d3f2608708010bce87f4c6e060add0b6e82a8c2d4608b3069b85fdc1a66166f043f821a43ec228030fa58332c1b16084b04c5838ac3e56085b06ad820ac79420d7104f282e441c120c2d0f9882cd4682217809b81c5e743fa637fd046e833741b060b830fc1832cc146e09f7062e831bc10d21f61140187d2c199616cb06c58212c1c9634750415828ec1612099505914a00e3da209d11a5082644162225109bfec200446fa1757053b8353c2d3e16af0fcf821a43ec228fd1a7e8abf410360a1b06c58212c13160ccb1dbe4abf62f3a08f50fba830d459fb08b50f6e4d3f62f3a0a03040187b7251fb08010bad82b6c1b160e4b0fa58292c76fb1ed104e8826446961237d909e8280c100608690fb0889f452fb08010bce85da411d20acf0fa18324413a20d3910ae8232a44fb08010f4485e74637a09af0bd78255c176e1edd0bad8236c15b633dd06c58212c1c961f310fa5834ac149617810f688a6f63d220d4898dec20043d12179d145e87b5413aa0ad706bb835d410360a1b06c58212c1c560ccb11304a2f610021e890bce87b742eb608db056d8362c10960e4b0fa585f2c1a560a4b1bc88fd8417a217d10704484f63fa61f611c1e87d2c2d963add06c58392c3e861743055d828ec5b220bae9c1ec80f46fba3fdd0567480f615be3fdd8648821a413a137dd986e82ebc3eee09d71f184cf763d12175b046d82b6c1b16084b072585f2c1a560a4b06a48ec2467e20d7107044eb763e9616cb06c58392c15760a3b174e4d37618021f9d057485ba411b130dd8bea88c7411ea3b1d1baecf4641035275d86c5838aa76bb175b046d82b6c1b16084b072587d2c1a560a4b1fb04a5766ba209d098aeca4443d75215d8bc587eaa7cbb0d8b0fa5827426cbb25b90715499762da23a5d86c587d2a54bb1f9d041985e4c10a60bb3069e85c5c70bb1e7b05734a17610661fbb0b3d821ec3cf60c970b8b8e452773b0e4d07164ae761c3a099c99cec2fec184e1f4504628314c1011259d8520834643d09299d8fa183244540a090c9f4ec79c416112e9d9d8e87c8a6d3b1e7b0b8b49a761a2e0bb29d4ec383c13621689104e888443ff52c9d8b8b82ecc2ece24ac9c4ec31ac1576308105594827618021f9d057487ba41109271d841a85e02763b1fd305858d782663b0d8b0bdd48c76171a1f430bea89ee26a3b09990b3c494763ce217809c8ec23d458e21708988ec5dc43e6225109f0ec7cd42f012e1d8fc387b9c4c3b16830b6c4e876154e0ad4950ec24741765321d841985f4c17a60b731a0ec7fcc1765241d86c58212c1576083b055985d0c3e452fed8f9d85b4a6fdb17db0fed8362c2f16091b0f8d827d441d92ded850c834f26bdb173906c585eaa73db08850542828642fc521ed8600831ec178e0a410be082f0411092aed852c82ed43f4122ed84c48341c2d0e34d10ba4493b613da0bb29c76c5e6c1096089a9876c96e43e4520ed8bea838327edb0abd0b6d87b6c1b16178b055d87f6c59e1236d860087e741046167b04038211c2f8e09e705208306417621ed91f98823641112168304a287af42d092c6d8fa187c8a68db1e890fd482ea41a91286d8bfd821ec3f8d206d86008aa04151208d90bfd8306478212bad985082a22675b08010bce87f4c18d6175b0f6e897843f062039063c486b62f3a1fd306c182e0c124526ad8b3182332755b0a1d05164aab61b16081a9956c8b443e4522ad8f6c8fcc419060d3c9a56c21a4715924ad858e83672715b08010bce89cb41a0208810f2e85d747c69272d8bce87f4c639a37cd11168ab3417061f83062e82574124625f50bed820ec1b16084b041582c242e1209311a3a488b610021e89060882844146e0e010b808ed147c6a1ec31c188cd626f9b08010f4485e743fa60d8315668304414220e010b808ed1476b23e3498e6c20042f3a1ed50580832042cba0b5d1c0a4ab3610021e891e4482c242e12224d0498834c411920cc91da2897d43d8620590bc0832841542393906098a534798a0d8b12a6c7f4c729b0abb182c4a5366932092306c587f6c1076178b042582aac4e621fe91026489363fa6210d16468ee34542a3fd905598318c5f69204d8bad897842e72092313c6cb5043f553b8d840087a242f3a091505328bb64413229e906a48f6141c52097106b885e043fb216c11f8288ee43dba092312dc85d6a591b0d43061c87a242f3a1fd3150a8c8341b160e2b063585d6c2f760d490f6e8978413ca0e29069485d0c14f20ab305be837ca421b32f51c068a854641a0d8b1a3a8390c73e9320d8fe987bac16761f950f69837944c11380d840085e743fa616731cfa8362c16761ed3059e88ee43e6225f5102c8cd646beb17210bc0497d6736a21e49cfac7a242f3a1fd3071582aec68ea0d490559821741c522b48997ac20043d12179d18ba8bb641a921e710714825c41ae238491eba8362c131634750bc0821742d8236849ebac7f4c167634990b6987b4c18e6210498bac7f4c542a3fd905598bed410c6347506c587bac69321f9504f2881e268eb1e890715831ac2eb60d4912f0827946c312fb58f6982cec2e761f3b06c585e2c10960e2b05dd837ac41b21f949cdac20042f3a1fd3044083204416a0d8305c182ccc124617db041d8362c1096) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x211106a48d1b4196a2d930fba4beee19961f1104e849eee75760cf9179d4aeee1002179d041987b5413aa0e3f05d98e5543f1a0d170b8b8c62c10f61e7b185d87dba75770833042b834bc76560bb31caa8345c2e2e087b0f3d8c2ee2ff60de70f638df2a5e7708010bce87f4c54760ca30551834dc2fee087f046987e34167608bb06c58312c13160e1b0bc088444196a1f74951dc20cc4c360bb31caa8345c162e1717043d829ec3cf617fb06f382a1c118e0827040b87b1c6f960bf91e4d8876c435a17bf0b8f820ec726238ca90edc20043d12315b134d8204418220d5705eb82d5c3f8a1f8d05898e32c16761f3b06c58212c11d60ccb041d85b442e460b1506618b56c7ab70b510f544b56e131216710454831142e320b7898adc20043d12179d05e885f443fa20e490f8085edc19ee08770fe28258c3f1a0b131c6582cec2e761f3b045d8362c2f16084b062585aac11d6175b055d82dac10760e1b0422828142e46381306ac825f42d31269b8fc68a26c19de0d6f18658e32a79371f9d04f8833143e8a0dfd04a94a26e3f8a209a984dc84447025209b84008258c3da60b3b0f9d822ec61960d8b04258312c3f3e351b84c5838ac19960e1b188dc5e044222346d0fba822843da1261b8fce820cc1b4617a3059b87fdc2dfe0c7f0fc68c32c71960c9f04f8833143f8e087b0bfd82224176234cb05f748fae15f236eb045182cdc3fee0d2f0baf838fc2dfe17ff1758879ba6dd7083305d98e5541a2e1717043d879ec2ff61f8706f387b1c6f96316b0bfe87b6413d20e0305ff87cbc1a7e09ff0bf7826fc2f4a34fd0fa1832446bda175a98b5c20042f3a2471193587b5413aa1f6f0fc68c62a64d71e8911d5825241aae09570fe28258c3f1a1ed3059d87cec1b16084b0bad82aec107635c1130848eae765639ab04fb85fdc44560bb69cd5c7f4c6d56272b065987bbc5f960c6e9b55c5e743fa60ca30551829742cde08d30fc682cec3e760d8b04258262c1c56175b0665820ec7a41272b9ee58872a765708010f4485e742ed20ce90b5b8353c189e1fc504b187b4c1676173b06c585e2c1c560b6b06a4832c41409222b8f448f72c1c9217b70fe28258c3f1a1ed31015c2cec72e21f3a97e5c7f147a9537cb85d88222413e217f913008d7cc15093dcb949882dbc3f3e1fc504b187e3461961ed290e5c7e3c176e17af0fc68c32c71960aaf04f88222417620caf1a65c7f1412c61ed29c65c2f14162616d29865c2cec11760d8b06258262c2eb60e1b10888abf266971fe3192848d2e19520ad49ea5c7a2412c61ed3059d85cec3e760d8b0bc58212c1c561e6b05b5837ac1a92346d0fd2832c44e921f949a25c5e3415bd244b8fff825d410360a1b06c58212c1b96085b06ad820ec6f1235c1050e87f342f9a0b1305784962e3f3a0cf5057e85bd26317172d0b36825d41a7e0e1b0fe28258c189608bb0f6948a2e40b22df09e45c26243f76167b043d879ec2ff60d67068385a2456a60b9c9b85c5a244da226509d85c7e3468852b0b84c4820cc2cf625850f3d824741a0e17171328893b42e91210b8b6982cec1b161e6b0475827e42f092a0b86008262471a60a4105d88d14c2d1217fb0ffd821ec14f60e070b6382f1c17ce17490bfc82a143dda09ed04428d7ce1a3217e292f9c380c7c6139f386e185994156531f38f4487f4c114a08df0f8587e524de708010530835842f0132f396698243468da275d0b8d4d3ce2ff608070503821ec3cf6177b04738345c2ece09171f494edce10021e8904c5838ac7ae729bd0bc04b5ce69fa3e309ab9c32443e860b389cb9c7b94156529738f538269c1b4e087b0f3d835ec11ce0d170bb38385c7d25227384b885b9417092c738ba1824e268e723b30fa58232c2d960d8b0bc58392c58a61fab051d82c4464260a95059c48ece13a21f1114014b6ce3d763b1c9ad9c5dec2dce2b209cd9c7e1c108e0c47043d879ec1af60d170bb3899441c2e23529959c5e7414fa16989e59c7d2c15960d8b062582aec17d63b1d0fca482ce1a8631309f99c7d242e912f33840085d6c15b60d8b072587d2c149609d10b8885e026a6708010bce8d0cc13a217110bc08f8ce13161f8b05258362c10960e4b0bed87aec15b63b1d12684d0ce2f3a1f4b1d6e8362c128631309019c20042f3a1fd3046e8360c17060d230bed820ec14760d8b04258392c13160dab0b6585e043eb208c104e84db4e3f3a0b7b1ea985dec3e060d030b73834f259a7178d14ce4d34e1b1624d387158352271a709890fdd859ec10f61e7b0bfd8341c4ca2168915a9c2f242e91335398e885e1246a7321d06ce4f54e3f76167b12c2821ec3cf60c170b8b8c8744ca13e5384c587e2c1b16084b0be5834ac553132538ba48247449d93c53864c85e0258a7249304004d14e1312265105ce879ec1ace0b670f63821ec14f617f9070387c1c43da17490438820a25b271f1114ae8286a4b271e911cc9c7c441a91299385d987e642f2622929f49c7e7418da0b9d06ce8c87455270d030f81834f2452709d30f71834f25927166d05d885a224927098b19d685e025127174d0466821cc15d93f13858485c241ae2311c9389c350c3db93b138f4485d6c11b60d8b042585f2c1a5627e29289c392c72270adb0f6e4a44e3fa6175b046d8362c109617db0f5d8d7045427305919c84c84e2f3a1fd306c182e0c164534138f98828d4723938138bce8d3f4763a08f50fba87c8c2e7a2cfc93f1c352476120d7105844cf8e10021e890bce87b5413aa0bd5056b835dc2d3e088f0f6f821a43ec20d75040d8286c1b16084b07158216c19960d490f68835c42e521fcc9071c32d42f013f63840087a2457a209d11e318362c1b36165b15d18b98c2f02251105c5838a42e52178b062d820b25cc71771065a87a44185a3ca1062d85e2c12553c638f44838ac10b60d49071485ca4105930638be58818e486234fc9fd1cae8c2f021771065a8364475592ba3840087ffc2e220cc10fa08d68e15da0ccc92d1c5e743ffe1771065a836441612) (ReplayFast.packedGroup 6 0x37ef8bf88eb3a4fdf276f062787f147ede35ef1ef7c5a241c6224ae9af7c7f4c2f5a1ecf04b18c3dc3da61723059d85cec1b16178b047582aec16d60ab30402827cc15e60ba50bc282b5417ca0e4e9fb7c298c6a5e30af0f6949dbe1802296f05e28393c133208d905f2830645a1e0bf105204a5be70de0c01054485a246302167105d88393c148216e50bf882e1458df1ecf04758e7447195386f8bd68f2bc3d9d306f8fe982cd412ea081b050d8362c10960abb041d82acc1386172296d7c26246c020d170b8b8225c10f61e7b0bbd85fec2e0e1f8d115785d2418522f4e9157cfcbc795f30f70f9187d0c159d24af84b18e2be3da60a051857c5cec415f178b05b54fcbe3f8a0bc506278393c1362236d05f882222465f1f8f15178c8ba5a5f0d8b06b54d4be3f8a0a63043282012525f1fd3049585cac2f160e4b0535836ec745f27cf05594a8be2f1a0ace9917c7a243fa633cf17c785f6c1b160e2b063582aec1a9227cf0559859947d1d27cf86e189c42779f1e65040c8fc02679f09e511e7c7f4c172217b90635829ac1b16178b0bed85aec3e4635c1182c4db3e15120df11d67c22b43d9d2acf8fe987e5473e61fb89e67cd8041a2e1717043d879ec2ff6167b17a78ed3c76552f4f8bd6829b410da31569da7c3004151216890f788ea027a9f0ba51f474b53e2ce2354f86f8827c43d9e294f87278e32c162629d104224b93e13120833065482854151217fb0403821ec3cf60d170bb382ecc2dda099c9827ce32c16263353059d4be3e3e4635c113c7c7a243fa61743055982aec1b760d8b072585eac2e560d490f88831941c713e8f8f4485f6c3fb60d8b0bc5838ac3f560d490f888b802591f1f9d04198843c61ee0bc510078393c133209f11687821ec3f8e1fe70b6285fcc3dfa09529687c5fec3f0e1f270444823643e0a0ad49087c5c8c3e460cc310078a83c71963ff69507c7f4c16760d8b047582aec51ee0e4f058985e1413e630589007c2f147fef28f707274bfde3fa60cb3051b827dc435a083b1bdb8212c16c20a3512fbc286c11e939f78bce8233411a60c3518184fbde61ee17230f918d7044cee0b3b06c585d6c15762010967bc5e7414260ac319248234a51ef09991bbb4c3de107633d704258284c5fd9377798eb88db43cf60e4706638329c3cf229d7056a4d5de2f3a1fd314c38ab5c15660c631ee08234c6cef167d0f6e499de2f3a1fd30b6987b4c15e6167d063182cf477ad2477840082cec3e7608bb06c58212c1896351a9bdbc20042fb6083b051d8362c10960e4b04c5838ac143616cb188d4a6de2f3a1fd30fff85c8c3e463437061982b0c13e60af30b6982cec2e761f3b045d8362c2f16084b062585aac3cd608eb0bad8272c16d60b9b0f2d8332c1c3616990f6e85b44186a0b3d0f9e8250c192a0975057683334169a16b106e682014188a0df89a1bc5e743fa6254d06c582cec2da61ed304898318c2cc63bd78559896443db933d78fe985f6c10760d8b042582aec3e7629e494ebc79941bb131d78f78836641ca21ea905bc87a1c1af60ac6956bc2aec3d760d8b04258206c3f162686926bc5f6c10760d8b04258262c1436268697abc332c6eaf346d0f6849d5e2f3a098b05258362c1c96081b0bed82b6c12ea1f230b9e87b7262af0d0b0b45839541aaa1755046a8322c153a3a87057c820041802179d041987e345d2e16d50f6a8275417aa0d770667820fc1c7e0c81069f87b7c17660e03058b85c5c48960a7b0f3d8be1c135d2e97860085e7410663c170bfe8380c10060a03059f822dc17fe1f2f04578303c11be09ff06ff85ffc3dba0bb30bad8236c15b60d170b8b8362c10960e4b043d879ec3e960d2b052587e1c2cf63f610b6c829041b32096e9e0bc3004106627e7059f822bc1bfe17ff1b5882ecc162e20470b8b49f9e180208331af382da4119e0c2f06978f29a6bcf080104198d19c1c02090105b08859c55ce0b2f049f87bfc784d2ae79eb38345c162e087b053d87e1c150e20e70517830fc5a8d20e793238ce1c178a34dd1d338b51c2d220a1f04f887aa27acf083305d987a0c3f7e2a2719c382f146f8d2167845185bfc18fe338705e28d31a74cf264719c387a543da20ccb16688bc8a68cf0c01041987e346f4e0c570b6b838dc166e3ca69bd3c20041802179d0fe9820cc6d4e2ca704518328c15460b2f049f87bfc11a60bb31d9382cea6d4f0c01041987adc16ee0df70ffb8f29e6a8e0bb29653c200418020833129387a0c145e0c3f0b7f886b4176617db1d93c5c5c1b161e7b04c5859ec2f020a2105204949e4c8e338705e28d31c484e2c2715138889c2e9e25f304274a89e12be25f305374889e10663c2796a382eca584f1e9f12f9836ba484f08331be382ecc1a2e087b0fc38d374538d37c78fce820cc104608430621837743fba1f1f04cc879e47a8e1f4694e3c7e741066082305d98345c5a8e087b0bee830f4143e1f870f73826644c3934c78fce820cc10460da30bd182f74107a0c9f18f0827c43cde0cc504cc87f1c7a8f087b170e4b51e18023547858b85c5c14f61e7b0543859ec14821ef104a887aa24c8f0c010419831fc3f7e09df0fcf8273c176625f3058b85c5c2f5e2047853d879ec5f0f0a870b3d829043de20e510f544ce1e2f3a30cb0b6987b4c122616631cc3c7b74530f175b056d8362c1c96081b052589a1e42222f229d43c30043f0208410620839044c0e1e83071b837dc185e095f041f87bfc1bfe1fbf070187e3415f230cb1c65897cc3e3e0a6f04f88a26c13de0bb1044485fec10f60c871ead4981e47d60ab915fd85ff41c061f9d041985ffc17660d170b8b821ec3cf61f87057385b6451620b99069e4afee10662bbb13dd822dc17fe1f2f06078237c13fe17ff053f82ecc72aa0af90fc68345c162e1717043d829ec3cf617fb06f38209c102e1ec71be582fe42fde3c9b054f827143fa6227b06c587bac103617db179187c8c2cc22111128887e2c3f4a1fa9042587e543d761ee5182c489ee10021e8904c5838ac2f02)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x922a088c7a241c5608eb1139835229c23087b0f9382b52ac231fab1639598463fa60e2b0b958362c1c9617db059d836ec65d21722a108d05843fa57c118be58d4e42e116c118fe9831ac15763a2eaa08c7d0cb0216411855d910464b721722bc08cb4bc157558118f9189e34127148119a5687e3ae02309890fce820cc3cca081932f082054182a0be50ba48381c1a0e1707043d879ec2ef61f8706e387b1c15ce08971f9885fe417660d3d06f183212cbc31f9d056a8e5543e4e0ca7043d879ec2d8e08e70423823647e621ed904cc834f42ff21ebd064251b863d120b3b1cdc8362c1a6224d2b970c7e74108e0ae7115650b863ef216f90fc78a8bc679e7760ba70c242c176554e1850982acac9c3178b0fe55138614124e6125b08d37c19f22a2f2fb085be4eec233cf0fc757d86465e3adf34409c902eec31e890b7c87e3c92c20d4906328fa3c5f1d4b6184c48218415f21f8d3e30859ec3cf60d070ba48b53cf2c2081522b0c2d4445d979618fc79258468da297ca4b0c7f4c1c56292f06c5905862fb60b3b0f919b9863f661ed2a730c262416921f492230823546c020d170b8b821ec3cf617fb0b3d93184f8c30c010f708338414814c6196ff85a7419f264619eff88cba88c31e893bd087de43f1a16f90fc78cf3c1a920e2b149797e861b166fa18ba193e862fb61f22bbd0d6e843f1e08f9119751e862e2e7ba1927689942b7434f2128d098e84545e0cf9296058e862f5a1ecf28008effc111208070f3d8329c15aa096506278fdbc19f235ef04c68f7faa3430af9295085eb43d9e50010fc6830043dc20ce1052087eec10f61f271fff82b5412ca0c4ea950c30043f1a1ee10670829043f760c7b0b3d825ec10f60a7b0f3d835ec2ff61f2706b38325c104e171704e38322413627f40a790c59c473fe46210f8482be43f1a6b20ad90c7f2415a96b218600820cc3dc20a410fdd831ec2cf6087b053d879ec3e4e0d6706fd8231c1c8e171728908305475226dc0a890c262410660ad50fe487d9416ca57c0a710c7c8c3da616d30579898228c4352212510833e4d1023dfea510c263419f23dfea910dcf04545e0cf904c4820ccfd820c4f1fb79b70415aa0dc90fe487d9416ca16890bfd8201c10f61e7b04fd8291c3e8e0d170bb395f061bb20bb323208267418160c0904cc879e2e7831f270653821ec3cf61fbb04038b7fadb831fd3067282f941c9e7e4105c28362c19d617db059d85e2c2e4616d30b5d88ba2fd83083304d8825942d1217fb0ffd8201c10f60a7b0f3d8345c152e0ca7286054b0610660a890bfd87fec100e087b053d879ec2d8e1fc7068b82a5c194e17673fa082594a1830ad53ea08305475217f4184c4820cc189e0bf91fb79f50410aa1fc90fb291904133a0bb30f6787fcc88820cc507275f50610660ad506728305417ca0bb30727827b4fc820d8b0bed82cec3e461ed3052187e8c11e57e418fe9823ac15761785070982acaac831fab16a087c8a8c830989041987f243eca4a41950e82672e4830989234099e04189e4041054485fec10f60e070ba4830a4765544418fe982c4c71960b3b06c5823ac157639730bc250106131216711aa785d241c0e087b0bfd8f7bacf030c0104c49d6042ce239ff1aa785d241c0e0d07043d879ec2ff6167b1d4085a22eb030989041982a242ff60807043d879ec1c0e0d17065385d2418520815056a8359417660cf31ea789e3c3e45468184c487f14178a0c4f07278266460820be51540879ec1a0e0e4706638329c2e920ad504f88c6c41ca2206cb440c26242f5a0a6d0b4e832743d9e70012e8087f14178a0c4f07278266417ca53011687821ec1c0e2c8f0ba454c06131239ff04f88bb4446d95d01987b85c8c1986500122808b6fc189d450184c4820cc9002174907038241c1a0e0b070b83821ec14f61e7b06bd85dec3e4e0dfb04638265c128e0897056a950043cca0d65156f8376417660c090f3c85d1412155401860082b543cca0dd906bc836843cf14801840a8b23ae0032fff1e575400619ca0be518278393a7fff3f6f1af74bffe3f8a0c4f04b28977a77ff0e3104d88313c3f8a24ae9effca8bc53fd2dff86008a5fc151125ff8f588290273ff0bf1172f4a7fe131208331d6f82d246efe172d1c698a3fc2ff60807043d879ec1a2e0ca713288d80468fd28ff860082a242d121eb11bf7829026eff0c01113f8d8041a2e1717043d879ec2ff6167b133f8e9fc52ff16890f58826c414820c4f0fe28d57a4cff0a891d3fc5eb414da2daf0f67489fe637e0c4f0fe28b6fa68ff1fc904f68c54270ff0c01041985eb456160a410f5885a246e1617fb1850827b410f6091d134e4b6fe12c61ed30b9d85e2c16d62e8498dfc26c412ca25df131f8fcfc2ce234bf056a8329c3cf608071c3785a22697f0ce505f28393c54160b850bd68b1ba7e7f0833156f822243cf617fb0ffd8221c194e1717043d829ec15aa16c7060a82f94176617f904f6887b41051263f8fce8d57c111217fb0ffd8201c10f60a7b0f3d823ec2d8e08e705e38329c15aa0be50bfc82214150a1fbd069e82ed418b20d510fd04977e178a0e4f05f282b54194e1e7b04038c60414da3f2e9d6fcd37c66bd2adf8600859ec100e0a4105d88222269bf09891b008345c112e087b0bbd85fec2e0e174906148f33c2e5a36ce99afcc87c3d5a3d9f12af8ecaa6abf17f11d2f4957e54be20d10f3d8201c63020a89172fc393c2fe20bc51d2fcce7c3d9d2a5f8bd6829b43d9e249f0f3d8201c108e0c271c3782f141c9e0d9905f282fc43e8a08d90b8282222673f167105f88a53a7b3f0c01188f85eb414da1ecf1d958827c14820bb1124f879ec17f6080704448f27c46da0c089e4fc2624102a0aa916474927e1312083306838329c463d209f84c4820cc3f76167b043d879ec3e4e0d07118fc5c5c2e920815164787c74723f0ad5148fc35941765311f8600883443cf6167b0403829042d120bb11d954c87e13120c290ba48381c1a0e087b0f3d85fec3f0e1f270b3d87ab44fdd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e950f68588a62f3a67890f9185f6c3fb6083b06c585e2c10960e2b0f958246c3d360d5b0bad8276c157617bb0f8d82e6c3cb61edb05dd8286c3e766bc9047a92fc477a16bc9840085e743fa662c904ba85f54146a0c350f7a85e043dba0e21049083484a39259c98561859f415660c630469547263d121fd30fff87df4cae20c13048982acc89a2081d063187a541a2a1f1504b987ca419da0d48b164c20043d12179d0fe987ffc10ea0b210bc0825041a820b411c1c87b743cfa1735045a835f413ea0a4d0b69838342e9a5851068a82bb415660d89394856d261002179d2cc482174186a5d89047a825d416420d4333c485e0412820d4105a09052415760d8b0bd585f6c3e460a950b9c505263fa63b1d0f9185f6c3fb60d8b0bc5838ac3e560bab0bf587a6c127617bb0fd587b6c157a0d63055987a24cb22173904ec83254122a0c6506e183524f1e20df32bc48d7646fda0b35062887a4c3e520d853a2855e26139a0a4cb3c4c262c3f167b8986c58212c2fb67d88a5c4c844416c21f8b1bdb8212cfb132db30f915762610360a1b06c58212c1576083b1d8e9fbc43e4559898bce9d024c5121edd0bad8236c15b60d8b04258392c3e96081b06958292cdfe208011088823d4146a178104508dd5ac51308010bce9a2243cfa0ab52cf89e2242f026489851a8844411e9788984c5957c43f156889840085e743fa66e090fba8206c18360a1b2cf88362c2f16084b0561859f42d86098b071587a6c10b60d5b055d82e6c19960ab30fd9829cc68da1ed104e896424146a6050ac84c20043d121fff1db985e041b1208c90b9082874e0a16e098fe99f02416c221111bdb87e2c2e46084b056187aec60b1720985a185f5412ea68f12cf85f026763a5c098f5d8212c3f162110ba04c5e749fe23b1d055d87aec1b16084b040d85f6c3f1608db069187b743cfa6ff1908887dd29fe3179d0f9185f6c1b16098b0bad87b7442224bf184008cab44f720ab51e1c50fc62f3a0e430b9e82cf411ea77712cf8557c61b16084b0bed87aec83e159f1840d8286c1b16084b055d820ec83e33b1d0b915fbc64166179caf78cb46485a16ef18f6e9b5448822175aab78c5e743fa60ab321088362c2eb67e910f6e87b4c50623dc0a178c5e7415761ebb06c58212c2fb60b3b046d8a9243e4578f18bf687fb42d6968f18bce87f4c3cfa0ac304ba8dd7415657f718bce8390c167a210504695ddc63fa6081b070d8362c18960abb045d82acc15e608d2a9b8c982411a563718bce87f4c10ba0e43059e85ad415660a130469595c6100217230bed8362c13160a9b0bc0838842e196171860087e742d1217fb0ffd8201c10f60a7b0f3d87eec11ce1f7b07138329c14820d3d056a892c418417c718bce823d445861f74a638c200411ea77b106608f9742eb578718f6e961c615860ab2b438c2c4413a21f4b06658362c1096175b050d9dec2df631e65040c99782ef6308010bce823d43eea2b41066087b7413a21e7d29d8c5b2c50f21722a1d8de2c416c255b106c5838ac68da59b0aad8c206c2fb6421115a090b42b363179d0fe985d6cb56208f5050d8386c10960c4b041d822ec2e4616d30f6982bcc2cfa7e90ad58c20042f3a3b39066087b7413a20ccb0b658212c1c960a1b051d87dd43cfa1722a258c332c714178b18bce87f4c48ee37b70f6987c8c2e461fb3059e9b542be630c2505e282c3a9e630b3b0f9d8362c1096175b055d820ecb8621722a598c5e743fa6713105598224c8a625d318f6e87d6c2f161eab0675994c62d320c44a298c250c3faa1f2313dc924c616c237b6b898c5e7415761ebb06c58212c2fb608db1268538c618020a890f5485fec12a23c10bd18c2a24100e1e7b22b0528c63dba0ac30b91548c618021efb0fc38c90414e15c318bce87f4c138616c305598f7043db9443186b582412f0631f9d2be8820cad0630989060b91f4461a150318fce820cc2fa60dd3067e8368c3fe60b52bbe8c224413a157d184d18368c1ba547d184c48285c122e1e7b0bbd85d9c140e0d9d055482a22fba30dd305e987af43fc54dd1b96882acaeba32b210f6c5574613120d4705a3821ec14f60e070ffd8229c2e92234b05445074644821688bf68c7a243fa60975040d8362c1c56085b055d83524156608f10449828b2e5a30b430f9154b463daa09d504ba50b46daa21722be68c5e743fa60ca3055182ffc15a61f0b1e9c513463e1633d70f91563464732081ab468c7a2476121709058482cc41a920d713428821fc2f7e3b1cbba8c29ec18f557518ff18374acea3179d060187ff43db95b51b6c8832dad6a3087b0fc38d372e6a308011cdc82c248dc21731128e575463eca7510b6a8c5e743fa65151055982aec3d760d8b042582cec11b636770b69545462f3a1fd3056182bcc3dba54510b69539463eda0972bb28c7f4c18d60abb05598370c1bca0c78b528c7f4c2eb60abb21485494610021e8905e887f4418095c518f698c2bc18094c519fb687f4ae8a3389d0fe95514673a2175ab228c7a243fa60aa506fc5614618c608ccb428c7a2414523298b828c28b4149a1f4cb028c7d04199940518bce828ac69120e4b0b3e832ec2da557918bce87f4c2f96082b05158362c10960e4b0bad820ec19766c910b69576461a421780b6c8c20043d120bd10be882422cb230d43069c516462f960a2b06c58392cfd220cbb2a88546461b3a0b9d068e8c94afd23179d0fe985d6c15764b10bb48c384c9e215691840087a2417a21fd10ffc56a46144a0e2506b752a463cc638aeb948c30741be55291857687d32c5231735060e50a46e6220ab2be48c367453220e06b648c2bcc182632490491552462f3a1fd30fd98218c6cee0922b448c20cc1a2e1e973a705424656160d1d12c2502463e76084b041d82be443594f118bce87f4c1a56172b04258392c11b60dbb2588c95c43db973118bce87b4c2da61e63060987b72ba231ee5070988504fc81751184f6823caaa230e130b69594463fa617db059d87b4c2da61fa30579823cc1486) (ReplayFast.packedGroup 6 0xbb10ff154c16180209890ba4830243d620dfb3ba882902ea0b17fb0503821ec2ef608e7048b8b842d20b21112638524161802179d37fc831f42cfa0d7d34dc85c8cb3e21e7b068392014e80a168905449881414820bf105ab9bfc2c40b0989072087ac42e9209f105ab8dedae80b1f9d0bfd8281c10f6177b04738245ca37148058fce87eec16f6087b0bbd8305c2dce51b8b7fcc5e743fa61edd0bad87d6c1b16178b0bed834ec2e460af30b4954fe62f3a0a4b3c448392c2cfa3912b6fcc27c482f14df98bce87f4cd6f20c93055987b74168669f9987685d6a93f30c0104c485fc4a2f161f9a0bc8290283f30989041985a24151217b10f5885d2419520aa9056a82674d5f31f7306f652be62f3a0abb0f5d8362c109617db046d8d9dc2e454cf98fce87eec16f6087b0bbd8305c2dce2a9305e9523e63d1209890fe9820cc1566346d0bd9859cc17661f95067285b9412160d490f8e8fccad6f308930f89989e2e6f30a1734dc8340c17a543798572829e2faf30c0104c48345c2e2e0897043d879ec2ef617fb0b3d85c1c2d120a8928bcc29041be241798f5885d22fcf30c01060b8385c122e087b06bd85dec3f7608e706238281c148275d10fe085a22c4f3179d0fe987b74e8f2175b057991042e8f3179d0f6e82a4c4c0a1f5abc3cc344ccb71587984c487eec2cf6087b0f3d85fec1a0e16890544836c41be21748bbdcc200416c21f75047a82c3419820ad0b5dcc20043d121fff05e885f443fa20831052487bdc3e0208493b5c556e6164a0c0eb2dcd03643fa545b984898284cded159b98bf882902d3731f9d05738285ca3730d3d30dcc2f4c3d7a0dd2bf5cc34f410f608e6b75cc26d414814eb9870e9a4e2ed73179d311c8303ca9721edd0bad8362c2fb652390f9154ae63f3a084705738285cdc722b21069e8214c17a554b98592948e43e4617db041d8362c109608eb04158286cbc72166d0fbb96ce4f4714f3984f187ec41ba61689048b85dec140d5b398bce834d42efa0d7d045a833dc1c3a7539043b9b4e6148a0d1504225d4e618a61ff1329cc2cb4151279398633964e610f617fab49cdf24413120e1d15d685fc41be2387f0ba4578e6cc720cb6b71cc7e74eba22b210fde85f4acc731f61043483822f47317d504ba568e61b8a0b84b51cc311c1af60e16b91cc7ffca52152398fa187ddac4731fd32fac9fb6498725b992f78530e63fa60d15281c82cec3e760d8b042582aec10767fa90b91540e63fa675d90fd987d4ca7b20ab3056185c8c2fb60d8b06ad85eec1be64dd90fff822d4c52153d98bce82aec1b1617db0b91879f49bb372090fbb5d7662f3a1fd30469859f4182617230bed87f6c1b16178b055d82e6ce9b17ed98bce87f4c3dba175b0fad8236c1b16178b04258206c1b3617db059d8316c3d76172330f49936411a60af33a6cc2acc14e61f4cb26cc7f4c3f661f5305598270c3de6082d15889d96412e940d9b7b4830cc87315f598bce87c8c2fb61fdb041d8362c2f16084b048d8356c2eb60abb0bdd87c6c14361f3b0f6e93e641a2a76590bce87f4c3ffe09750f3e835f4116a17350469827d4183a0df30559821cc181a1f76bb2cc5f543eed565986a187c8c3fb6178b05cd830d44d594a598fe993e64ded20c3321cc8ece453621fd3059d87cec11764f3106c58212c189617eb042d820ec1c36172304ba87bcc15e6082d0b5a53e662f3a1fd3042e97bc4186644d12dccc7ecc14e61ed30b9d85e2c17361f4ca1ccdbbc42f397d99840087a242f3a776904088304414220e11051b838042e021789045b87c2c9132085d254c87c8c3fb6083b0bc58212c3f561f3b354c87c5416716a99901897bc29533429920549d2a4a7620ad0a14cc2384c9321e950f8a87f142da27899046559266bde20b4304eb5e2662f160aab0fd596c629133179d398c9ac643dba175b06c5832ac2f5617db0b91987a43e2a08250fe296c663fd20e38b58cd0fc4186a27b8b98cc5e74ac323add0f9185f6c10760d8b042585fac1536175b050d87cec3dba71190f4a85b42e2331fd31d9c9bda42da6097505798284c2de61f0d0b5a558662f3a08e10fb0970643dba175b06c587d2c2fb616d10b9187a54c3d15c198bce85cf41c860b3d3ef491fa42da21e9537b487b4c56920b3b0f9d822ec1b16084b062585fac10760e1b04ba8a6dc2d6947e98fa58332c1b16084b0bf582aec14361f3b31b8825d2fbd31fd327988c1bc11a61ed30f4a82f142da27f710fa58270c2de60d8b054d87c32c3d3421136a8507a61002179d04c582e2c3f160a4b13ab8362c2f16084b072582c8416761feb0f5d82b6cc6e21edcbe74c5e743e4627b90bed8362c2eb63bd0b274c5e743fa6098b0fc59e2241b16084b0b3e82b0c16761ebb29b857da616860ab2b7b4d0bc4ade14f698f5d82acaeed3179d0fe9925a41b060b832db4c348c2fb6083b051d8362c10960e4b04c5838ac143616cb2ab45d5a6f2d20800aab4c2004422208f53cb4cd1b46f6e0cc104e8525a6b6921f0b31149b2a4b81272a92f54981a410021fd3154887b0cb3e217230bed8362c1ab609db0bdd85d0c15660c1306f2837cc88d209750fbe85d04bb2144698f4485e743ffe177d045a9d1442e520c1cb034c7f4cbf527fa985618c162bf5359f13c4485c8c2fb61fdb041d8362c2f16084b05d58276c3f561f3b04ec966a41002179d0590835f42f0216d304a082d043e2a0e38acd4c20043fa609750ba085e041a421f7d06098c162bd5308010b9a85b0cb3e2172304ba85f6c2e820d8b32b88246c6c2172a986a185e743dba42a9856d8392c14962110b654d0fc481524728ba54c5e743fa61e7d0b3e82b0c3eea0ab3070d87ecc189608bb0469502a615761ebb06c58212c103617db046d99ca6f8e21722a394c5e743fa64d290fba8206c1c3659f106c58312c2eb608bb2ce487b729a5308010bce924a4156a1e7d2cf89e224787208f4a494c20042f3a1edd0bad82b6c1b160e4b0fa58206c2fb60b3b0525823d42e460a350bc0822844cee))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177b040387d9c83a17db584c4837243f92370aa6dac2624fd6a1e7b3ec282f243dda16890ffd8281c14f6177b05f38245caea17eb5840385f9c142e16893faa8374aad6b0d491a3685e442da17ab584c48329c2ece0ad50b5482672a56b098934dc9d0143cf6168905e49f612996b17232cf89e224c91237b6a25ac30042d120a8924fc94c14c16a09a104bc582d618020ba106045fcd62e460df3198e85f6a9e6b0c0104c485e743f3a1fd3041987ffc10260d25257c99254147a0e3d06d9838dc1bba1eb30fbf951543e3e764535bc837fc1566166d0f4592b54d5aa403504b293ce42e861f230bed8362c2eb61edd064987efca86a0df10bf885d241c0e0d07043d879ec2ff6167b164982902a86b0989054485fec10f60e070fd38319c2e920e4d068e834b2806b098904f7947543cf60d070bb39e7542e9271d5054485fec3ff60a07043d829ec2ef60c6705f38245c1ba61fe33d6a834741a5a16cd04ce5e7563d121f490ba19f3143e4571d586f89eb52a3ab0c010b3d8201c2fce0a170b4482a241ba64b05052085fc4f5ab1fbf26fc82afad5ab5f55056a52b56180209890f938229c194e087b053d879ec3f760e0705f38201c142e168905448374c960a0a410f7885d2413627f5586d887f8abeab179d06729e2141802179d0b3e8324c2e461fbf0bed830ec1b160c4b071582face8aa09ef279c9c5541c0e0d07043d879ec2ff6167b05448b24cb3717155a72a82a242ff6087b0fd38319c1c9a7ea4a72ac3004131217f106f885d24136216890bfd87fec10f60a7b0fdd85b1c178e0a410bfc83064110974559a368e602a8ab09890bce82614b92a7d990ba987a2cdff2167d05be85c8c2fb60d8b0715831acc72a1e7b06838329cf52a08553cca936543fe224d70fdf58e56100e17e7050b8ee04d60a1688a6cac2a242ff6087b0b6387f1c4709799584c48c60412ca1e7b068385d2413e20a890bfd8281c10f6177b0fe38245c198a0b0506e95ea5615aa0ce50bf282f942e920a6f0fa4829e417222da0ae4ac7f4c2f5a166d0fdf9fe941bfd6495bdd2839541aaa6c65384a5a2562d12701505445c256131208330fff94fe4fa2a0d6d05b6859fc9c4a1e8b05bf9d9141a3e7e250489836fc3fe20a893c9c834b2862b211104e85f45618021f9d0fff904542dd21ee90fe787a2c6c0208af058b9d91414f6094f041382312822b179d0fe99bd94a02a1e8b1b008345c2e2e0897043d879ec2ef617fb0b3d85c1c2d120a8924fc9c054b02a0a7f054f9ade419265224a20aced3c13621748ac0add914fc4a0913048f5c056beca0988a80ac5e743fa61fff357282bfcec8a0b1f3ca2830043f3a1fd3041987ffc18fa0913060982efc15661ff10bd982a242ff61ffb043d829ec3f7616c70fe387e9c18ce08e7068b82f1c198a16c5069e82ecc17f20bf3069682cb41c9a17a105f187ec44b396ae584c4820cc3ffe175305458222c17660d170b8b8225c10f61e7b0bbd85fec2cf617070b4482a2493f20bbf3e528324c163e5f65b6fc8ee02decb179d0fe987ffce6ca7b65041b9a292f6cb179d0fe987a2c116e68a4b9b2c5e743fa67e250b3e835f412260c130b91967c4156617db0fed820ec1b16178b0425838ac3e56091b0f4d8356c2eb609db0bdd87c6c17361e5b0f6d82eec3e7662650bd682f5c2e866228b132c7ffc106e1f7512a69af22d8cb1f9d0fe9820cc3ffe17a3059b833fc3d1617ff3b228327cdf4a17ad063f9fe96c4520a13182c5be96fc4a0913063f87fc41512286d06625ee962f3a1f9d0fe9820cc3ffe6ca5049e82e8c13660cff37129e514bd4a78310bff9d91412260c9f063f87fc4151217fb043d8319cfd4b0e1d069657a9618020989060b8245c10f6177b0fdd8381c140e16890544927e418fe0c932f228327af94b179d245287f4ad94b62250bce87f4c3ffe53f93712820dcbe4a68a5b4e2922963dba6ff90bad9ade41b166fa1055957c962f3a1fd33f12859f41afa0c130b91967c4156617db0fed820ec1b16178b0425838ac3e56091b0f4d8356c2eb609db0bdd87c6c17361e5b0f6d82eec3e761f750ba19af22fc4b179d3ca287f4adc4b166d3ecc538962f3a1fd30fff859fc2f5a166d06df82dfc142609132912de2141565622584c4820cc3ffe5bc504b6835b4179e167f04ce85d9c3cf60807050b82a248f8a0d1f0ff88c6041b7e0aef33e282dfcdff20c7d34dc59f163f8a45b8a3e2dd914890a0b7eade2c30043f3a1fd322a285ba43dd20c572c628253cec8a6b7905599871415120c0706bd8311c69b969c58bce859f4cb0a37b70b9158716131266c535628324c139e0df10ba49ad441c0d66c58fa49d514149e72c53562d89e49bf216ceb962c7a242f3a167d0b919f3162fb60c3b06c58312c1c560beb1a36835242dca3980ac62c7f4c106609852aa287fc4139e434537fc85c4c156617b32da2823143fca0bb335a88345ab68b1fc70613821ec3cf617fb332285a22868b45b90fe28293c69ba2a813aa2c25947539554585448a1b415894545a2229f662f28b1edd0bad8362c2fb61f230b9182bcc9c89414584f6821344ca15e4584f882fc4c3f14e45982c87f4aec8b0bc53c3c559161c320a40b322c20cc1a0e0ca70b8b9b11417654a45840089bcc13a20b590f68823043e223b72b622c262413e21fe50ba48372415a944458ba987f4ca7f2490535bc82acc2f666c853d8294614ad0a77853a8282a22ef0b0c0104c482e843de2174905e483724fb0a1e7b042382b9c870b2b210b6c5f61610660ca70bb385c5c15aa3e5104ce596161002179d0b3e835f4b3e209750ba087dd2a30b1fff3b42831f4192648053a0291c14177d7685bc4285e72ad0b0c010fce9f9e417a60dd30f5e82c0c5642480504738290410f60de725825b2161c0e0d07043d879ec182e4485ad829a6e2f10b1edd2fd085d6ad10b0e3104828355c779e1e65040c826c43cf655d1045c9c0441c8e0bd8b382c5a248e0b49f905445ec16ea0a1688ad82c2c0c17a56b0586e992c162f62) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d5d8f4485e743fa61fff3f2e8a61c55ae1edd0559830d41126516d0425967b2fcbb179d0fe99c4c41566089328b68212c10761f2304a1974c2d4bb1f9d04ee92674ad5a08e304f69d67415aa579d06e99d014d3720c170544879ec10f60d0707238331c164e17670b4b82674baa20c8d04618376490e9579da8368fc4411e6285d064b82a5c2d2e087b053d879ec1c0e1fe70ffd9a25490da1688bacec229c194e0a7b0f3d82a5c142e3f112ea852676131208330b5994ad410161ff3056a8329c2d4e1e7b0bbd8201c3ece168905e482672d53b09892dda82b54bf6a168905e4899443cf66c9d842382b9cecd9749d8fff85dfc11fe08370f7b85f3c14be0bdf067c9dc74c13b0ad5204ec7c9c194e087b0f3d8239c9cd9771d867292c72ae3b1fbb05bd821ec2ef61f87358ec5b9c81594b1d8600826243ffe54ad071887ac413620bc906d885bbcfdda08e7067382b9c2dce087b053d879ec2ef617fb06f38305c118e0d27040b8341c1c8e0b7b0544829042ce249f9051082fc4177e0b1f04e287e343f3a0833340e82774883a080b30dc51076f35a0b53047196eb2d03b1f9d04199ffb410160b530f7e975b2ffdb1e890bce87f4c10661fff06e987e8c3fc616b30bd9838541572095914c3932d455ae0ab3044982b0c3de6516d259887b7410960c352cf6c34ac1156095b06a48d1b415da556d0f945fbb610661f8d22d685accb4da58ed15908300417a60c17070b8245c10f60d7b0bbd87eec13f60e0706238281c14820a8905f8927e4c16a16d8ac76c30043f3a08530fc987bf4ceda0a410fdd831ec10f60a7b0bfd837eca8e9676da736879ec1c8e0cc70593975b4e6db0a8929b6c301c140e0d7b0bbd942b2badb0c0104d0911d4eadb17d906ec555b6199a0d9b05cd8362c2f16098b1db98306cc8e9516d84d582bacca61416d8f448332c1a5656b4b736d59b43fa54e6d84239d9b6142e40acab36c7e2cf112084b04e193da2b4db1f9d069e8238cb75a506d1f88823cc50ba0c97054b85a5c10f60a7b0f3d8381c3fce1ffb1dc0921b6151249f905a9541b618020c17048b821ec2ef61fbb0ff38281c14820a890bf882fc416a55bad860087ffcd37274052402879ec15120a410b4b85fc411e60bbf05218935c3e4545adb7569e6b63f3a083305d995ab41a2e171704ee821ec3cf60de719a55bab63ffe0c153b56cf8c410dd56ad8600820cc17660d17058b85c5c10f60a7b0f3d85fec102e167b1dc09a6e4151259b905a9552b62d1264ad8bfd8301c140e087b06bd85dec11ce50ad86238245c815b1f9d15909b8e417a616d906fe834f2ae5b0801060085e743f3a1fff31fa85a242ff61ffb04038301c10f60a7b0f3d835ec3f7616c704738345c3e0e0bc705f382a5c194e0c47056a83394ee9a16950f8a9af34178a1fc53de685dfc11fe08370f7b85f3c14be0bdf058f85bbc17ca086f23e68a44caf9a09e9050c830641a7a0a41063e828843dba374506a187c8c3fb67ce90bc5825043f561738abe6c23641c8a0884a3e6c7ffca7e97bcdafda8263497996bcd8f9799c32979b179d0fe982f143f8a52cd041482444839a49cd065182a8ccb9b08d30f9d8212c2d7e083b1636527362f3a68cd3366823749c1941cd8f4487f4c2d4a0b9f2766c7d0c3e46278d059c59b361002179d3a6687b541baa0adf3966c7d0ca21952cd8419827b43dda0bb30ff285fe473da0d6eba66df66410021e8905e8820c4acb26bb8b466c20042f3a17690fb4823a410ae16b706a7820bc5ffe232ebba6c20042f3a1fff26a685da43ed208e906748215c2d6e0d4f0be7820bc125e44e10f97535363ffe670d3dc685dfc11fe1ef7052f82f7c19f253f50bce820cc3ffe5c0d0b7796134176617b33a3a8217476726f6936269be3416e6086f045f87a142cc6094304f493142d89b1fff04149944412220d8b048d90234117d584d8fff833cc3fca0c1537b482c7c10de0d13054c8842adf1b0833060a82f94176617f905b982a12f71b5fb504c6833e41002179d3ac687b5413aa0dd50b4f87f7c147e630cbac6d1634f9a21f430b5f51636b31a7a8cbcc6d9ca43e45598d8f4487f4c114a16a50bab829dc3cbe0b9f3b0687b4c3f46096305b787a1413d25410bd46d38342f3a08332e46827b417660cf337b482174d6e95c8d8bce820a4fb0a09110bd99d1d410ba3b3937b4994441b16091b204687ddcfb31408d840087a241286510d0708827d49e6229b0b386c7ffc181e08df05ff82bfc1a7e5fb504c6909d2c61b0833056f9543413da0bb3067987d0c89a1550d84149f6141222510d0521823cc3f467e0d0f69544363e460e0d19dc87f6afc1b08bb06258386c12e94e0d84fb9f662ec1b0b3b0f9d822ec1b16084b06258262c2eb6083b070d87c8c2e4621113e38570363ffe177f047f87bdc14be0bdf067c9afd416761f3b06c58212c2eb6083b0f9185c8c1a8608330fff9d1d44bc217b310a8821baf7eb0a630f319d1d2d7eb1ed30b698798c9e6953f58bc6822fac7eb0e3104d8820042f3a7a75347a913d43f8a54f530fa983d43daa0bd524fac258c3da625d10466587d62f3a1fd30fff8328c2d461ea3051987b4c2e761f3b0bc58212c16d60b9b0f2d820ec180a08cd0fa68225415da17f50ffa87c8aa9eb0963204887b4a89eb0def0f7787dbcc1e968f5840085e742ed20ce91dff583d63f1a7f74a07ac27a411b17f75868691dd42d2a1fc505b785edc1aae7768a3bad75d496ea0af935badaee4fb314b758f4487f4c114a0aa505b78258cb8a15d758bce8217410021e89067c8ece4e2ea17d10418839243e024a58b8bac7a243fa67d99055285d5c16de4a9119c389ec42fd239c12c6888442f4eb0c0f046f82ffc3e5e0d3f213a989d62f1a09bea13ac2be4fb317c75841985d9c2e2e365104ce5d1d6bde265b8aa3ac3024151164759a369a41288eb0c0105f882e8412f20e14a43ac30043f7609fb052082fc4896a0e14afdac20cc2ff608071850821ec3cf60e0b068b9ee82b76b0989065385a9c3cf6) (ReplayFast.packedGroup 6 0x87b0bf897b8e2ff60a88b771c3004192e0a97043d829ec3f761ffb1c2056b8e106654e3054485fec100e087b0f3d8345c2ece0bb33bbe87ffc96c554e38600826243ffe17f1052087eec10f617fb06b385a2417922b9d25b157d8e2f3a1fd3065182a8c19a557638f5682ffacec71ead046f51d8e3d5a09febdb1c30043e4e3c41065352d8e3d5a0afeb9b1c30043f3a083322d199b0cc74657a338319718cd4c616b305c982f4c1ba61ebd069e92b5415fa0ad507059398c148217f1329c5398e18f6097b2c3c829ec1af60a6704338ee72d4c71f9d3ce19e18c17a60dd30f5e96c141a795c6386008305c122e087b0bbd87eec140e3840bc31c7e743f26506d23d1834f2e0c708e7057385b9c10f61e7b0bbd85fec1a0e0b7b338255e8e3ffe1f2d05df51e8e11c6579d06e956e8e106608073a02879ec10163950b1d1c2624179254acbed1c7e741066080b07059d01417a60afd05965168ed53a098d33619068ad3476fc32ae19170ce84629313de15068e10666a5d3c6183004f38609ed35119a7f415f241c330e19bf0cab8645c33a119f28c3e5a1ecebe51c30043f3a62231498831f4f7860d3d27e18239c19ce0ae7051082fc41742087b053d879ec9786577d381185fec3f0e0d67040b8265c1a0e17172811827142d12099d05a9838c4191a40f504009f88c2f0221110b88820d43d82094b06a58362c2f160e2b0465979f2fc47098b0fc599e24f1120d8b042582b0c3dd60d2b0f5d923e2d4471f9d05449b9f4fd7217fab111c3434df8655c325e19170ca84674238f9682f5aa84729312c119ef0c14424fc2ac11d208c42225bc2a411cf8cc2f3970238f968247aa0471f2d06775808e18020a413f3c95c72bf8769fd06005bf0e3e5a087ea7e1c300414826d7d0fdd82f949c217bc38f9685ebab787080139e185e0297871f2d0b9f5cf0e686617111a9982b441752346d0528824aceb87178b0ba55570e3e5a1f9eb2e1c87443e4545c38f9685efaf387083305d9983f42e2e577d0f3d8ee02c3871f2d0f6f5070e3e5a0cf6bf61d5cb4e93a0cf92b6153b0e933a0d932d8255b0e998666c38f58952b28d871f9d0419926741b260e0b05058305417a60afd06fa831342ea21e8ca661c20ccd53a098d352e9430cf18716b324ce8364c9b6a09b12a565430e837a0c7d373e859c4b0fa080120a187a04146e0d370b808256410660b0331de835ec180e0b070b9382a9c1c2e1f170b4482b54ae3a0bd305d9826c419ca49f9042985ecc1c2a0ab92fee5050e1312179d0fe991e0c154616a30f518c644160663bd06bd8301c160e0aa7070b85a2415aa571d05e9826c417920ce524fc8214c1bde099d043f8227c17da09c50fc2820b42dd60e4b052d57e0e10360a1b06c58212c1c563c6317ab51e0e18026b8305f8913f2d7070c010f4485e743fa6577d307e85ecc13da5883046e832cc13ee21ad0b8f87bbc2fb6083b051d827141b16084b07258262c1c560dab0b65835242dca5483058198ef41af6172705538385c15aa571d05e98385414820813055c82884a2d954839a36929144de6089910195620e10021e893d018360417a21fd10418839243e026bb90bdb821dc138a450306f49740c64a21e7b0b4b975443eee0a430fea823844f715d038fd1828143ed60c35072587e6c11994503858198ef41af60c07058385c9c154e0e170b4482b54ae3a0ce5070a927e415720cf73f2e87ddaf4071e890fe99800c114a0ca5055287fbc16de09c5058198ef41af60c07070b85a24cbfa0bd3071887e8c10260c053f1e87e12c0070801060085e74abfa1ed504ea82f54183e557d0bf8829043f76087b0bfd8305c12ea168932fe8306c1c621fa30bc582e6c119955fd84ac917f2cbfb34510fce517f618020d0d20fe9a7f62fe20e1d05208267453221fbaa0fedb5f414420b0331de99bf41af60ce51d0e59bf663220b0331de826741af60bed060385c9c154e0e170b4482b542fa60e31070a87e8c157246dca27ec2904f1fb1fbb05bd821ec2ef61f87060b9ac72c1fb08333cd682ecc1b620d172c9c85a22eefb09ed15ce55df6106609b10b4485fec3ff6087b053d85b1c1a2e0bc70bfc82ecc15c60a84b6bec300414822a390604555f61002179d0f6a8275492fa1edeb4bec362c1b35497d8fe9825d4fda2081b2cf887bcc41095e7d9a3682742dcfb0c01041982a242ff60807043d879ec3f7608fb04938345c194e1767052082ecc15aa09ed04ce82ed4151a1fa11576831641c29587d840085e742ed21f69067497ef42ce264ad054457ef6160663bd06bd8301c154e0e170b4482a2415aa0bd3071882d149b7a0e4eb1dec300412f60c470520821642db14dbd86038385c2d120bd30be9826c410261fa306279b4e4138a743d0475506f610020c0104c485e743f3a0833069e95ab411ce0ce7057385b9c2f6609ed043d829ec3cf6177b0bfd8351c3e4e0d67060b8231c1a4e081706838391c16f61689054482b54133a49f90520838c4136209c90b388268417e20ce505f6940c4191a0a21070a87e8c1ae60d0d223a82ae41bb20cb904ac827a4b47a5e3d0fb4833a41c9e0c4f04e282814170a7e3d98e8835aabc7b08010bce90f74a87a1ed504ea82b5c1aee65dcad1ec5e743fa60aa30b5187a8c113e0def043f820b4138a085b3a1ecb4bc1409543d8f4485e74bfba5ddd07249aee42f6e1f77043b833dc10ba09c53f2e57f7610021e89040883844129209d705ab8355c17ae09c50bea9f974a21a08b5390450f762f3a08dd17fb577761002179d2cee87b5413aa65dd8b4f8307cfda21edeaceec7a243fa646dd045282a9416de0e0506b582dac1b16178b04c58306c422232a2a36ec5e7495ba08ef306e833ba95bb179d3e6e827141c3e60dd048f5f3762f3a48dd0b9f914c4996a17d5347887b745622175b1556825d291bb179d2fae8387cc1bb29873eae914c43db95f5d8fe9935741926475d055982b0cfe69475d8bce82aec2d760d8b0bc585f6c18b617230f3e828b2fabb1fd3265a8ab5cb0e1))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7b040385a2415120e310bf88ea0496e9592b99c39484ad25709890b4a87f14178a6e2b351582dbc9c561feeb715d1a04c6954e2b98c0879ec1a0e0ca704b385d242fca43cab515c20041312179d33e587b5413aa0bd50fef832043ede0c1f0f568c604550209750f3d967c41a0e168710688330c2e926dcb061485f943dbe40cb1225826bacf9709893765879ec1a0e1687106885d24db9664133ecc50f2e15aa0d653ca59f1d2db971f9d06f883474151254350bfd821ec3f4e0c670ff383934125a09fd044687aa45a224d4ab765c30042cf608070b4482a24fb3264130bf887fc414820bb106b754b2e10021e8904c08360417a217d10418829241c9209f70bfb87c0410921ead306585a54acb26238b065c33e494b140cb84cc8236460821e7b07238331c194e1e791f5882b52f697083306f692902d69708df0fcf87c2c115a4b74b1a5c215c1a9e1f2f0f859984ada970e5326ca5352e2fca0d52baa5c20542e3a0ad504ce9e52ed5f20832aca5c32449d99694b84c487f4c16921f4930c982c2c2e161f0b0b8a82a54132a0b950bca87e34f72652f306078237c17fe09ff0f97822dc1a7e0ab3055d85aec3d760dbb06c585e2c10960e4b06b5829ac19d60d3b0fc5825ac11b6172b24b49904c3d9a706328f19204c129a628b056a99a2c2fde09b10b4485fec3ff608070603821ec14f61e7b06bd85b1c178e0be70bb38311c3f3a6e8b2f4587af414321ed8af45dddf42fc56e8b841982a142ff21fe524f159a2e2f3a1f9d268587e8c2ec61edd063e9b22c1a79628b84c4837243f9217c92de95b22e10660ad53f8587fec180e0a7b06bd82a5c188e408b2ea882ecc182a2470a045d742c3f397f0b8600826243f3a1689054487ac4179217f13771829043f76167b043d879ec3f0e7d852ea89742e2d7a0bbd0f6c5342e180209892a05838c43d620dc9377182b5494160a890bf8829043f760c7b0b3d825ec10f60a7b0f3d835ec3f0e0b8705338219cd3e54a0b8bfd8201c180e087b0f3d835ec1b0e1fa706338311cd3e5540b840085e74106616890bfd87fec100e0c07043d829ec3cf60d7b06c387e9c18ce0a970bb38311c8c820ad534f982ac42f02777d05d987f94101655e3060a82a7c2ce2096f064c83114ffc60a930b3e90de2d3e71f9d041983014120a0df904f48261411b23f310f6c834f42d7a1ebd2ea882ecc101655e3060a85fc41cb152f3a3c99974cb0665b7328799d3cc1a6e7672ba79c20043d121fd33b39820441822094905599c3ce4cba0abaa879c200413020d810bfb8af042f6e0abb0f5d8362c10960d6b046d9adcab6e709b133395adce1312179d0fce95a44a4a21fa3065e87b7418fa0d3d3cb985a243d620dc9352e5e5ce2ff61ffb04038281c10f60a7b0f3d85dec1a2e0a970bb38245c8ce57673a6999f1cccce7536d0b44519ce3f3a083332fe8374c1a7a6f931f8896e8cbaa20bb2be39c7a241312179d0fce87f4c1c621eb104d882f241b926a5d069e831f4be667bb305528353c2d3e0b6f0fcf9570c8f6617631cc351ecef0a60c04bdd9c30043fa608332f9982acc157616bb0f5d8362c2f16084b06b585f6c17b61f8b04b58236cb96654b30fd18c944cbfa1e7b060b82c9c194e16973ec2821ec15aa16b3047987eecd4460a430520834341a460bf10be182ae41c295cb3862787dbc19de5023156b552ce1002179d0482830142ed2645104c29954c3dba17e90bc082884c0455f338bce87f4c3ffe0ca30b5187a8c1bde6fc3060285dac3ed6084b07258256c3f361f4d046685f5415d94d3384c487e74106651e32409938cc3d6209b105e483724d4ba0d3d0fc9936d42d665fc33511538ce106616890bfd8201c140e087b0f3d85dec2df60ba70bd38319c2ece0917232082b54f06609ed05d99f68c2fe246c2bc19dddf4fb0958338bce87f4c11ba0cdd06c182e0c19660a3704fb8348c2fb60a3b06c58392c131616cb2ee956f4e2d121ffb0403829ec3cf61f070bb39190410515dd3865f884449ba709d10f6885c4476e565d38600826242f3a083304738339c15ce16e73831821ec14f61e7b0bbd85fec1a8e1f2706b38305c118e0d27040b8391c16f616890544838c43d6209b105e48372413921671052082674fb0a0ad505f88268417da0e0b281887e8c1ae60c8d223a83764197209e923299394cc6a67353046e828dcf4a57353b0a99954cb8a56353840085e743ed20ce906278393c170a7e3d0ffc5954e1002179d0f6a827542d3e61c30f6f925f4183d61538f4487f4c129268853c0882aca9ca709f70bdb94944f0222bc0a329dbf0cb4797a538bce87f4cb8a60d8305c1832cc8b860d2324988ed0ab8a71fd33c298241416de0cef28118ab5c1565785386b582dac1b16178b04c582aec18363b1d0fcf9570c4d0d6f9384c4820cc3f921f651a0e826728f277db5354e5ee4e3ffe177f047f820dc3dee17cf052f82f7c15fe3b1d2a5687ac43ffe60233cc99c18c93257993b9b687ffc2fe2499385df87cb455ad5193857182ecac327098904199304c10aa0dc90fe4825943eca16890bfd87fec100e0c070503821ec14f61e7b06bd85dec11ce0d170f4b82f9c2ece0c47048b82ecc19e61fff3e89919042efe08ff0be78297c17be16ef067c87e34e6264113057f82e4c17a67405044e8eb42e6271fff25b182e4c129a5c12be89c7ffcac26177f047f85f3c14be0bdf05df85bbc19f21f8d0f9687ffc822640ad057f5044e2f3a1fc537b48217489a217433a3a5584e163a099cb309c20042f3a17690fb4823a42d6e082f11975484e3d9e1f9f043f833dcfb315c13bee887e72d827324306375304efd8673633c099904e3e5a1ead053f5e04ea3c6481333f182b5290270ca73db1879ec3d6208070b445ff8e3d1237450428835229fc71fd3055988ee4c82167e3a5f183054e3c608f90f56891c297c708330fff82eccb5c61eb10b448201c3cf617673bbe92d8aabc708330b598382cfb0a0d2d0f768393293c7777d05d95c78e3d5a096ea8f1c345cfaf2) (ReplayFast.packedGroup 6 0x671ab083c5cd44a8141078b9a87b72fc0f1fd3054d82aec15661fed04e187c32cc0f08ed05065181e10021e890fff82a042d021e810ff08204418220a1104a48365c18ae1f570b6b85f5c106e0e37059b838042e021789067c93feac00f2b21325d5001ed2964beabffdc2474182a0b93048553fee12b25e7b3dbd96fec2f2a70f31d8e56feeb5f663fb0b9697decdc4a1796b1fdd77ec1a4a5f7b0bcb577eebef61797237d8d8043d160d170b8b8225ca3c608b7043d879ec2ef60bd7055685fec2e0e689505ab82f147dee30f714db51beed2966cfb238d56bee2df20957355d9d944bbb60d8b27f185f6c1a861f22b67dc3004131278fd201d90274c17664ad34a5879ec1512174904b385d9c3de241f9052057dee57a21f6104d6935eaeef71f9d352d8320c10fa16f4bdbdc2184a2f61fd31bc887d2c75ba0d8b055d8275cbaf70b4339ed82aca9af71f4b066585b2c75ba0d8b04258392c2eb60a1b051d99ca2a2f73b1d055d8362c3e963790af3dc26a412d20cd505aa87d545342179707038341c2e0e16d1043d879ec2ef61f4b066585b2c75ba0c1705738225c1b16084b072585d6c1bb60abb04158286c3e760a3b1d8e8ec442e465c312add822dc564275bb043092eec2e5a7c70a5ddcfa8417a668bb2c4d82f5c16ae0cad06e287dc4161175bbb75d9b272ab77179d0fe983094e3761edd0b3e82b0ca57571bb8bce87f4c10ba0b3d0be182bcc19a56ebb8bce85cb48d761edd0b9e8f4c28d771fd3056182accd5770a65254d85d0cac8152bb855987ecc19a542bb8f9185c8c1a8625e0b65dc3674163a171d309d85d22c9770bd3225dda2ec2fa578bb85e99fcec2fa568bb8fce820cc17261f93284d582ee2cf67c61364e5fcee3f3a08330b718338cee770d3d06c982ecace771771154451cee10d222a0bd9dc5e2c17155b3b84199027415aa1f6505d98345cbfb61716be9dd7c6c2db15d3b856d8ec4c1c96753b85258cfc2aa7708b10466594ee1b320b992b8d5e4ee116209ad349dc23342e1264e105cd544ee12e20b08b09dd1e841065413b84198331c2e2e4edb04bc82ecc151a09ed1328518ee182e0917043d85dec3f760e07050399c12c47751e31b00508ee1c5659db06c58250c9f414c3b84198341c2e0e1e7b0bbd8c944112e5192b41dc79ec9db5483b9ae0896e49bb5503baded85a22c0770c913966500ee1c0e0d072fedc21ec3cf61f87060b92f6aafb7098b07158844468da4dd2adedd105413116bdb842392f6e15ce40acb9edc5b2c68660e4b0561828ec2e455ddb9ae0896e4eca14ddb840085e743ed208e936085176ec95a6adb05445676e2f3a0e2b06958362c109617db046d928c2fdb71e7b0b3d9f182ddb70be50fa253b6e13120833068385d9c2e2e1749127682672d5b7098904f88bb44a57152db867c9e36ac5b716ab047585a6417095cdb8bce87f4c2da61ed3059e9fa4415e60e22bc6dd236c90b6635b35dc5236ec6b660db2fad8303ac1b7765937ad8ec74d7715f5b8f859aee2deb7179d055d85aec3d760d8b0bc58212c10360ceb046d825d4b6721edcb1add1e6ca2b64d5abeadc2f0c3f220a78b6adc7d84f0b54d5b861a87ddc12861f230bed8362c12360d0d04fa83244a219515b9d8e82aec13760d8b062585c6c16360c350fbb8250c1a1a09f52d2dc32441c196a5b860087e742cf6084704d382b9c1a7a258b0b8182bd41b6a0bfd05208208415b1785b865b9c16cc0b6485b84ca97a6ae0b70e090f4a83422c0b717cb0415830ac1b16084b062585d6c10760e1b3cc651e6e2f1a1f76bdcdc5d243de20a40b5cdd5a6cdb354b9b8fe987ffc185a1fcd0b7982872fb370913045a830b2db3709891a798a5ccf53616890544879ec1a0e176713288367417920aa90ba45066e1a7a0935052057a6e2f2a3b1d055d8a0e4b6a1569b860082b8413c20a40bd4dc2b9c142e7c9ab54dde26c15e94a9b8ba182ce2e5370e4b0fcd54a6e1a7a0935375c50a6e57e23f12be4dc7e74f13673790be982bd42dea09fd0bde834f2f1372a930fce5626e3f3a0833042985e4ca1370d3d047182eca81370869173882c22be370c010fce87e642f32571bab22834f2ce371f8d238dc300413124beb06078237c17fe09ff0f97822dc1a7e6beb38319478ca7d677eb0ba48381c1a0e087b0f3d85fec3f0e0a270f938799c1ace0c970b3d85a24151217f1052082ec43f82601b042a833e410662471060a82ecc137e1f9d0bea87d0c192267891088948c47e6232f3069e85db481161ebd04795806e15aa4feb0419823943ee62b9ca7f5c5d94f69577eb86f88347415122bad0bfd821ecb9556bebb209909d297d71f0b04a69f9aaa7d7098904199c18ca3c65879287585fec3ff608070603821ec14f61e7b06bd8381c190e0d87063387a5c15f60e27065385d9c41a20c470ba4837c41a3a2e4f04ce82b543d5216ed05d99b3ac3cca6d4b30755b3ae11ca1fb1062685a3412a2088d05488242c125a0a530566985c2a1d73ac10600583ae3f3a7a31271885a3412a268910529834f41cb224b1046c5edae1002179d0fe987b5413aa169f0fef825d4b3e2081b050d8386c1b16084b062582aec107608bb27105a5ae2de60ab2a4b5c2be47ec224770b919dee42f857e6b8bce87f4ca596746b056e85b7419460aa30459834dcaec608d3059d822ec1b160c4b04c58386c15f26489123b5d1ae1002179d34959feac2ed21f690474833a410ae0d4f041787ab489c17fab867c820042f3a1fd336559e6acc8267d990f6a827543fbe1edf04ba8c3dc10360e1b0f918362c18960abb045d87b4c2da61fb32a705e6ae9d7208010600826242f3a5cab043d85fec2d120a890718837c42fe217490683879ec2cf60a4105d89f2ac3daa0bd50fb787ab493e97cab8f569f662b95750ab04c45b2ae131217570b4f8797ccec6592b21959fcac151217fb043d942ae1c0e0c8736e585d22fe570c0104c4837c42fe2174907038341c10f61e7b0bfd859ec2d120a41071882ec496e9432b860088344a122)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a3784e89b0dc3da17237846d82b6c10960e4b06958292cd86f08010f4487c4416223d72b21bc5d6c11b60adb06c58212c1c9617cb06958292cfa8d403784e887b443e220b111db953f5e15be34fcbbebc2004edae179cb3ebc30043f3a08070bc38211c15ce0a1735ed9a6e415120d3d0be985be43f7a0ad905d085d141cb145d7856f99d44137d59d78b3d8599cf8c21e6cb8ebc23546c020d170b8b821ec3cf61ea7258b53b5e134e7a9abb6bc7b5413aa0dd505ea82d74b2ad5ad78fdd859ec16f64805043d879ec2ef60c170b8b85b9c89754cd79a7e820043d12175b046d8362c10961f4b3fab834ac13a21ed112c985e02feaf1f4b239d57d5e10660a8b044582ecaeeaf20af0fe555d5e3d121fd3055982aec1b760d8b072587d2c2e56399304e850d5e13820c70beabc2494a0755d5784c4859ec4b0a1e7b0b8e8341ce34e41450ba45655e82ae346d07158362c2e367417056f5055ed0ae0adebf2bc79ec2cf67316b72bc38accc220d8b21085595e3d121ec9046485d32f4af7297056f5695e3d120d75050d8386c10960c4b0665830ac13a2170904648cf8c3f3a1f93069e822c43dc61f6eb42bdca5cff2e3b1d055d8362c2e367416bfcbc5be4bb2e09af0f8a87d0c192274170f8d8326c2f160e4b046587f6c10d616d10591826e416715d978f4485be4135e1f4306489d05c2e361f1b06c585e2c1c560c6b055d8232c13d61fdb0b6882c8c17220bb906dc826e4559e0d48bd4bc34fc1c064006b54bc30941c067b6ab94bc3434a62e172d0fe99205c3ec2088f0b3685eb41a7e1edf0f858380ca82e7b6b04ba8206cb3e20d8b3bb88216c15761f53055987bcc2f995717842691a9ce62e51a70f3d9ac5e134e4b17bbbd9cb82e62f57e7060054c5e862e08613df350c5ef4ce1fd332569027480766c9d3c7e879ec12ce17673a0b85c6c11360d8b04258216c1576179b1d8e91f9c3ec2088f2bc382a242d125bdb0f3a859c493f20e310fb787b7c119a0b630fe69a5ac18594c1786c9834f2e82f1f432d2d5505e3eda0c632c0b8e3b41699581785a187db418194817a053835d41c060a1b069f8212c175a166d06659df4467c557e78b7083784148147e7a5339cf9af7cf1f43064882744640a0e0cb9f3c7a243fa64967337387d2c11960acb0b658362c2f160c4b0725838ac1bb60abb0f8d82fac14760ab305a182c8c1c1a0c0d0be1822443ce63964b373c7a243fa61ed104e882244a1ce0d8b07158376c157678a706a485f0c15660b2905a182c8c3fb60c3b0bc58312c3e360beb39535439e3d121eeb040d85c6c2fb60d7526b39e29c1a924ba704d782ca4874e1f950fe183054174a0ad50f93821ec3d2e7ffb30e15359e3fa6092b0b9585e2c1c960bdb06dd9069c1565496786799d69c3e9608cb06658362c2f16084b071587c6c14364ba721d3835d2f4cf0d3f0f858380cc0754a6784ca87c54b8ce0d3f070187ab4814d5c678fe99d69c3e9608cb066585b2c1b16178b04258392c1c560abb0f8d82eec14360a3b06ba92e9c8f4e0ab305a192c9c9ca147a7867990e9c2df26da704d752e9e3d120c2906a498e9e11226606a1d3c26b4111e55a721935b69e1b864da78fa182c8aeb4f0c9104e85569e1c3a61c2b2d3c79ecc17545a7840c879949a4d59a78bc887b4474ba7e06b8d3cb274106551a78bb3892b4954d41a78fe9830cc16860c0d0591879cc2f860bb90fca51a9e2cf625850f3d82c74954f613b10685ca9e181a1e730fca58a9e12d236d335cd5f29e3f220bc30b865b29e10021e890f68827442e2208911eb95e29e3d1234a11ac882742914f1fff06a785a7cd78e0a5ea053c20042f3a5d270f6a827542d3e08f5040d8362c15763b1d067c98c9a964f1fd305a1821cc181963278fa18cab2864f0969341d982eaba4f5c2706a79f09a9a4f099905f282b543e4e0ca7043d879ec11ce08471cd05c49e3d121f231d6e85f6c598a34a11a695b89e1c9e1f7105849b4e4cc4f31d10be55189e1c0e0d070b83821ec3cf6177b060b82b9c112e7086be13c33e461b95c278fff9af1c3dee0a5f281387f5411ea081b06c582aec763a0cf938e35409e19f274c7055d8ec74c10e08f50fba820d4cf8d57c791cc85f6acf8f08010bce8262c2eb65146b5e3c7a243fa67ec7045285a9414ee0af90fa183244b2960b390bca85eac3f560d8b0bc58262c11964314b8e3c7f545f7151c7a0038c604838f369d1b005fb1e10021e893f2382f442fa21fd1041887c04958e0a093563c2be4dab54ac7865b825a41a4a0af9326382184828e3b1d055d9d31e1b16081b30c35931e2f3a52db0b3685eb4181e0cf70bea87c2cce8e0975045a9dd1c3dba7ed934fc5dd1e128665c3135659d1ec10e16953c235ed1e1802653b0fce5ad1e2faa5847047a5cd1e131208330f528269415a97d4785849351c2e116d4784cc9bb6a9a8f08010f44834c42e623c98a2a3d251c16117947840087a242ee22618a4a3c20049f0e1e88a8a3c7b74156a1780a0a3d821cc30d7e47840082be4e90e211125239821ce70e08f50fba820d4d48f08a10bc05291e2f2a3b1d055d836ec1b160e4b0fa58206c2e5609d10fba822442e223850bc23d2c1c2f395847840087a2410360e1b06c58312c13160e2b061582c249f0f17091a0988a62af0f0c0104c49f184990e694b0544907e4f7357387af438d1b41c560d2b06c58212c103617db046d9e632ab0f17951d8e82aec3d760d8b042587d2c3f1621110f685861e2faa08f4a0c3c305c2dce6006af43d35ec3da16e87ab439b9b41c866788ab43ccfc4850d6687840d8286cb3e20d8b042585d6c1576083b2e1858a1ef82208f4a143c200411ea1f75071a8f872990f166d32565d21ecf120b430fe987e2c90467889042582b0c9ed170878fd68ac84f17560878bce87f4c10360a1b2cf88362c1096175b055d820ecf60f1f2304a182d0cf0e14b07840d8286c1c360d8b04258312c2eb60abb041d822ec2da671070bce87f4c2cfa0c132fb48388ae20f5cdb0f6e5441ed296) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5aef85158392c197616d32da787b4ac5df08010f44993bc17a217d10724827dc2fee785ab277c7f4cbade716f04598363c10d24f6f04ca90e3c1b16098b0b5f9263ceedd4f6fb31785afaeedf080121c785c2416120d8b20d7838ac199675cf042585e0414360aa10fba575be2f3a1fd306c182e0c19661e8f0691821a49d1d596fbab489ee2d2df3b1d1e8c90e3ae2df646f0f4a826549bee65af2317579be13160a4b06c58392c103617db056d9e632f4df1fd33a43931bc1b161f4b0bed9b29c3e46172b211d82d0c74d14c6f871582aece71d546fa847933e2c8df4df70434996bcbf1d586f841d828ec10960e4b041585b2ceb5d406f8f44820ec598a084b06a4820aca27557af860b8385c10f60d7b04738311cec1d4baf8f75837ac17d60d8b04258312c1316082b05659d6be161241af0b84596be914e0b9ea2d7c7a243fa60ca518f95a6bed51e46af0f2f82d7c9d5e170ea0d7c200413a21ed10fa08d7d29d5f1f6138bb82e7aad5f0c0104e09843a8d5f08010f44932bc17a217d104fb85fdcf95e0cb6a157cdb4cb05d7caf8fc69ab1ab95f0c2524a782422995f53cf0b4a87a54132a672f06c787e34eed168afa857879ec2cf672cea857c329c2ece265106ce8262410664aa710688382cb641672f8bce87f4c184a0dc50be287d849c5e16a3049f82ffc113e0def2a97879ec15ce562eaa97c341c2ece1717132883674e4ee176d0b5f82fb410fe6b0f0bea8f8e485ed6e2f8bb68b34a9c5f462f0fc690f72ac5f0a173de7598be9d1e2c6ca317c20043d121f8d39c38a4c49af6605b1191827441b1238a104649903ccc7217210bc082944eb860b8aac17dcc5c9dae2973054185bd415ea1e7b0bb385c5c4ca20d9d190e8305c10f608e726475ef3e56425bcf8be982f4c3dc60ae3152e54f3ea39e0d8f043487d849b9e6dcf8bc685afa9b9f6b470b5f5d73e3d1220b91e988e9c411ea0e29050d83524109644b0a8e7c5e743fa64ccf06c182e0c3d1e0af9043494b3c3f1a0d23041d8dedc109620b912fb5cb3ee62e6b16a967cb9c413160d8b0bed832fc2f1a0d22a667d133c9bed74cf86609a91aa99f346d36535933e2f1a474ea267ded3c15f22e7104c587e2c14960d8b04258392c2fb61ebb056d8ec743f1a6536aba7c26fcc4ea7486a3a7c7c2cba1d7b4f867c9a13ab69f0d1322c85ad3e1002175b046d82b6ccaee0d8b04258392c3e9617cb06958292c161217810f44879c4909e0d48a4a7c5f2c1456405106c58392c19761ed32bc89fa429c9f179d3d27828ac80a20e4b317b5e93e3d12179d0b8482c2416621e7106a4838ac1b160b3b181c85b4c3dba167d11845913e17d20904a227c26241a0e1767365d5a13e10d27f8ea427c20043d1208c904988d7d419a17f8f8fc697e3e871e0d8b04c5838ac15763b1d25c751e3efa8e7b8f841596e3e10960ccb201b52e3ec0b64546b9c7c7f4cd94e5d7b1d6e50e3e10021e890fa585f2c13a21ed10b8482c2411921f410b90838a44a21498f8be5820ac1b16084b20c7c38ac19966ca6af47c7b8cdd1f0ae33b9d53a3e2fb60a3b06c58392c2d964036bd47c2dec6b663d52b547c28bc165e0e0f0fb09403ac51f1fc30f3c50a3e73660cd8be47df91c2d9d5c8f86929b23e164a178ea647c30043f3a1eb5294d5923e18021f9d25bb9e26c3d6a09b520cd85bd2a11f1f932d6b5823e3f76167b05bd821ec3cf6177b060b85c5c2dce2b210be99626c17a56b0f85c69861a961f0b09331387e12a61f166d05d68363cfa1f55f7043f5743ea96e40b6b687c30949ded4d0f8b3d8211c15ce760eb287c7e7410660bd30be985dccb1360bb320879305ac21f0dc10f425043e3f3a09dd0fde8396419b14e0fafab82b52ec1f16d93da387b62cc1f167b042382b9c870a5f1b3ae85283e17ca351cb907c365cb1ee08f6b107c30042d421ea10b625703e2d420a40b607c5c9419114c0f85d083962e81f1f7521439041ac81f08010bce83634cd0e60f737439841c3ee9500f862b9c5dc2d9d400f8bcb859b4116d5ff78607859b4196d4ff7a3fb85e7414962059128951fde2f3a098b05258362c1c9617db059d82b6c2da61ed32a4882cf453d14df7ac7b8323aebef57c70691557de1002667730fb85e042ee20cb506168216cfeee0c5ab0fbc7cc4146a08cd349d8d2e41b354ef7a13b8cfc44516098b102c8362c7d920b3b0f6985e7410ba3218b17bc32ec736142f784008206c18360d8b0bc58262c173617810f98828d42e9958f785c69af1ad1ef0be50462523de3f320d3cb87bc28643dc61684b07bc3634cd0e7676bfbbc362c2f1617cb049594adaeeef385d068355dde2fb6083b06c58212c1c56082b295b52dde18da6a9ab9bbc2c94c13953778f988e6e4caee179d0f698598c18c61edd36a88e2e2caef175b046d8362c109617cb06958c2e2e2ef0b8d2053545de2cf6084705739d74456427b470b6c539de10366286bb3bc36343e6a1f74b33bc262c3f160d8b042585f2c1a5652b6b93bc262410660bad28c8509de10021e893fdb87b4c16760cbb1cdc8362c1c961f3105988262c1c560a2b0bc08352476123e9cbfdbc20043d120c630b319b5447d9220591c5c88c245e922d98b5dbde51c16114bb78fe995adcc86e1ed339888298c15666a510f5d836ec1b16084b072585f2c3f16172b3ea3526de171a460735e3546de2f3a0add0b6e834dc2fee5f632b5b8363aed6f7bf50f6955ade16760cbb23708362c1c960da904c5828ace6a152b79d8490a6ac56f098904198341c2ece29a104b6835b43d3954b78bce87f4c16761f3b06c58212c2eb60abb041d9ec1c2e4540b78f698318c2cc67474b79bc362c13162e70bb9bc25a41a4a0a88b39bc38ac1a56172b06c58212c1c9617db046d836ecca6d4337a01b9d8dce46e6c3706c599e242fb64536b29bc7c8c8a6f59370fe95e4defc6e7136ac9bdf8dc60b1693784bc831542ef171378fe987d2c75ba0d8b1ca65f8de2f3a17230f9182b0c4e2576378f5d836ec10960e4b0fc585cacd86d) (ReplayFast.packedGroup 6 0xbd8191dc9369bbb03a9014f00676061002179d0fe9bac042ffafd014e80bf805b202928106c182e0c2f061f8322e1831bc2faae6811088a7a041b160e2b50008232c1996178b042587c6c14360e0d06ba85c4441c59e818fa58206c2e3634a106ba83834c74e0cb50b8889443cd031e8904c582e2c3f160d8b0bc58212c2e3617db0535834acc74e321306a485c54544992818f4485e743fa6d801065182a8c2d46166f37e185f55e102098b05c587e2c1b16178b042587d2c1b360c5b069582d3468da08ed3c538f28418ea0c2d069485f33e10321116f8082cd41aea081b050d97e0c1b16084b0fd49063bbe03d7011fb0838ac16560d8b062585c6c1636fb00eb80c7d2c11960d8b0bc58246c3e36fb0184fa9d05b76031fff0bbf823fdb001eb018fffacc05c602177f047f9dab366031e7f04bf8f8c43f5de301b57f9a68d8603fe0138318ac83fa031e7f04bf8a10c3f5d9d01865fad40414960e4b056d85afc69f9b50185d785afc69fa175b046d8362c10961f4b06958fd83b20317af043f85efc5085a9018bce87f4c2f061ef4f880c316cf676085b062d8362c2f161f4b0495a3803fc0351e33831918ecc9759e01867b82edd6c020b353e53638064222346d351b6d80610021e890fe987ffc17a217d1041882e2410920cf720e192e6c3f6a2892e500c20043d1216810408830441c220a37069b8d3f42eb60d8b0fa585c6c15a20a753a0b8275b9803098b2eff630062ff60a07043d85dec11ce0d17048b9e2eb88037fff1b0061006180216a106046e0061c066afeec00d0ffc69fa175b046d82b6c1b16084b072587d2c1a560a4b5000c8444a99dc00184e89c8dc3da17fffbf6d85c5abfff0a37069b9181a9fff0d070bb385c5ce4ed67ff84c48285c122e68310f3d85dec2ece0a0720e858ffe191e43ffa5df9d21c42215dff86958d1b4a33d4dff8f4591bfcc82555ff948990aeacbff1f2d0547517fe13120d0706538259c2ece754b0ba4547fec51e291eb0ffc2134889e5d570f3d8269c15ce648ebb7fcb9c4833d56ffbe9d87b62cdff1f9120df51bfe2eaa623abd7fc59ec838e6fdeb57fd61fc1a1617551b0087a2c1a2e1717044b821ec3cf6177b0bfd859ec2e0e1f8d287f563fe100253770bc09ad3c9c9d50ff8bce87f4caafe0ca3055187ccc116617f706ae834cc17fe08d3059d87cec11760d8b04258312c13160e2b06ed8332c10760e1b24b5555fe10021e892b3f82f442fa21fd1072487adc16ee09f7296d8303c15f2767f3e30832daecff08692e57559fe3fa67bbf067c911fc2e9e1e9f046f971fc2e1e086906129247c8b5d5c7fbe3085a24a3c67d57351f838c4d695447fb79f988fc4221587fb74f82824a3be1f8d37df99efc3d6e174f05179f23adf7f0b770f4f830fcfc8e16deb3dfc7f4cd77e7bbf865982be4f7bd6bbf857c9fafa977f74872adf85e54763a0abb06dd8362c1c961f4b0b959b29aab7f1fd33d378d1b41c56172b211d8362c1c9617db06dd93742837f0bc3043c5fafe100260bf04308598416c248bf0bc08262c3f160a4b06c58212c1c9617db0f5d82b6c1a4a49b705cf8dd14f1123b1d2e1892e24d17e43df04df5a2fec9d241e8a45fc7a241c920d253fef582fee2ee1f7705cf97cfef67e6f3faf37935ece70e5d3f1a3690cdc13a17b3f8bca8ec7415761ebb06c58212c3f16433f8fa58206ccc7d5d3f840085e741c56092b069585cac1b16178b04258392c103617db0ff58236c1b761f7522f78e04c2e461e7d045085ad2cc7f08f534cf87dd2f47f7a8f3e30568fef07e1688b51fc2f143f8a1fef18c082dbac47f098b0fc58292ccf120d8b04258392c2fb61ebb056d914daf07f2b210be982f4cdbbe67d70f718364c98767d56bfefc2004a7be1e88b7efc26243f763c8b12c2821ec15525ee2bdefc5e743fa60d8305c1827dcb6d153df8be887f44a5b543dfb67d85be4175d5ddf8f8590ec2dbbf0c010fce9af6c3df22b2133eb82f4c13ba0dfd056c87f04163151df8bce87f4c19460aa30f5187ccc116617f70597824fc1aba0d33057c97d7c3d8a1e9504ca9b73c9ede0861266f9973417fd4cdf8470884442cc2098b05c587e2c1b16178b042587d2c2e361eab06758346cb2bd5f5fa52f821843f1a08e110888598416c2098b05c587e2c48ee0d2506c585e2c10960ad30fa585c6c3d560ceb06958346c17fe346d2cafc5afc192216d120af827d4c2bf17d53a0b5057e11a21f9120b6859bc2d321f490b7c992b48bb60a89044f859c4da714a5f84009b73c80be17951a3687ea417520e2b06c587d2c103617db047a87dd43e4616bf041a820344a2208a105685017ecb3e098b05c587e2c1b16178b042587d2c103617db05ed834ac13a21ed1047a85afc3d1278a70448820341a920d230bc885f0acb3f519f04258286cd61e16beb4cfc200413a274cf0f685467e1996619f86959a8da833f0b3b0f9d8362cb71d6e9f8bce87f4c803e1ec5264f8328c116617f706c782c941c4a0bff06f787c2c3da651b7379b82cea993f0af92d8f9127c2f1a0c8ea24fdec7c8f3608690bc69bc7c5ce21f8b042587aec173e3b1d360f5bc7e173e571f0f8599c7aae3f471f338fc2c94c4e9471fa7fb9887af63f178d065f56c7e2f3a1fd32a8f8360c170609f70f478348cc7de08690bed88e64b0dd551fa88f829dc2e1e0869248f82c948b5d491f8f759bcdc975d511fa20f9987cbc3e1f0b36475787ed91e0e2506879dadca96e0c8eb30fc21a4e83e5c1f21c79e9bc1b16098b3e0f9887e976e59ef2d485f07e164a09beae0fcb9c4d83f4ff7059295d3ae83f696f17388c5747639441f840087a2417a217d1065b9216c10d25caf2adc5007e10021e8934d782634cbde086125f785f443fa20e4904fb85fdca5b54befb1f7957bc3ec20d8eb1f7c5e743fa60d8305c187a3c15f275f71738557be3ec24df6b2f7c2be4c5dd45efba0785e72f3df2d810f93567be10021e892d7785c2416120b7104b885e0412620d4907158362c167616d30f698344ced21)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d305c987e8dfbc216a30f5187d7dcb42f06105d982be41b1e0ae30fb0821a4135aeca106f77f787bbc28de0def0f6004191ddde186af9cd1c15f216f91c2187abb1bc385e104197d7861b2eb5e18f3b85ddc17ee080f52f0c2be5b00208f6c2f0c2ecc16e62b9cdcf0fed8415b5d9e18b3d8201c15ce0a17067c820042f3a1f9d50b085ff417a617d30fc98314c3f460d3d0f71a1b843daa0bd50bbb8267c183e1f6f04e2bc184111e1f6104349e4eb0dc3179d0fe9b0b842d461ea30459834dc101e1f5f06f7bc1841b1e1f610434826b5d941c2e18f4487f4dfec20cb3051b82fdc1abe0e330b8f87bbc138af0610f4787d8410d209ad045885c24871e1fcb04158362c2f16084b04c587a6c17361e5b06659263c149a1f4d04e887b24e471ff61860082625b6c20c3105188365c3cee0c770fdb9b03c69fa09c5055b82b6c135a08b17db0c392cea766576edb0c7a243fa634fd0bad8236c19b60adb06c58212c18960e4b0fa5835ac1b360d2b04cd8292c149ac5610f9282294154a1fef05b7bc184138a170f0458830138ac3c9610430879d414eae96119f8be983d2c30d572a9dbe98392c3379148b0be984f8c2a0010647645867612e161e4908af4342c35fff7130821855cc2177704cfb0c043ec2088ed730e5985ccc2080f0faf9abfd8602a460cb30c2fdd88c1e661e33087d85e4c1c6618fb0b2985f4c32b21486082f4c3f2667d71a218243b94c31f25618085c3be4c30c0104c4830c42d120ab6f130c300413128c610618828c42eee0bf704079b03c156e09ad39076318760c2c4616c30b51863ebe9461b57fbc18548c309ad06c7711861abe6aff7830ae186135a1e8eec30ede84d5fef06112d0826b4c7fef061be30b0c0360c308010bce87b5413aa0dd505ea85a7c133e1fdf051f82d751f420b74d7d0c223d9f43086920ab63e8610360d8b54a06de863e4a1f5f25df85e7bcf431ed70bbb85a7c3fbe1f8d62009df5bb74308d7049b87e35b0020dd6e5d0c286491ee16d8f9d0df95cc56db3a18400821a48136673b0b8468e8615f208693ad760e87bb4229a0fed0c2a0ca8de7316eed0c381c1a0e1707043d879ec2ef60c1705738225cc97595a19b4eb96863f760b7b043d85dec830df9a18bad82b6c1b160e4b052590cfb53430cbf4e50726862fb60a3b06c58392c13160e2b0b658fd834343438f248f95ddc1b163213071582aec152a7b8f346873a862e3e0dc521c78362c13160e2b0b55879ac11d6093b2c378c84c2e2aaaa123c7827e3554308017e5082a4ca56e1f710415968e4c5b6084b0f908332c57a1fca1a58785e1416e232b2ce50c5afda641eca18be2822c4871e61f70b848ff441b161fcb1db985e2c3f4a0b6b06027e2863f3a0833042a835945326c0a0d450c34f43dc656aec450c2f941332c0a10f3d8341c534245a77f907028615ce8f2133077fc8610660e4706638329c2e2e0dd928ff82b531e430c010fce833ec108e0c27066c83704143217e1069e8214cc41ddb218b8385dec112e68bb2c4d821fc113e0dc52afb74c871242d520c990d3a3cca6e79370f68a0c86ec6e09d0fe90cd3f415b60e4b05259335bda43435706006b4863cf21691066194ec457a1b521d2908d3f3aa43a5211a7eb9486135a462ed290c5d6c11b60adb06c58212c1c961f4b06958292cd46dc921b61b8274312431715054a82654763a3cb30f5d836ec10960e4b0fc585cac5ce26a36cf10dd21c5ce27a6ed710c33e59c43fb414710c5e343d7df62184269c75cd15dd621870a96ceb2c431e890fe98245413ca0de506a482acc3e221743691085b442d720bb9059c89e341645d221846585b2c2f160e4b0fd5828ec95361eb90591770862eb60adb06c58392c3e960a4b6ba07d08613120c690b3485d2328431ead2eef790861c560d2b0b958362c10960e4b0bed8236c1b766751329b720861562644ec410c7e74106670f73747740865c824c0ec810f61050182bfc12fab85c5dff831e7b48606ff063ffe16f932569e3f480760a890b44927e4177e1f2d4be0ca61c49ae2ad71d8e994db0f830c0104c485e74106692c10f3f82574129a8ac10f45aab042ffa09030b7c9321c813a78fd4860900ec151216892ded95ebc3cf61671071887bbc17a617d3072385d1c12ce176728578204c3f460cbf22ff907e416921f4906e482f2413920a4139bb93b0c133a7d85051082fc417420ce50646835cc2e3e413b04e283764a2da0cb90425827a41996083b2bed8c84c1b160a9522187ab062e2a3212d560dabfd860245c2c560c27fc8ec61f0b070190f732583179d0fe9ac304194616a304bf8253559820bff2bb1ae00359831e8b0b7c9321cf1fa90c1201d82a242d121e7b0718927e4df860d0d0b5f917fc2faad7010fa482334d2fa57dad860f60043e7ee0c0c860c5be4a2ede0c1cba087a2c87be80c19a7e85d6c11b60adb06c58212c1c961f4b06958292c68dad7419088b00032e83a7410701826fb4e836aff26ff85be4a20dfb41845185bfdb683d8010f5f66d07668208a30ffb838fc2dfe38430f376cd061002179d0fffb29043daa09d506ea82f541aee0ddf05ef87f7c147e0b5d04d7a25041c060d3f0f45aa5041b16171b20ab8d1b41a56084b046d9d05c9fada94187158d1b482ad89418fe9b59043d16c30130e1825d410360c1b050d967c41b16178b04258370c15760b9b041d82acc63b23390eb20c34fc3d5a1fd304ba8206c143659f106c58212c1b860abb041d8a84b9483d8414220b0905b8820af706078380d44831ead357f7090612de1faf07019c78cd5fddc418bce87f4c76ba94410fae8360c170609ff07018c90b28832d7304bf82ffdf082b800c220c7a2d1081f841a6ffa7604aec5d8418fff85dfc11fe1ef71c21821bb108308010f4487ffd3b020bd10be887f4410620af70f7b827dc2fee0bb747c094b6d860241c2c7c0c7f4c2ffa0a031a7ebf8042eb61f5b046d9070c1b16178b04258366c2cb617db0b4d8316c16b60d1b0f5d8ec75bb0217d50ba68233410e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f612408826642fb20dd956909283bcf63179d6dd882b742fee0d8f0612bb2c3b763ebb144d88223bd7638bb13def836b43d1d8bb18f56a16c4196e447ee9d8c7cbde36193b1d4d8a0ec4125e0e0374d860ec62f3a1fd30701ba6c415ba0ca3055185fdd1b635763046982cec3e76247706c58212c16c2cc00c2d8db43df36308010f4482f442fa27caef4d8c7ab5a461a9b18bce83375158189b186d69aa5be3630c0f069f822dc17fe09ff6c00b5ac468da0e2b069585cac1b16084b072585f6c11b60dbb5b58cd3f4ca6dd6b1c858b70848bade6b18f329bec415aa79ef3e307eac610d2bab18fb0a7283b5631f0b0b8a82a54132a17950607834fc116e0bff04ff87cbc79663b1d0f5d8212c3f16dcb1aac3884450641ecb1afb182cec473276fec658c330c4f1e3d4f0591752c63f3a0c17070b821ec1af608e70623b2e843db1d8b18bed9bcdc9d1de8b19738ace83516396210fca722c63ffe29310fc6821bc164a8f30c858d88fc422293210bad8236c1b16084b0fa59867b3e630d07065385c5de8424e0ec798f5cc42e5a447edb98d74fce70dd731f59883354beae17170f3d859ed1a621fff0b479f1852041eb318fffa4cc43eaa8d310b47bd084cb4e0d06c998c5be43ffeed3105df87cb449ae2987156b994db3a631f6123177b4c63ffef5310b47a34c610d2d530fa98d82ed2b42f060ea98c7d85ca4195318fc6a5083ca63178d0434a78838a63e6310faab24c3f26308010bce87b541baa344b43e86a4c6689677d6e498eaf441002179d4098821a5e46217690fb4823a485c18131dd18820042f3a0b696d18678c63fa64111203787c8dac620ab312aa9b983ac631fd3061997443cc63c6310fc69edab8c63d23104db9933c11edba318fc69777bb46317690fb4823a419d208cf64188283be4634ff71738963fba46308010bce87f4c3ffebdd10679830cd6fa20b690bb487da411d20ce9042b85adc119e0dcf0be7830bc3f1a483b0fc7ba0c4141e1f614c18dc5dc159de8318504a20c590630d252270620c63d8a0bc50fe28393c189e0be55fe89f184a38e688132306ff4610661fbb0b3d821ec3cf61f270b8b8d804723db7d1840085e75f7a21ed506ea87e350fa3603b056f7ef463ffeebd1041b87bdd27a1ebd1e5e8aaf463f1a5ffee5e8c7e35c842623f61e8926dc3eed93d18fc6b9084c47ec3d19a3688445f3429320dee8ed7441c6e0df70617820fdeea21f8d311fb55436ba3e5d10fc6a654572a1e5d1840085e743fa61fff626882acc157616bb0f5d826ec1b760d8b0bc58212c18960e4b0fa585f6c17b61f8b058d85cad59a20b690bb487da411d20ce9042b85adc119e0dcf0be785d743f1a346d0f9185c8c3e86278f0f7a8cf3c2f861f8f0bc89669dc4220861050783494c8c244e1344082f143f8a0e4f28e38313b59a31e896a68829243f1ad5510f91753463f1af7512fff884448151c4d18ba182995d1a288d1057b8373deea1e8d18fff87bdc2f9ef750c468c20042f3aa0d10bb4823a43f1a5810d068c20043d12f75105e885f4414926aff3b3f832dc2f5a8751067b7dd463f1a5fff389b87c8dc8424b892cb771d46b3aec950c3a8c7f4c3f1a5fff4ca8ae545c842623f6aa8ac4443e4617db0fed820ec1b16178b042582aec17361f3b0559ab544c8ea37b6d6a8c20043d120bd104188318c73edd5518fe985d0c1a860ab3205482184d7722110dca8c2004a5a2179ccca8c7f4c1036241d050d725463f3a167b04038211c184e0ae711b6bb944adfe0bf10bcc833f47e62223904447b9463f3a167b042382b9c46da56ff069e85e644b01e6518600942bcf5fe1e7b040385e1c108e0ae726879dcdc2d1216d92b7fb408364a31e890fe9822942d4a357305cf70946bffe0e03045b7f14610021e897028836041ba20bd10be8829242cee09f70bfba514708a21e7b0b8bb9685f0a184518b3dbe147e0c20cb704d69abfc60c66638d428c359c2ece087b0f3d8239c1a2e9051850b9801bc0a3d9e10f3d8329c2ece171748888305c10f61fbb4188bce441b2e1e770bbb82fdc101e34fd0bad8236c15b60d8b04258392c3e960d2b0525823dc15f2a000f9c8e4e443e4a1f576e8864e47e0c2e9910bab85a7c3cbe0b5f0b878d3f42eb60adb06c58392c3e96081b05258cfc415f208690f6882004173e2f3304d685f5411420d74f4c8eb245052208037f488363c15f21f61043485afc1c3a17d5371782673fd23179d0fe982be52d2217830f4787d8410d2f691865f85f54f7cdd691dc30b3a832d23a6910447af7834d2308010bce87d8410d2fd210f6a827541baa0bd53d2b72a462eb608db056d8362c10960e4b0fa5834ac1496e160c148c20043d121e810608828dc1a6e8a10d648c20043d121f790b7c8280c1006e8910f4083044146e0d370bcb8af45b12334fd121887d2bd123179d0fe9bdc4415ba1f3306c7859bc3ec2086911d987d2c11960d8b0bc58262c12361f1b0686827d4c2beb500fb88c20042f3afb110f6a827541baa0bd50fefabe83f6239b11048787a3c76159b118bce87f4c3ec2086951888360c3f060c6f2747b8c47d5823472d188f600450860baec188d7ffdda221f256e88c267c3ebedde0f688ed78419f2179d5a8882b7528c1b511840085e75d2221ed504ea8375417aa169f0fef82d75e0c2afa0f488f2444d5fda9118fb0b29839223f111783089683e223f06160086c4462eb67b89046d64447ebc208010bcea98443daa09d506ea82f5415ae169f04cf87f7c147e0b5d72d0bc184111e0af967d06984610021e895108830443eae0a37069b97ffdcb42f0614508cd3f42f2e175b06c587d2dc4230af915e868847d0221f250f2f82d7dcb42f0610b87826b4d5fe17fd1a7e82f4c2eb60adb06298362c1c961fef0fa585f2c14960dc519f8a8e83d02397e10bfe8ac842dce177b05bdb5185bbc2f061357fb004770c20af904d6af7837fc3179d0fe982be51fc20d8305c19b04b1fc309ad1f188243b6fc309896b1085d232fc3179d0fe9820cc17a6) (ReplayFast.packedGroup 6 0x166d6314698a70c52c629da909abfb0c530bad0547ad485f3427b3f156b8935cca6dca298fb0821a5a641f2298fff820dc3dee0af90fc6aec04117dc229e5488d3f51242c8b0de14c7b35f8a1dc29840085e743ffe0b690bb487da411d20ce9042b8295c2d6e09b705a78233c1b9e17cf0417830bc125e0d2f0680822043cba1f2f0f45b5a242ffa0b25067cbe1243ea21f8d41e4826a4162a1e9504348d1b4141e0e2b049582cac2cda0d8b0bc58312c2e360a6b067582c6d67921f8f337f8a4bc13eaca48d9e4fdd2417a608130bc28393d87930be57fa460f27d2921f8f73a4a472452fa08610fb0a4304141e1e7b0b36bdd24990e0d070be982f4cf1fa16893eab82a243f46081307188313c2ce29a490502ad8241c9d91c984cabeb25bd920a0f06e28393c17cab8c8ef64c20cc2cda60bb7ba485f4c3cf617174f9882f94182a0e4f05d98271415c60c4efd64c2155a592166d305dbdd24129a0bd30f3d85d9c2e2e8f48e964c262410660a0f06e285f141c9e0c4f04cc8799594120d6504b2879ec1a0e0e47066385c5c2e920dd905d9830a43cf20cf346586e32618020ad5269387c9c194e087b0f3d87eec2d8e1fc74860b282417f20dc12e079b51bfe93166d7ba49823c17a67c610bc996cec8bb58f49b7c9917fbee930c17043d87eecf8c257aef3a4c295412d229a10534b5224141e0e0704838341c2e0e087b053d879ec2ef60c17041387b1c15ce90c1044b826b58a920e4f06e2b1824175a1ecf0fb882c242f96082b06c58212c5f764110e2a4c30059412099905fc87d142d42339cf4a4c2ae5e4920ba50f8aa852412d2d4890507826b54b11a14994be8262410c21f610507859b4c1764c87201d9e3f4e6ee1e7b0b4482a2534920ca90593859c42e92b7e10f5897ef493399a4986009176c17e225fee524c2b3c2faa5816f924f3a252712cd890430b52243ec20a0f0b369321cc176403b3c7e85a2415121e7b3eaba3e24189e17ab04e28362c1c9e4ddb0bd999913f09316f90fc787e35db12297d0f3a87d8414eaf78949c4834551f1217ab04358362c1c960c6b048d9376c19367d5b04fa9605c159d8f89c64482b3bef131e890fff8299418ca17a536088a4bc1a920d8b05c887d2c3d960d9b0b2d838ec2da216b10fb1832446b459389e744b0624d8220d8b0bd5838e412721f1105118a453db130c9567448d1b39b13e5890fa58232c1b16178b2b089376bcb13e1890f44696263d12c989152a82994d822292f06c5835243e9634a0e4c4c7a259d12c18936088362c3e96e18984e88d2847325c1898b858b1cc2f561fab06c585e2c157609eb545873a261c56292f06c585eac58e5d689867cb02242e2a0a9504ca85e54763a3cb3055d85aec1b760d8b0bc58392c2f9617ab053585cac164a1f8d4e4485be43f1e0939061187ee33913e4890430b52243ec2f488c644c7d0c1271f4898507859b4d9f5d48984b487d84141de4898f44ae22412d20a0f584487b4371131ed178448283c2cdaf5310f6787cb53061f0898f44ac226135a0b090b84838a44661a08984d69c5db8113d609059287e357212172d0b3682eb4141e1ecf6b8487d8410d29908eb84c7d843ea208690686b2c243f1e9b090f8abac24b0219b09b893bac262e86483b750472c2615728d0945048313d2a120e4f0fb882c242f96082b06c58212c169608eb0665889cc14a21ed0c684c37142f8a0e4f0627a54271142099905f29169c5642385d7f906e427cc12d108ec84c2b9d20a199098b7ca2fc43f1e0915053288f3c90765756e884c7a24141eee090b7ca2fc43f1e0915063282994479ea270f704fd4c43d9e1f2d367d821853061b609bf1e9b4e3ac1309690507b98263ec209ad4c187182617a617d330038204cb1366e270f677a826e26e34a113c7728261332c0a0c504c22c42f4a17093bab87fe3241308010bce87ffc2ea61f0b0701a8fc416d217690fb4823a419d20857052b85adc136e0d4f05a78233c1b9e17cf0417830bc125e0d2f73f8826a414aa1f5504b48a684141e0907058382be43f1a1f610612836b414f60d7b372b8231c128e4e7706c5a01c415769e31072779fc777e20a0f0612836b415f2c530ddf8c2be43f1a1ead641887c55d3628bf18b7c87e3cb0221743241d8cf3c4f1da3f18bce87f4d1be20ca30551822cc1a6e17f7057c87e351b618df1eaf882be43f1aa9b0eaf8ec7c593e299f142f885f5db3e185f18fffbdbc4106ed9f1857ca93c333e31fff062fbdbc414bdc9f18fff82bddede21ef6d8f8c2824184a0dad60f8821a5fde1c1f186ca833e5fde3eef17cd887e3584a25ddef778c5d5c14ee45af0fc69247bede3f2f10faa825a42f2e0cb705c787e5c2e1e098f070782adc3e1e0af90fc6a54c518e25f30f978c262410669f710f92826941b4a1f57066b859dc12ee1f4f06cf87c3d29e2172d0bd68217c15f21f8d5e38653c789e21f795278c7ab527a1c4f18f5682be43f1a29314a10932d43d5e1ec505e287f141986081f0bb7826643cf208c70663829ec3cf60c7b3e308c6033ee30cf963b885e5c196e0b8f0fcb85c3c131e0ab7512085cb527a1c771f5b8b2dc41ba20d970f3ba6dc63f1aa5e0f5b8c7f84172edba0e5b8f09c557a2937105bb87a7da4e19371c0b8829dc2e9e095f0fc6b75c4cec66afeeeb8c5cb410da17ad0fcf8935c530e30cb19c385c8c71961ec50fe28330c3fde0b6f60b8aa5c42df242bb0b576a5c78ea21e7b07238331c857616af05f282665cd622130e0b8c2355c4e18171840087a25a4e20bd10be8820c41bee1f8d0f569abfc2f5a0cf741d885e742df20bb71015957fc522617db0fed8362c2f16085b05cd9f66c4d1239f6e938c7e343d5a7768f138d071d8ea1a27194978352384e30b370ffb85d7d9c41bc7198658935c530e4cb51abb8b3dc3e458c71dc3885f5c15ee0dcf06ef879fc12fe0b7f0701be1c687fe1f3edc38f6ac584a2d3b149d8826a414aa29a104b48241c160e0a7b06bd8231c128e80718701b9ec42d6e092f0507830941b5a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xffa9040087a25c2b20bd10be8bf9a4196ef53120e19abfc2ffa09037c2c982ed94821e7b05938329c2e2ee258f0acfd96410c28e59357fa79657fc20ab9420c679661412f53134d18e10d61818e59a1548d3f3ecb309597c2cb1964d5fe8fe17a989a68b8cb317fd1a7e8236c10960d2b0f5d8ec7568b260bb0f3d82c9c194e17174ec0b896610667c61067087eec18f60b7b3047821ec14f6177b0fc38305c170eb858da2cef6647612d520ca2cc5f5508b209f52c0baf60308b30bc326d37e1661572cf68dc2cc5b9c17a617d3328782b5410160e1505d982dccf569d0598bce87f4c1b061f83051b827dc18ba095d49ccbae643d1eb8617eccb26850f52321371d482654cceeb3a121c7820ac1b16084b07158332c7ec1eb99feccb0e64f8c2608f43d485c7c15ca3472c9ccc21843ec21e8f61ccff66415729d80fecce106418ddbd998f47832ddf2519d998b5685efc19ee08696674aa683eb331e890fe982294194a0aa50bab829dc2e9e1e9f0f2f87e24126686190fa887e351c32d7190400b2a642e1e086904d69abfd8e320a031a7e837142f8a175b056d87fbc16de0d8b072587d2c1b36165b071d8292dc42209d10fb18ae8c2f0209914a8485abb95331f9d0419bd4c43f3e55c3357f85ff469fa7c61305d85d6c3eb60adb0fdd82decc11e1e7b06c585e2c1c96087b0bbd87fbc2e2e094b06cd8596c19d60a4b0bfd87e1c182e16e70be982f4c3f460813604c82714bd1e0b6ee04cc20043f0a17850b38833c42e326c0f0bc0833641c622ba3051a8c443ae33403b3c7e992b51631a719fe2887e7b8e336aff1a7e85d6c15b60d8b072587d2c2f960a4b3ad762c672a32170f0434826b4d5fe17fd1a7e85d6c15b60d8b072587d2c2f960a4b3ad7837142f8a1fef05b7b52c4b79d9519f8309dcdcfaae16892ae1859c416de0e314d249abfc3fde17fd1a7e827142eb61f5b06c585e2c1ad60ceb060287fe4170a1fa304f485c642fa66a39046c6386610c2a91110888292c1c9655c3056d8d3f4d5fd8619b0ff821853432fda10fcf66866e62e0be13047933e42e1e1fef0409821a43ee20dc5065692c3b8433ffe96e0c85a7d59d208deee0cfe0641a7e1f2f045b8303c167e09ff05ff82be4ae2e1f8d1c21825bd083309596a747e0662f3a9819056eab3a33033179d640c8237559d1c819eff4a80652032ace9680cc2be552619019840087a0559d1a01984008360559d18019b5db85c23ffd30ccf5ff4eb3a4115ddfe98b6aab3a4167defe98bcea1fa411ba0cdd0517830fc2dfea7e95674827fb4fd317535374a1ba30fd39be9059b87fdc1a5eece8cdf4f4fa416d20c570f5b8333c3f1ab3e9e67485b3ba7d3bde90b6a85b5c16ee08cf41f4c7e3599d216dedef4e97a4a20e17fd46f4b57a4131ae650c6f4c20041702ace90f97757a6f52ef62104aca73a34bd3f9e904a6bff048bfdf9e98600826241692694b23c985ff5fc02e6e95d74a43058792403b2643bdd249d861e7b0b4482a249db60e47066394c14191a0a8d05d09d5b4d26dd6e9840082e05b851e6e986d8beba34dd3084d315371ba759d2dc28c374c2565a0d1fae9c60085a2375d3098904b287d941b9216890bfd87fec100e0a07043d829ec3cf6177b068b82f9c2ece091737c99704b39d3ace94c747b3a61c7eae20d674c5ed52411cce9857cb600319d33b1d2ac39c4dd0641d4e9cc7482c94b91e0c0f045b82ffc13fe0af90fc6b28a331d3cf690607822dc17fe09ff057c87e35b00209bec874c38ac1a56172b06c58212c1c96081b0bed87e2c11b60dbb184d73da63ffed06904d48335414aa095569b485dfc11fe08370f7b82be43f1ab3690b47a7cc43cf6167b3e30a430366d31f61611474da61ad2096914d0879a414d2395507038241c1a0e17072313821ec14f61e7b0bbd87bec182e08270f6382b9d21820897159082185da42c5490bfcac5a512d1c96985d6b768312d30af90fc6af9a362d308010f4482f442fa209f70bfb832ddfcd309ad66946f9a7e4d2172d05d6a39a42f2e1e8f7234639a7e0d2a9a15d34b60042e3e17bf0fb88371416123e5324c76e9a62f3a1fd3065182a8c2d46089f06e294c3be4d33ea16ed082f4c3f4608134410b51a5e8d2179d0fe9bc1a528d21f5d04ae82ccdad227bdefa34c5e5c3d1e9468ea34c26b4cbfd9469e234b91a61b1eb5212f9f711a62f3a1fd34c34aa1a42d46db20cc34c37142f8a0d6ed434da5bc871e206323177c1a61a6e74231151741a63ea2f2290f45afea415f21f8d7fd4f2804bffdbfa98bce87f4dbb52178304fb82be43f1aa3a96dd487a3c2cda87c10430bda450f5317951a368d9746425dba98fb0821a5a752f3a905d6a86842f7df3a9f1d487b354341d3a984cab62c46425e3a9f02885efb4753172d7ed48282570c1fda98f47bd4c48b85dda98bce87f4d8e520ca3055185a8c3d4617f706ae82be43f1ad9a90b96826b41b1eb9a9fa989bf0bb35392a9050487d8410d28aa9298790e3cd5fe0d8b0bfe85aac11d6085b47548227d3d52e051043f67aa63ee20c2d369c832d42d318ea984cc82f957192e6a906299f43bcd530bd3060b8385c10f60d7b0b6387f1c188e68f7066c8341417f18aa986e285f14113e950906f764aa610660d8f0b36982edea6251df43e0825343cf617fd3e3085d9c2e2ef74961e487eec18f60bd30be98227c10f60a7b0bfd87e1c1bf6081747a4a7cc4182ae0a905d98271415c60deef054c20cc182a081505d982d4d08020ae305cc832241bde0cd9071885afc13d217d5050282334e5361f6ae394c20043d12a52905e885f443fa21f015a94b34a4196e5ff7357f85ff469faf74961e487d6c17a608770bc58204c3d560ceb19599b4e39a530a09331c8c18df361b5298b96826b4196ef53120e1694a619f2f928e294ee78416625d3afc94c7e35b002ca29449485cb57bc2f53125e1624a73c52211104c587e2c14960d8b04258392c2fb61ebb056d8ec756d619e29cb1485e5468da0d2b042587e2c11b634fd5b98658a74c52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8db056d8362c10960e4b0fa5834ac14961f8d47006b4162daa088f76fc825a41c060d3f2e4787a2c2cdac5d973d087e359c71b905840085e741412b5790b6a87b5413aa0bd576fc85ff41c060d3f0f4582c957c0a1f6167026f8162e5a16750b5687b7d4bb2bc28e702c7e3410d20d75060d8286c2f16084b05cd8332c13a2565719f187b34175aa5d970286a81610021e8906c082f442fa2083105bba80658bf20c0f0bfe8d3f412060a030f4585d6c3eb608db06c585e2c10960b250be585c6c1b36165b0bed85a6c18b60b5b068d87aec763a97f96002a15e4131a1f61331ca76654bb29138e002c7f4c2e5a0bad382d833dc18ea0a750ba6830b43f9a08cd0b79821cc578197f9865b97fdc12d2857962ec8263528a216f905dba5165bb01abf98fce820cdf142fdf90ff282ecc15c609d306a28214c5bda0cd8fefcc7e75814297790fccaa283dbf3cdf94d7c834fb9bf31e8b0fc6b97e4111e09690b929df5bcbf31f61504482b7b8bf3e9f906e88365c136e1f8d21ff823dbd3f3b2f944fc837dda5f189f98fffb47e4106ecaf8e8fcf07e42fae0af70fc6be1c383f308010f44a4be417a217d10524859dc16ee1ff75b7ca8064181db6f98ba987a2d4df2172d61bc69be63f1abaf90504826b4f95dbaf9865b825a5dc719af98f85be4c559d1aaf985c0acbe395f31fff045f85e35aaf1b2f98bdab1ba3a5f30af9497cc7e34bffede7945ac70be62df2dde11728982eb79f308010f4487f4c2e5ad7790bab829dc3cbe0c490b99ab3a411be0af90fc682eb42cda1f9f0b878a61c49ae08690fb08abf410360a1b070d8362c10960c4b04c58216c1ab6093b0665830adc422d35904ca837144b4668710bc075de619f2eb78cbbcc30042cf60ae733078290456421799479076de65642777714d07ade759d2f379051b87e34f7bdf379840087a2586f29d790608b16e4801dc379840087a2417a217d1669497fdb3af3d9795abc87e34175a166d4be082a3b6af30869505c755e63ffe1ef75d80795e62dfe0af94710b6d030af317530f45a3ee372f316f90637765e722f23b1d0f5d8212c3f1608db1a7e87e3442227b3ec8bcc7e3599d2d5d90bd6829fd21d2346d6b58779e62e2a0a9504ca85e54763a3cb30f5d8212c3f161f8d6e58799e63ffe0e5706db87d3c179e1fcf071785cbd38f2c2795ff482c95a0f2172d0b3682eb41c1e83d904e7709e63d8a1e955ff4b41e42cdacfb8ce3ce91e528f208af0f85ad1e5ca6216ceda3cc383c1a4ad078ca3cc7a2c164ae078d23cc5cb550f2bfe90b368383c10d21f610fc6aa1a350f31e9504caaffa42cda9d310707741e7c0f21e8b5ff4781e77fd21753057c87e347086084f0b7cac3641352096967dce82e41c1d8fb9c3dc87f84172e0a57046b87b5c126e1f8d7b1c61ee7b17294d956dcb26e414ee0d4f0b4f8797cf51e16f90b5787e351c32ddb90b879e8fccffee3010bfeac6e3bb730869147e8d3f52eb1adb9840087a242d021e810608828dcf51eb9b90bcbb16e63f1ae2116c4897ffb73737a3f33ff87e35637217fd2fff726e77172c6b96b5cb7ae3637339b340dc879ec2ece171711a9899430373080704c382b9cb47ddeb98bce87e359d7208dd6a9c73ae6efae38430b7cad4e4121dd6b9865b85be4f47e1f8d4da071ae610021e89043487e343ec2e2b906c082f442fa209f76694a76649ffe1e7b422878ae62f3a1fd35a5c823741b061f83062e825742df20c6f71d48d1cc1a2ad7d8da5cc20042f3aa0b90f6a827541baa0bd505ae9055b717342af6b74762e613521f5504b48a684c56e17070f3d85dec15ce0a17044ba02e341731f8d6674aeac3017308011f50b37645642d9090430bb76417a608132c4da75650e72d6e9799c87a043f1af068c39cc7a243fa60ca5055285c3c3f3e1fef6a34a61a5a9b1f339eb74b0ce43d1e088f1d85be164121dc339cc34820042f3ad4690fc6b34e43daa09d52d2b734e762d2a9a17c9cb33a36a737a3f4da0754e6126e1e8f04b4b1764f47e16f942207e4e73bb217bedc9cc5c3c2e4a09695e149570cfd7e34fd0bad8362c2f56b250c89cc20043d120dd105e885f44172e09f76694a51453b31ee3985cbbf764d5fdce398b7ca6d031c7309377b1cf33a41badb6398bce87f4c15ba0aa30b5187ccc1a6e17370bfb8203d60721ec50f4aa88e517b2f239de149abfc10fec3d90b568363b447317fd0be98fa84182e29a1043db176578521fbb0b7cb64042cdef1017bec87d842d5a23b30fa58232c19960d8b0bc58212c1316091b0f8d8286db9b216bed81ceaf642ffa0b251f5085f4c53420c1762ecaf0a410f616f96c8087eec2cded7d97becc363cf8c29d80ebecc21a43ec216ad11d990e3c19960d8b04258262c1c56082b400c6af67e7b20b5545eccfa845341f3d9b57fb0f641b1e16ad043f82c95f8a1c3d98b92a336307b3c5291a7e7f766196e17255e149070b3bb3178d59ac7b767e74236d3398b737662e0e403b0bbd8225cbeadd5d9d67485e3c3f1afab0d2ecc2d550741c5d98bce87f4d843217534a6c82b742dba0aa30b5187ccc1a6e17f70bda87e35cdb20d8f6b6cbe164c176f5314da0879ecdf860b27065385c5cd5fe17fd712c75b661206b9a9357f79b6610d21f614e5082565f0b209ad0b379abfd26b21f4b04658332c1b16178b04258262c1236085b0f8d8286db9b2bc29043f7736759b20b350fdabec0359b308017a6c830b319b3bc2937e17d3662ee2271d06ba753663ee24b0eca6ce636511b216d5056b835dc199e169f0fefb406331b30b6906a78233cae2ed6e8c46cc33e561b1f0d98517bf66361b3f599606c85b5c16ee0c3f41f47036618021f9d56ac82ba42dd20c570f5b828bdeeb2098d59f47dd67ceb2428f0bfea5d66135a6afef3acc383c3f1a38430427bbfa410c2428f0bfea2d6416161795467462d67216267371a366cd66195abd58e9acc32b56741935984e887b44694217110448826444a21bd59b33b9263dd1619d598fce97a3c1065ad598bda87e35a0b2) (ReplayFast.packedGroup 5 0x7ffd3f8a0b69052b826dc1a9e17cf0617834bd4c899fc58f4487ffd4f8a0dd1072482e5c3d6e1ef706fb87fdd4c89a7c58f4487f4c3ffeb3450f9285d5c11ae1e770ba785a7c3d3e0c5f052f8797c12be0b5f0baf87e24189209330b9985ed559d208df0f45833e5698a17fd05018200c69fa0b250bad87d6c15b60d8b0bc58392c3e9617cb06cd8596c1c760c5b05ad834ec14969ac5052a825543eaa096906b48a68472aa170f07038341c2e0ec96919f8821ec3cf6177b0fcf87e1c182e0ae7044ba1d15a6b19ac5840087ffc3f1a211165a2a331410d2e21151d0827441b8a17c50b4987d8dd98a0bad1fd187e7bd98bf5990b7caf0a460858cc58b87859b57271b4c5859287d443f1ab8c50fb085c3c12d2166d470c6e317d68a0a5504aa87d5412d229a11caa85c3c1c0e0d070b83821ec3cf6177b0fc38305c15ce089704d68ac8592d21f9f19518206c1c360d8b06258262c1856e8b143a2c37142f8a1fef05b7aafe4cc1deb45e5a2af3e4d5fdcb458b96a9c642d5ab938d9a2c7e759c8abd45071e87a0c107e1eff057cacc137a8b9d4505e7b19133a8bcd45066782cbd0c89cd45eaa285ddc17ee080f4db8755163ffee1450bbf823fc19fe0c370b2f82f7c2fbe0af962fc8240c2f6aace90fc68a10db08216f96a7478517fc8aae4553228228dcaf1fe458f6b85cdc3e6e0af90fc6b29135c8b0e3f5322739163ffe1fe106cb8315c106e0e37059ba991615f28a44e322c2be574898645857c828bdccf1ba458fff87f5c2dee167f06bfa2913948b8e39514262917f88a17d7057b8373c1bbe1e7f04bf87e3599d21f3efe22c200555f2179d0fe9a8a1415ba0ca3055185a8c3d461f33069b85fdc3ebe093f0519ab3a417fe1e8b6ac28363c12d2166d0b92b17643f1abc29791c85ff42df2166f4da0bdf656c7208610fdd859ec16f6608f043d879ec2ef6089f0bfd8305c2e2e16e7057282f4d3ab20def04e285e95fb0a23b31a3687ea412565f330bc5838c419d60c890b3887e13fb0b08010fa58232c1b16178b04c5823ac16d6178564108f14bab0b0b2564c282635b30a16ad0fb0821a52d0a16beecc2c21fc175afc516dbca9763930b1f8d0fb0821a539429e8514d08341c3cf60ae704d68ac852d0ac969043f67a17ad0a087f05d6aa144173a176d0bea8b34bad0b16ad4b42fea141996da8504258286cd61dfa8584e8822447ec5da858fa58232c19960d8b0bc58212c1316091b042d87c6c1436dcd8d142c2005390a1e81051bb17e43f1aca00ce42c5e743fa68f05046e8360c3f0609f706af830fc18ba095d404287a3c12d217b55674827fc3d16166d0b92ac3643f1acf050b7ca7605934287a90430b8c43010b17b5567487e3410d21f616782b2685c621cf05dcbcbc3631e0bcb050b3b8267c1b3eb5790f87825a559d20cdf2e4787a2c2cda1f8d1c21b0be43d5dcb05d502ae4155a0ab305e2fc8d3f42eb6))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b102 : f 102 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 73, 85, 90, 113, 169, 193, 204, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 204 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h73, h85, h90, h113, h169, h193, h204, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b36 b42 b45 b56 b84 b96 b102 b103
