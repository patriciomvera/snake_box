import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 1187857) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (.fork (leaf 29139004465157) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (leaf 1237015)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (leaf 31337759301641)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507029) (leaf 88520954929289))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 12550660251) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 55528894275589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217)))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 33538661834773) (.fork (leaf 64325255864341) (leaf 64325524299797)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161687)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418983)) (.fork (leaf 135801968418967) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 119311039013063) (leaf 119311039013061)) (.fork (leaf 128107132035269) (.fork (leaf 128107668971721) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59929625468997) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121510062301381))))) (.fork (.fork (.fork (leaf 121510062301325) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 52232104534031)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028197556239) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405666967751) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777)))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510599237781) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 65427317923927) (.fork (leaf 52232775720983) (leaf 65426915254343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106488855) (leaf 65426915254295)) (.fork (leaf 52232641372183) (leaf 103367511432038939215151174))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))) (.fork (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287348809)))) (.fork (.fork (leaf 53332287348761) (leaf 53332287234073)) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 1810525) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699579599) (leaf 140202699579551))) (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153))))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018385)) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (.fork (leaf 6778806307) (leaf 6913024067)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15772442819)))) (.fork (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192165)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 128108608430249) (leaf 128108474212521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)) (.fork (leaf 147498100659037338361987240) (leaf 138004616012003))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 1957999)) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856913457) (.fork (leaf 62129722695761) (leaf 111225898279995991999184976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 138005152948451) (leaf 138005018599635)) (.fork (leaf 2007157) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)))))) (.fork (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 16980598971) (leaf 17114816699)) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732019293)) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768221) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (leaf 4227345))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4243733) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (leaf 4292911))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276537) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4211023) (leaf 4260175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309327) (leaf 4211027)) (.fork (leaf 4276563) (leaf 4325715))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4292957) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4211067) (leaf 4243835)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4325759) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (leaf 4407687))) (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4473239)) (.fork (leaf 4522391) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (leaf 4440477))) (.fork (.fork (leaf 4407711) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4506023) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4522433)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4456937))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4407803) (.fork (leaf 4489723) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4407807)) (.fork (leaf 4456959) (leaf 1204235))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543863340)))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1925259)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (leaf 11543928876))) (.fork (.fork (leaf 11678146606) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 10201489432) (leaf 16308699160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11544059948))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13691543628) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 98967589650476) (leaf 12550766636))) (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 12550783022) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 14698266670) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12080078900) (.fork (leaf 109963242962996) (leaf 136351522422836)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13691740236) (leaf 13825957966)))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (.fork (leaf 1990715) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13691805772)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115))))) (.fork (.fork (.fork (leaf 1794243) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 15772270670) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 1925211) (leaf 1794163)))) (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9730719828cc192616931934c2d0c14a61ef29e34c2bec2e9616ea9a34c392c19d61ff89c34c7c846a812869852a82b6418ea3fa98fcd8316c1c96174b06dd85bac7b520df891d4c392c3f353da98fc185b8c549135a986a58376a4b530cbb055d8392c1a9616db06ed836b416d936a98fd4824c42d013aa99204836ea55530cbb1c0487aea455308b5066a85fa259530be9066e4d2a676e217849254c9ca4116938a986c685f02515316fb1854c7d2c3d7520a98ba585aea7e5317fd0fd44bca61bf20a210ffc49ca62daa0e449d94c22d4154a0d049994c7aec170523298600822d410860b0313e485b1c3d8e0a870f438321c14ae0a47057382e5c10ae1f8106e185a8c15460ca30f2f83224570217c10bb287b4415aa1efd0f6e49f2618021f2904548b7243f020c890f2f4b7261552098706c387f1c16be1e5f05a487c242ed12ec985258232c1c960ccb047d821ec672122c986008f20415512cc9852585a0269931f2905d085b1c150e0e469864c20043f0617b905dc82d0c2d023b49843d8ad26199608ca99a4c20043f06168105258232c1c960ccb04e5833ac10f60ae105a187b643ff126498f848322469012a4984f182d0a64930a890fc04892615521f29045482d242e1217689c24c5b1c3e5128499db882baa60930aa906b9828a41912170904d285da42fca0a990fc5859ca7b130e4b047d4b62619921fbd0f94496263cba39898fe882bc25313165d18c4c21c419e1218984008366418ea1f9b062d8392c2e960a4b0b7585fe459130a610bb085a024913270906fc833ac2dd60e4b0ba5836ec15f633909384c20047212339106dd821ec1c960ccb06758232c4c1139098400823ec15f60e4b0ba58292c2dd626098b40839042ff12a09842187b4c1b860c131604c295c150e17569204c392c19753809872587d2c1b7616fb19c84ffc61a7209391bf8c370c1af21f809df8c296c1c661f4b0b7d48fc63f021ed10bb44b7c62cc21f610b40497c62df639f1863a87d2c14b531f18bb485ec44aa13ef184218370c71623af09378c2a1c1a8d3af18554822d410860dc318388395c12ae0db10f438361c16e20d670fe382f443f0a215093b8c23ec1c653b7186a587faa56e3084306a382d1c2e8e0a870f438361c14ae0a4706d3834142ec6387106e14d9c6155208b506a382d1c150e1e8705e38599c2ed216d504224e1c615460a890be04c1c618020843051c838e46f631f8106e18eec63f0e084705ab4cec618020aa90f6982c0c140a1ea704d38369c150e1e8706c38321c1c8e0bc704b38291c1c4e1747054b88cc43f020db118584e2c61a8e0a87052b4c2c616e20cf11e1882f443fa2176904ae835242e3a0ba09198c3004155208b50f6982c0c13a23ae105b882bc4178208710bd8825742ed21f6d0b6a85fa2446316d506a24f0c6155208b505b887f1417a20b350bb44c0c62e8e0af09018c5d2c19b53fd185a18bf461c960dba9be8c20042d020ce115e8c292c1c9609ca91e8ce94475a13dd1860082aa414ae095705ab82a1c1b0e084706a385b1c3f8e1f871fa84eb4618020aa90f538369c174e0a8706c385e1c190e0bc70ba38371c7ea31f810f94822a43d8235509da8c7a9c12092b51854387a9a66a30985071987fac5aa30d4b067d4d5462e1234e092a8c2aa4116a0bc704b3885462ed20b3505e24b94614ae3651854385b1a4ca30a8704b34e9463d4e39411928c2a1c178d22518554829e41b62090505b88e24417a20a5704ab82a1c1b0e16c70fe38ee463e522b9186a485da2672329e10fc148e461ca60b429ec8c30041a8e1747184082a1c1b0e0c87052b8271c1b4e38910f94822a4120a0dc10f5087e02792320910fc14b2463d4e0a049a48c264c3fa5249186bc8370a712308430ff185f8c1b8520918716828b42e1a3711852682d0a4e23080106dd821ec1c960ccb0bf587d6c12f608fb0465838b41c661681066082c342e1a17410f428264a542308010fc1838b4145a2011063185a042e1a0b429408c29746d01301184d68387240231f8305258232c1c960ccb0fad823ec10f60a2d0519838cc18c60e2305a14e78611f60a3294f0c28cc1c660e53044982d0a5dc30a7904824db861a8e26e185438321a75c30aa904e885f0416e217090bd885da269c317690b8c82dc271c30ca904b9829f42cfa0d829fb0c20043f0617110f888b404124a3d211dd085a0414960b4b04658392c2e960ccb05b5833ac3eb608fb0fd5821ec56422f210fce8378c14660e3318308388c3d7a0e2c9830c7e0c16860a6305fc85fe4122a08389dd0c20043f0617110f888b4047a421681052582d2c11960e4b0ba58332c3cb61f5b047d87eac10f62b210fce8378c14660e3319a08324c5e420b430631832346a812f218654825cc15e616f30fd44ac86195217bf066f87ea27a4308010fc1837d417ea175f071f8d0046a820e4b0fad4b8861802382104548271c1b8e0d870bc385d1c142e0af104e085ab270430c010f6082f0440430af1196085ab25f830aa90578833c42fa209b10bb44cf0618022ec10f948271c1b8e0d870bc385d1c142e0cf10b5082ab25d830c0105508268475830cf105568cb062e8e22c186c38305a79830c8704c382a1c1b0e0d470b6387f1c41831f29045482aa415e20cf106f485c642ed133418bce87a4c1c653d418f2e85a342d5935418fce8378c18593941860082aa41b4e0ba706c385e1c2e8e0dc70f94822a415420d4905b8837a42ed134418502891061b8e178705d34a10618020c870fd38259c3f021f0505bc836c417892b8186e88322447032d8104544f606149a0a2c96c0c210c2d8e1ec7054387a1c14ae0a4706e185e342f813681860082aa419e20af105d887ec479030dd10be88d2063f0224818bb48261c1b0e1fc69840c210c1a8e174705438361c14ae0da70682828142ec61fe306e14b40610020ca90fb7833bc1bde16810fd482d2c5c03174b0fd54d8061086176506b28328c1b4a0dc3047385e1c1aad34018400832a414960bab0b4085cfc3f51) (ReplayFast.packedGroup 6 0x2194929ac36742f3a1f71067887f442dbe2f18971ac392c2d5536359ec482eaa4c6b240905c14e8d67b2a2a3585c185e0c100621949e1ac7e0c10ea3b690619828cc3f5617c30ba585eec16852fd585e885da26fab0c210b4049f5618020d470ba382a1c1b0e0c8706d3881526bab084318388370c1a0a2b51052b48756197608fb06c185fb4186526d58fc1825cc18660d53072987bcc432a0b43126ac7f0c121538d584b9827ac183617fb058287bcc16a60cc493aac2d4c3de53b5586d68392c2db533558fc1832ec15760e4b06a5836ec1bb60b43044982db242ab0c010702828e43f020c870b4382a1c3d0e0d4706b382dc468ab1f8505e2491561a0a09050b3c8c1c260ab0891049f481566dd21f809fcac7e0416720dc29bcac22443d1d2795845a85c94114a0c1e99cac22442e2216ce9ecac25cc19761ebb072587d2c2ff616fb1fc248656195209730bbe87df473712695865487e0c1b061f7d0fd482eac2f560e4b06a5829ec11f61fdb061985f0c10da0be30bd182872762b1f8305f185e8c6a2a0a1d13a285eaa6a2b1f830bd182e8c7bca178b041d87d2c110d2e158fc185f6c1b763285050e4a85610021f8304b98360c3ffa1fed0f7982a4c18660cfb06a58256c1bb61e6d05b68208c57cb174104464cf963d0e166691f2c223412d93de5865487df410da1fa9048c8287253cb1f83057187b8c16860dbb05dd85eec1c960d4b0ba5832ec11f61fdb04038c3941aa609d316324c39612e60c33054987bcc3ffa0d83043682e0c179a0a1c91b2c391414ea17c496b2c25cc1b0608030bf682db413b60ddb05ed8392c1a961f4b05d585fec2cf60b07174287bca58cb1f8304b987b8c16860dbb0bdd8392c2e9609db040387bcc2efa17830be688e961b0617ed0f364b6961952097305d585fec3de6177d06c18200c2fda1fa90f3682ba417b6090b0fa582c1a794b0ba30bc54b2961bfa0d829a52c3784140209e09c52c200419521f8304b982eac12d617db06dd85fec6f8a0c33067d8352c2cd6095b06ed8b0943de6177d06c185e0c2eda08030be68208c3f52175504f48230411192c25865487ff417060d83058e87df43f520c35041e82c626f8b1f8304b985f0c15260b430f7985e8c3ffa0b1c9ae2c31842d0125c58fc1825cc1ca60d5304e982d0c3de608230bbe85db2758b080104b98272c1c5609db04b887b841c423b4506c185df418da1ef3070e87fec4e8b0d4b0fed4ed1619521f8304b98200c2fda1fa90fd5831ac2e960ccb0bdd8281c16861ef3041185df43cd93a458654825cc6f0a1ffd040187ea417560c6b07258332c11f60a071fc2c30cc5f0b0a930f794de161b06166d0636830cc1a3a2df9047d4f6162ff60807072585d2c1c560b4b199c825c2430b0b5504c24fa16186a178a9742c32a43f523ff90baa8fc12550b29050fc14ca162f460b429142c2004149616db0bed85a04135a30849442c5d243e5130858710837f41c393f058fc18274c12161fc305f14ec1610020ca9059885cc453b13d0584b98354c183a1ef3047e8360a520b091d061985e8c2f860b429702c38ac3ce136058fc1825cc14660e3307298354c55713c058554822d410b20de904544e016195217831802c33a4185120058be287e7a7ff30ca904b982eac2ff63bf9994c87ea257f309bd1bdc4cfe63da61fe70bab8a8e25bf30e4b0bed4d7e6151a16ac92fcc300415521fe7050b82a1c2f0e0c8705e38371c77221f80957cc292c169608cb072585d2c199608fb0403821ec7cd130f984008292c2ff616811f348208445713b798bfe82ff4737133798b56822a47af30a1716bcc5e1c1b8d35799bb482d2a4af334b905c14e5e63f060973058a8f1641c960ceb0fcd823ec3ff217f90719828cc12460a630b4985a1416860c750bdd8362c64713fb98ff389b843f0137b986fe82e0a4f730c010ff38305c150e0d87064382f1c2e8e2fc10fc04e6e63f521ef306358332c140d3eb99644820025d731fa91b5ccb8042f7526b984a982d4c55730b430f8987bca45731e710f7d8332c165534b98654825cc175617fb185cc8d643f5120b98400821841ac216809b9ccae443f012739854385c5a76731717159ccc9445e3133398400825843f421680969cc2aa4116a087d0f968f8e462731799042c85da27c730c010f94822a4134232489d1cc362c18e92a39860985ab26473174b040387bca7873098b0f794b0e63d0e1ec69a1cc599c3d0e09a69c1cc5e8c1746173c981cc32ec1c960dbb1ed489b626fb30da7048249f66678229e89decc32ec3d760e4b0fa5836ec2ff616fb1f344976610520a1905c14a7663f5208510b40487667dd208b49f6cc30041a2208110fc049b663f0616bb0f5d85d2c3e9616eb0b7d8bd6269b31f83049582cac2e960ccb0b7587bec5eb317f90ffc838cc14660a6319acc248c16852359860187bca7ab30b2b1d2c4b56610020ca906dd85eec10f60e4b0ba58332c1c561fab04658e96612e20d710628839446d513c59840087e0c14960dbb0bfd8f9a415f6174b0b7587fe42ff216d90f6c85a0467331fb905a148e6619761ebb072587d2c1b7617fb0b7d8f6a47cd121998fd48302418512e999b28822a26d3309bd061449a663f023a9985d88aa66119a169c994cc23f43de522998424826f410512c99865482aa41c621fb10f6285da43faa1f690fd44bc6615523e19045a49c66155208b51b0c82ec4119a169d044b8325c150e1e8706a385f1c6d023e198fcc831642ed13619860082aa4116a27e91b4087e6418b222c90bb482f1c3f8e0a8706c385c5c130e16ed0f4687e024fd30c0106a382d1c150e1e87064387c5c3f021e8d06e885bb253d30c011e608b8843f013ee984a282dd4148936e9851c834124dd30e4d05164eba640620a2c9574c2a94116932e9855285fba45d30e3305198324c2d2624e98fc1825cc12a60b531074c2d0c3de617bb1bb4c5d2c100d27698bbe85e0a76d30ca90f4c826643f51236985d587eac18d60e4b0ba58332c11f617bb05038f9a63f06)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f2384b9836ec2f760e4b0ba5823ec100e232385198f48e1aa61ef29691c20043ff20df905108a48e11c216809891cfae43ff2397906ec87d526c473eb90ffc4988e1002097306718a79469863da90b718278c1b7617bb072585d2c2fd61e5b04ed823ec1bd6080718e18dbb41aa609d30f7985df443aa23a515f282db2638709730f49830cc2ea60d530b8287bcc2efa0b5506c182e1411a23b449a61c22d43f060973188185d4c1aa60e5304e98a8d42d7a270305e18208c3f8629ed07258276c474a177d0f798201c2e9617bb18568ec0c6486169515fc820ba648709bf1e214890e111208a89e21c22d41ade1fff05ff8293c1bfe0a3f062f82a9457f223829bc1c300415520bf10bf885ca417ed238384fb8860c120a1ea7054382f1c5e3223d104174860e10860a790b3c8370c12ae0d870fe38bc647ba2082e9e41c210c2d8e0dc7054385e1c14ae0ba706e1859e412092f03863c824126e070a5504c249c0e7a061f829d81ce40c2dde1f1115fc8353a7a070b4305f1836ec1c960a7a9c81cafe46729290384de82e0a6207280306c18200c62d92e03842187a9c2f4e0a8704238295c1c2e0dc304c6832b2680708910f574900e1a0a343904224a00e3f0609730bbe89cf46dda26fd1d1a87bcc2e0617fb0ffd8281c417a0e4b06a58332c11f61fdb0635830cc2f8632851ef249bf63ffa0b83134a85af43fd20c35105e838c419622dbd072585c1c2f160a9f1dbe8c5726efb1fd704238309a76fb279511be826f46729237d860082aa410860d6f1a3e82034181a167705478237c127e08bf065687f9c182e0a8706c382f1c2e8e3fbc9a3ec27dc149e27bc9c3ec5d1c6d9a0d870b3c8df627f7b176917decbc6417a20b7093dec22d43ffe0bff1aee87c547b7b0bb305af4b6f63f060a7b047d830cc2f86086d1d8a486f618020aa905e885da4178e17c70fe382a1c3d0e0d870f538359c130e1f81053c8d1541c0920bd9aa68de1411f60e4b1c5249cf612e61e930619823ec4d1a0e4b0b8185fec4d2a1ef3061a820043f061e930619823ec19f60afb07258352c2e960a4b05d5825ac13d617db0b8387fac3cf62c250bc5832c411620ba30b8285a0417c61f510611836126bbb0aa906428af347f9a36ed06ff828fc79ba2f190ffe82dc44d2a0bd1116ec7fa42ed13cdd84b98e8d456ba0e4b0bfd87bcc2efa2a151c5287e4416e20dff051f8bc6256bb1f83053d823ec186617c3054982d0c2f463a2d10b64c57668da3a1c90aec200419521f8304b98354c1ca609d31d4e832ec15761ebb07258352c3e960a4b05d5825ac1b7617fb06ed8241c1a5616fb05a187bcc4b8a177d05288ec1412a22df50b40825c43f523b45065a8308416313a9d8fc1825cc7a3a0b43041187f0c53da0e4b07158276c11f6344d0bbe87df4432a1ef30b98879c47b0a0a511d624f4761b760bbb0bdd8392c1a96174b06b587f6c3f56080714968ae347f193a1d8fc1825cc615a0dbb0bdd8392c2e961e5b04ed832ec100e177f1b768354c1ca609d30f7985df41b0623a510ea8ed1410460b6d0ba88223253db09730bfd8b6943de6177d16b24dbb61b760bbb0bdd8392c1a96174b047d895b41ad61fdb0f8387eac100e0c330654825cc15261ef30ffe8b0941b061f7d1ef287ea4186a382c92b6ce2b417061ffd1d1a4c5b61bfa269490b6c32a412e60d83134a8d53410da0e19050e8ec543fb638f50f794d1b63f0609730f4c87ad4176a3b6905d585eac3f560c6b07258352c2e960ccb047d8381c3e0e17bb05038f6a43dde26d505498224c13a61ef305a187ff4794932ad9fe689622455b1f8304b98314c1aa60e531a664e2b61976232d0bc14c2b67b52081e9056c300410863d410b5682ab41b861e8d0b6687e02465b1f8304b9825ec11f60c330be18f0b2525b0ca90b988f4143f513e2d84218370c6baa3ecd052b4e8b62e062ca49516c7b8c15c60b429116c7a1c3e2d3c2d86058264a585b3da91da4882e2485b1ffd14164e0b63fba178a9416c2e0c2f0608031ffc4ff362e8e36cd13ea8361c1af237d895e6c210c178e1fc71bfa82a1c1b0e1ea704ab83414120a0e3912484fb36150e0a791da84db3610860d470ba382a1c1b0e0a5706d38c2341b8534cd8f7982d0c3fe60bc317a6829e42cf235d497a6c22d41ae609050f5382a1c12ce0bd70fe285cd42fe5354d8fc1825cc186626950be1821b416862a8505d187f6c10760d4b0fa587fec110e3e850f794d1363f0621d50619879b41ca6082305a14fe3612e60d830bbe87bcc1aa62c2495c6c38ac13b60cbb0f3882544748a0e5304e98ed12531b08fb072588a12431b0afd04454fa3616fa09fd06c14da362efa2ca49346c2e0c3ffa080316864ca366c0a17fb05038392c19960cbb06358eda46f71308d871c83412411b173b065d88c325e1b0cfb0b7d8352c3e961f3b0f5d88c3619fa0d829e86c5c8416312d0d847d8d9d41c963ff89c86c5fa43d8e310d8f438389a421b1fa9040182e0a5c1b1789058c4d83616a608350b624e83615521fd105e8825fc2dbe17689606c7dfc3dbe1e7f05df8a0365e3225889806c797415e1200d86548ede412e52ff5978c8a0426feb0c0105e387f1c150e0d870f538261c40a92df58fc187c4c49aa0e329cfac25cc11f6367510fac392c2efa17fb0f794dbd676d20b82937ac224c76693af584b98289410ea0b8304c587d4c3de6177b1c7ac352c3ff528f5840087e0c19760abb0b5d8392c1a96174b0b6d836ec2f960ddb066d836b4168608930f71834341ada0e2d0620833426ceb08fb0b7d8392c3e960bab0f5d8eda42f052c75983a82e0c2f061f7d0bbe8ced260eb1f83065d87aec1c961f4b06dd85bec6d6a0b4299dac32a43f0609731a5c8392c11f636b505a185eec2e961fab04038c2e26d6b1ee3044987f4a756b1f7d1a5c4aad62efa0a930bc18a2a43fa52cb58554822d41ae608710b2e82bc42eea0845042a822126e6b0bbf04388267a766b1ee307194acd610ea3b691b1a828ca7a6b0b830bc18d4d617fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb210b40492ee17421f809c5dcbca4100128bb840087e0c48760a810f2c835642e6e17f705d7829bc1a0209431db482eac1c960bcb0bf58796c13b60cbb047d8261418660cd106a98865416da176d0bf68bb6c3d05243b84008d76c10ee1f0f0b9f82afc16021f011a008392c13b608fb1019830cc1aa621949aedc5ffc73b525db872582eaa73b70c3f18ed4a76e161a168098edcbd6c2d0609ff1b6d4bb6e2f9a088c9b6dce36c1c660cfb06a58376c4ba63a5a9e6dc2d0c3cc609630f9e4936e11921f809c6dce96c10020ca90f48826446ab52f5b96ad832a43f060973053e859f412fa261b0f414b56e3dee3a5a9aadc7e0c4ba609db05ed8d8cc1c961f4b0fe18c3ac160e090a9d2dc313c19521fa905d587eac18d62793072585d2c199608fb070385eec140e26d49bcdca8b43f05279b850882f843f012b9b8fe48ce6e2f06239b9054826aa7b370ca9118d826a41b520ba90fbe825bc7535219b8b70830a27d370e110bf087e026d370a09045949a6e18921fc89d4dcd46c5da63c9b06718aaa279371f8317698e0ac63663b2b15548208c3f8609e30baa8a2ca6e3717691bbe85fca76370c01048887f843f01231b928d85d7c2e7e351b9cb58afe24a370ca90fc1825cc58360a7d04be82ebc71c2261b955482aec63660d4b04118376c3cd92c1b84b7830fc19521f8304b98b3ac70562ed3065d82aec63662aa91d958392c1a960c43041187f0c19c609e305b985df41756096b06ed8a2cc7b2a1fa90f36832d4768a081d17064b3ae10020ca90b488264476d62bf89875c25cc2fb617fb0f798354c3ffa0d1c9db5c7e0c63663b2b062185df466a92d6b845a8c2b4192a1e5e9cb5c2aec76560d4b0bbe8376c40652e6b93e98f6a477e1266b8600822d4108617250682824142cf20a791fca491ae19762b2b069e4a1ae195a0d8d0fc0481ae178e17689fd5c300416220c110fc049eae195209731715829f42efa17ff11554b6ae180216c706e38f20c150e178704c68321c174e0a17065683414159a0b390fc048aae187e3b2b0f5f8fb2a69570c8704c382a1c1b0e16c70fe38b6245e570aa9189c822d24e570a5106b84ecae6a5609729595c392c1275332b8b6c827643ea93d2b860a8295418e9352b865d87aec1c961f4b0bfd85bec7c653e2b8f5e8dee25c5737cb0bff825bc3d7e1ef7061f8313c13fe382a9615c5c443fdd342b85dc826e41469382b90158c6cc5da5302b9cb982db240571ee31fe5caaa45da52fcb9770891526f97096f12198338c41e626cb0f5f8e72c116a082f12e5c5a54103d39cb84f185ffc636638e11f65c30fc3dee0c4f176949b2e2ffe32ca9d65c2b646e052acb905c825c265972ccb165248b2e58720ae69e65c361c2e8d2ccb8400832a43f060973065d82aec2d761ebb04dd8392c1a96174b0fa58332c1756096b061d824ec1b760bfb0bfd85f2c1bb6090706e5834ac2df6165b12e9880cc186627d318d985d4c1aa60e5305e18278c10461e6d0bb687ab4103a17ed05f687e443de62df5062a832d42eaa095505aa88a2c1202388b0fd485af416320d5d071e829243f65228b84008334442ba09710b8087b82711708010654824043f520b190524820bc116a2a0b0f47825dc3d5e093f056f87efc133e0d1f0b778597c1abe17250b888296418f20c3919d84a82e3e223bf3160582ffc4be52c0b86008210c101a0c0d057787a7c12be0cad1d698dfce1c2e08470bd34efce1802084305ac87d64145e0e2f13ca8900a4be71fff06ff828fc116a09f715798283c121e37830f928f20a55e708b5062f82a7c103e0b5f0b9288ab475a60a5906d88eb4241e708010fc1826d452e60e01048082c042ffe29b30f868278c3f860c3f14594e5ce6b520cfa94b9cb8cc1a9617cb0ff58376c3ff6090712e9880cc2ffe0ca90fc1825cc536608230fe18308c2eda1e6d048587ab4594a1ebb0fa585bec18660d530f7985e541b5209850b388334253672ca518d9c7e0c19761ebb072587d2c1b7616fb16194aace12e608fb067d8392c1a9617fb04838242c3de528b39399879b41bb60d4b055d8e3846985273384b987ab443aa2623072582aec3d7617fb06a587d2c120e16fb04858f8ce7a460c329719c2aec594936338fc18276c1bb60e4b06a5836ec19f62c3385a18394c18652433871985bec3e961ebb1652480ce10021f8306fa85fd43cd927d38654825cc132a0d95063a48f4e10021e6d0ba082db26ba70bd70bf94974e10020ca90b488264416d921d38bdc836e414692ed396518cb4c12de26229d69c22d42e4a2f029969ca04c4f2634d304b78a64a69a70973055a825bc5d922fe319c88245411f60cfb07258352c12d617db0bfd85c1c18f60dfb14a98da343de529538400832a43f06097305b98354c3ffa178b06c187df43e661fa9195185a041b660c3d0fee82d0c16323de50f8682f643e45279385d58804c67252b939ee88e2426727097305d5831ac1c960ccb047d8281c46452993865487e0c5d922fe319c8823ec1c960bab04b587dac2fb617071e8982d0c1ca620930fd487df4594920938fc18200c1b06177d1251830d46546178b0f31892227a270ca90fc18310c68261fa904018360c2efa24a306a9830d46546178b124482ecc187a0879065882c6268271f7d06c187ff46fc5281386dd8fc8c40270e4b054989dc25fc73de31bf1cda34494527e384008308414420ac50f72828d27bc70801065487e0c12e60b7306a987ff47e460a3306c1823ec19f60afb0b7d87df41c960d4b0ba587d2c1756096b0bed85c1c2d961e9b063d837ec1b960a9b052d87ea4186a178b195185a047cc60893043682d0c2cc60a1c9f31cafe410021f8312318330417660db305a187f642e2a26a3063a4918e77460c7506d987e0c16861f0d0f9189a8c3f4a25a29dd1c7e0c1b660b430f8687c8c3e6617a512d1c7af4187a1fdd058c828742e620c6d04f082b024d471f330faa85f643e4532a38400822c47a1a0b1c9651c2e0c3ffa2a349251c25cc7e461ef319c88f6242ff5) (ReplayFast.packedGroup 6 0x9730bc18d9d42d760e3305198d8142e96098b05458294c2dd60b4304918e2ec169a0e3c9057c32a412e6099506ca82c3c115e0bdf06d48337c151a362f063a8216c2cb60d4b066587cec13760cfd0bc14d8be116a08430b4c832943fa21f110f2e896241a8e0b470ba382a1c3d0e0d87064382f1c2cce09c7060b8b4e42d5a1f2d06ba82d8c541225cf8bc985a8c1a8929cf912788a3c491e32ce9f67cd6ec10012ecf8fc185bac1ab60cdb12878b48a659f0ca904b985e0c17062f4f06d487dcc4fa60cfd042d8fd3e1a961f3a97a7c32a412e62a4f072585fec529e0b7306058382c7ff20e33068c897c2529f0ca904b987bcc6972098b05c587ba44be20a329527c7e0c401e09729127c20043f06097306fa82fd42ebe0e430fe687d6c11b60cdb07258352c2e960bab06bd85aec15f63b6907198f0b42f05398f8b5e821f47dee1ebf0654825cc591e0a7d0b3e85efc3d06228f981c823845ded2c8f9707859fc491f0c3f0fc18eda4566a0bab0fd58392c2e960ceb0f2d87d6c11f60b4b0bdd8b48c1c66250f849182d0c14c60c6312dd832343f992e0f8b3f830fc781e08e1181c85e0c63ee0b829e07c7e0c12e62ef70bc182e0c6bee0e4b1007c33ac12f608fb0719828cc1816099304c58248c3de6357916914d7de10020a4b0b408798463ef0bfd0bfe896da7def0de30b3f4bbde10020cbb181c8392c58ed2af784b982ff42ffa3ff916868392c1c66097b1e164a3de116a08d5054a85ce41ac92f7786008210c1a8e0b47054387a1c190e1fa7052b8599c3f02088506e1820c41172179310ec4b9de10863a7706b9499de142a0b5e9d3bc24cc1a6616dc993bcd8dc178d227795bd8f5e43e592c778f308b32268ef08b50421835cc5aae0825059282c4c3e092fb7865d8c2dc607127b7845a8267c164a0d1e99dbc262c3ea523b7867e8392c2e752db787158bf4469b125b784b98b4347ff20e3307258302c72ae36b784bd8264a4d6f0a5d0fe8823c2556f0a1111984cade3eb60cdb1e5bc392c2e963ff90b5d85e0a716f0e4b067585fe2616f0e4b0525882e27e6f0c5d0b564bcde155208b506b9821542d3e0e1f119bc8764164a2e36969bc22d447ae26370fba835d4153e0c5f06a28b8de5aae363785438299a4c6f08b50bbf82a7c15fe0c5f0b3f82c9418ba0a8d16ab8af5c150e1e870b6387f9c2d0e17c71f6c8b4e257af0ca706b38955a47af0aa9045a85d3c169e0b2516ab82a1c14ce0d450bba8a35c3f8a0cf9065382a9c2d4e1e8706c385e1c2f8e0d27056388d5a51af0aa906b382d9c2ece1e8706c385e1c2f8e0cc7059388d5e2ed20ac9054c4b55e114e096712abc33e43f8939578fc18248c3e261ff917838392c19d5365786fe87d4a4caf08010fc1825cc181628570f2c829bc3ff21ef31883833aa50af09731dcb85fe419d60e4b0bfd85ffc3de53b978400832a43f060973053187d14462e1ff9067582bac1c960d4b05d587dac13d616db0bed82dec2ff61feb06bd87d4c3de60a43138b8bc8417aa0d19070c821e43e423516938bc32a43efa16e9177d8264a462f1f83049185ffc602d3517870e821b413593917840085a0414960e4b0b558da625c2f080105d585eac3f560e4b06a585d2c2d560b9b05a58d0ac2d021f411b4c4c05e3f0620e904b94ff9e2e9617ba97f3c20a447360b8293f3c7d042d013be7840087e0c11f60cfb057d85bec1c960d4b0ba587d2c149608ab05d587dac1b360c3b049d836ec17f6166b04d585bac3d761ff90bfc8e3843cb231a70f7b8ed9a5ecf0b090b408376467313b6793d385ffc189e2367993385c0c10020ca90fc18ffe43faa0bd5060c8357454ce0c43043c87c84778d2a679e6d87e0a64cf080106548360c1a321fa91a1585a043e820b4104f44819e10020d7104b882d04577527a7865482e0c2f060d190bff8313c7ff12da78f2e87c4411520af114d3cf32c138d31a784b9823cc3d160b8b061a820d42faa0b8319938a29c794f1f83139382d0c12c61fb91b934a29e10020ca90f78827c417920df69b93c26f46f8d2727840087e0c18862d269993c20043d9229271693c21e42e021f21059089f1a524f1f8304b187ee4704d3e2786008f30419e20d470ba382a1c1b0e0bc704e387ca444921f490fc04e09e10020ca91be3827c41be21f3c97e3c7c442d1d37c784a489f1e1aba1f3c9de3c32a4146a0d1906ae87ecc3e792dc78400832a43f061e59181c82d0c1b060dbb05dd85eec10f61f7d07258352c2e960ccb067585a6c3f360d6b0fd58232c2ff20c750fd48ccac2d020d21059082c62668f08010fc1823ec15f60e4b0ba5836ec2dd60b430f2c87fe27c8f0ca90fc18224c1c6608fb067d82bec2df60e4b06a585d2c3e9616db0f4d8376c2dd60a5b06d687fe418ea172306ec835b415d21f549ec3c316c18ea35878f74833f24b0f0ca90fc1825cc168630390f89838cc11f616fb072587d2c17560a5b063a8382c2eaa3f2906c14e21e12e60c5b057d831d414160e329783c7e0c12e60dbb0bfd87bcc4fa62e6b062d8248c2e9616eb0ffc4e41e3f063fd1147d4c41e1c9617fa9083c7e0c12e630391c7088fec1686089307198b9ac11f60cfb057d8392c1a96174b0b6d85fec1bb616eb06d687bcc3ff2177d0b91879b247f7097306dd85eec1c96174b0fcd823ec100e27d317c2838ca5df71ff90f4285bac2e0a174b0ba282bec14653cfb84428391259f708010b9587c6c477538fb868c82e0a51f70ceb0fcd825ec11f61ff9063a838cc2d0a099295bdc3004155208a90f9482a241112174904648d20252f70c0105548295c12ae0b5705438361c108e16c70fe387e1c11521f290ba48232477761768943dc2a345a71307b923582e0a40f70d49063882a625f770c01132482aa24f770e4d0b404eeee2e121f8095ddc34842d0133bb848182a6247770c65053287d041a1135bb8f308a48a4b7708010bfc839041bf131bb842d8296c7d770d4b0fa5835ec2df6099307194aaee2db21680995dc7d6c19761fcd053685e0a6977)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16db06dd8376c2dd60b0506d6835b416da1f7d0fd493d84168617230f869cf8671761680a9f0c7e0c11265ce10bfd87fec100e0c0707258352c2e961f4b06758796c13b608fb050d85eec17d61edb051982d0c160a0dad05318294c9ec225bb10ca88f92b5c30aa905338599c150e1e8705e382d1cd8c17ce19815838cab9c308b504b9835cc2e260a93062287bcc1aea1ed5064585fcc17ae1fd705438211c1a8e16c70613883029ec30aa90ff485da4178e0a8706a3833c41c62087104978254c3faa16c4a1b0c38cc72e60d6caeb0c22d43da60ca50f8885974fcc165618400832a414960bab105c8b6dce2c30d713430825c2c2c30daf15549d182fcc30af105a387a1c2cce0ad70422887643daa0852bd30c2aa42d5a20210ff38305c17a20a8706c382f1c2e8e6c618bb4931863f620cf0ba30cbb4c1b5d54618400832a4585a2acb06b89a1864e5609511b545c1863f5a398f31d08378c9f421eaf054699e829f430a4f1f7b82a34e74167a1852792e828f431f83071f8ac846d720b42a5d0c35bce7435f411f7b54e863e3a0a98b1d0ceefc6bfe7a810546921043d7e61a0bad0c7cd42fe555a1845a85b548b43088928d05e68612e61ef304c985fec1c96097aa8d0c5bf42fd161a18600822d4108648a10b4c8eda417560e4b0675832ec11f60e330b899af042f426ca12fa082d643eb20ca533e05b28618020aa9045a82fc42fe21ff12490832943fa22da6a450c300415524c2105f885fc43fe21f1135905bc8611f60afb072585d2c149616eb0ffc8819c2ff16b21a49085ca43d8e0dc70f4385e1c172e0a17066b85b743cba5521842187b4c3e5a16ad05b18328c18254921845a8210c3eea08f506ba82a541a521ec706e387a1c2f0e166705cb87b5c142e0cdd0b6e82bf43d660ca30f5185e4c2d5a08ed06a25308687820e4b0675832ec11f60e330b899af042f4240212fa05408664ee0d44b010cc9445e5540218600822d410860b590fac8329414b267c18fe889624148a33e505a35af063f0677010ffc98c04124636fea1e0c300410860bab0bfd97d0416b217590fac831bc19520aa9045a825cc194a0a590fe887c444b12414106a382d1c2e8e3671064582a1c3d0e0d870ff487cd43de609670b338271c3f5217550522821142e260d75071987ca42df60b490b8c87d2c165e0bc5052d824bc1baa0c74afa0c7c449e816f419c43949029e8308b5042187b4c194a0a590fe8879744b120d4705a385d1c150e1e8706c38321c178e166704e38305c11ae2d390f9685ab41aea0b6312e78304aa283174d30a0c31743e594141845a835cc194a258926208351c3f266840b320c32a42df62f0d0fa58296c3d767e81063a5490619520c5b045d85aec18ea358706c153106116a0d7306528962462de0d47057e9a106150e35d2a420c32a4116a1f8304b982654172a0b0f045785d7c17be0da90fb98d8bc4fa61f9b042d8c6ec1c960d4b06dd8b9ac14460ca5052c87f4459f60a5f0b4482a545b4d798184b987bcc1952097306c58262c18ea208d3f40c7ba41b055e81860082aa4190e0bc7049387e0440f61768bd40c7af42cfd5a818400832a411d2090906b885a043d6208a0be40c23ec15f60e4b0ba58292c2dd60cdb1eff5120619521f8304b9838cc146609231cab87fe413160d8b0b758360c2e963d86bb80c7e0c19d608fb2380c5fe414c60a32ad80c7e0c76d22b3505d58298c716d630184b982dcc3ee67a010719823ec19f60afb07258352c2e960a4b05d587dac1b360c3b049d836ec17f6166b0b758eda43ff217f912c3832d446cd7a018fc1825cc3e260a0b060582d0c1b760bbb0bdd821ec1c960d4b0ba58332c14d60ceb0fcd82e6c3f5608cb0ffc85fe476d240019933831d27fff097318dd8dbfc132627d30529825ec620e1ef29effcb48c79fe17f89affc25cc3f1e1faf0b9f85bfc2ee628ff0f5e85efa6dff1f8305a18cd1c1b760e3307258dada79ff08010fc182f642e4638690b404a3fe116a084305468d5fc71c23cdf181c82f0c2f420ca5052c87974497e25889abfc22d410861699065287f443e221e5d12c48351c168e1747054387a1c1b0e0c8705e38295c2cce09c7060b85ab43e5a287b05b1835d44b9e0dc29ddfc32a4116a084304b98ecfc14fa167d0fd785cfc2dfe17730f418c0e4451e3cdf0bd085efc17860ca5052c879744b120a8d125fc351c2e8e0a8706c38295c182e0dc30b5682d8c3e593b3f8400822d43f0629cf142f82fd43fea0c8f055785d7c16021f0107218350c1c7e3adf0b4c87a6413320b991a008392c194a1fd10f88879744b1209cb0675823ec1a8e0b470ba382b841c660a870f438361c3ff21713064382f1c2cce09c7060b8336450f60d7506a24eb7e7ebe34df1e6f88b7e55ee0b829e6fc2aec7d761eba9a6fc5e0c6cea0abb07198c37e1a960d7b04c94fd7e1952097305b989e7c2f063675065d826ec1c660a3307258332c141608ab049d82dec17f6165b063a8d17c1a320dfd0fa98375412921fb3059e4d17e1c7a093d067287eca50bf09731bf782dcc3ee6231f18cf89e7e1952097306058382c1c6616fb168687d2c14b61ebb1c7d831d2633f08010fc185e0c6cea0cbb0b5d8c0e41c660a33072585d2c3e260a4b061d824ec1b7616eb05a18357414c608630631896ec2d020c21059e48c7e10021f830f4c8acd476d22d0d05d585eac3f560e3307258352c2e961f130675834ec16960a3b0bdd82d0c1aba0a6304318318c167a25bb1bea85fe26fdf097310578dbbc13322b351db482eac18d60e4b066585cec19760a07067e87bcc5ddf098b0f414dbbe19521f8304b98c9bc1c960ceb0fcd85cec1976097b047d85e0c17060e330519833f41326098b0f748310c12461ef3063a837e43ff61f4506a585dec6cad316f845a8329414b21fd10f2e8962474df09ed1537c88b4168d326f8654825cc16b60c3b049d836ec2ff60d5d0f798c6bc529e0b83055d87aec13760d4b0fa58332c3e7616fb0b2d833f414661ee91d1c4c6be3f06) (ReplayFast.packedGroup 6 0xa5d06a385d1c79820a8706c382f1c112e09c70bb487ca47c72171904ce5fd2618020aa91c48821f414ae095705ab82a1c1b0e08470b6387f1c3f0e2f2b31a4c5da43e5208a906a48c922da936e91040053526108646493ca48eca4e0a20904bca4c7a9c1b4e0a8706c382f1c2e8e2ff4b0a4c5ff42f12307abf24cb7c410015e498b5e82e0adc9308010414838b42e4229dab324c8ea418e94649852b8255cb4930a8706c38351c3f8e2ff4a924c797484916249870182af284930c01045a82a9411223891052b8255c16ae0a8706c38211c1a8e1fc70fc38bc64c0930af117e09c622ff13177f1fe582bfadf130cf13dc487ec4153e0aff1dec9b222f7130c01045a8329415e20cf104e8826c43f01438984228876418aa17133d84838caeb131e5d0f9687f9c182e0a8706c382f1c2e8e280cb8c4c37443f015189854682dfac3134c890554506263fa217930b7657a261ade09bf0527827dcd91243090546879744f720dd1101052a26180208431d948241485130e39051c8dfc2b9130bfd0f795b2265da6177ea644c7f9c182e0a8706c382f1c2e8e1769178c93182911343090f2e87f9c182e0a8706c382f1c2e8e2f190578837444f716709978c89ada8e130bd90b405ec262df63be71cf85ac262e0e6db0a584cef9ccc81730986d6825b2a6130a8b051958c262cba5c70a184c79746bf17d09858a8207aba131e5d054687f442d5a2021159c87f9a8a130c01045a8210c154a3b293884c241412f21e791fca5042616ea1764bf04c25cc3de617fb04038392c2e9608fb0bdd8f6a4ee020e331cab8c05ae4130bc90472831d2c4130d9310c65082615520bc7049382a642ed14c098554822d4178e1ee70bb4824d43fc958098fc1830cc1b460e32b804c25cc2f060b83047e8f0e2ffe31ee91d1c8ffe2dfe317c3061953fc62ffa2902bbf8c7c44afe3339506a759fc612e60e0b0f798300c52056bf1a4788fbdc87e173f1842e825c2a7e30ca905418c01287e359f13a785f7c6181634b8aef8c32a412e20d713c6885ba4673565f1840c824c4d0a217c8acf8c5ffc3dee096f3f78859faa3e30983063a8382c19f97ef18fce836f4c9e20c4f061f87afccde30ca904b98de6c1b7617bb39d88392c2e960cbb0fd58201cb9e317830bfe82ff477f174f1840f953c62e22082eb278c5cfc2f7e38e11d548de6ad1e31f7d0bc1523c63d32099906cc905c4eae26f71161585f3adee30ca92db887dbc1bde0ab706078bae4a2e15b71b9b894dc42e220df6b9b8c5c441a6d5371b2b885eec2e961fab0b8887d3c1b9e3b68bab8c30bc2e220e4eb2b8c2004a2e233951bcd82c043e023f610667545c62dde0cef1bcd505c613c616e306f1831fc3cee16af0b4791e82cce33e9b0600519c610e226b6bd38c2a1c190e7c70b538c20a4700a0a190fd4549c63fa20d44b138c26f418926250be38c9e6c18015c718ba682ab2d8e30c010554822d41b2217910b5b836dc3d6e08a5061c823544805507185eb85f5c3fae0a8706c38211c2d8e098706138300415521f290454832243e123738b9d8c36ec2f760e4b0ba5832ec3f5636f4b6d8c7e0c1b463ca4bad8c7e0c2f860c2304c2516c61512088912fc566c62fd61feb07258352c157641b0b0d8c5a4c121541b185c185ff49d615eb186aa839443d094eb185c185e0c17fa3ff8b358c200419521f830440832043de209f105a187f245c6a0dbabe58cce543e2216eeb658c7e0c2ff61ffb04038392c1a96174b047d834ec2f760e3305198324c16867f3184318318c16796f318b49886129e637b31067882bc42f620db111645ecc61a8e174705438361c190e0a5706d3899aa86632bcd1fe68bc646d016d31a4988233c179e0d4f04e782d3c3d9e33951fe68a04292631f11040f82bfc18be0a9f06ff828fc2efe387d14085d8c670721f82ab18c394c1a9a0a1ca318c2004195208b504b9827dc147e167f043e820bc1c2a0b1505af8207cbba20e4b056585aac2e760cbb0bc182e0ce8a2098b0bfe880343de62195067482244154a08070be485d2c10920b4b0b4082104fda22af712748321495a20c5eaee8c25cc16b60c3b049d836ec2ff60d5d1b0287bcc17fa4350a4e8d3b446ce971d184b982dcc152639f507195fb463f060e23049182b029da308fb0b7d8392c3e961ebb05c182ff42ffa3ff8a568ceb4c1c6a2b51142058b46c1a217831b3a832ec2d760a33072585d2c1b760cdb35a85e34610020ca90428823a42d0209210be458346aaa20b83065d85aec3d760e4b0ba587d2c1b760cdb0b7d828ccd6a326e9150852d46792227bb051654d4618c60863071e50d4612e60a8b0529838f41a7a084905a6555463f06097305fe85ff4656e2d0d0516838b41c660a3306318388c18166290b728c22d43fa20a5916d3559462ff6294eb328c5aac700a200cbd28ccadc147a0a2cb528c25cc2ff638d5041a87bcac4a3082917f385aac135617fd05fe8f2dae8a30ca904b985ba42cda7e90bc28c25cc16e6279eb428c35042d0148518f5d895e2e0a30d3904bc8370ac0a30a8d1f9b5014610020ca916ac94e447cd217fb04038281c1c96174b0665838ac16960c6b1d2c54e4610020ca9047d87bec1c960ccb052582eac7ab155918fc1825cc1c660a3305298318c3de60a2d06058336c41521782bf48c302c19f95e918ba594902dd230b611ae253a463f0609730719828cc4dea0a9331488294c18c61ef318838caeac5231f8304b982d0c602e0dbb04c5898d2e92308010654823ec3df60e4b06658292c17560b2b38b0542462df27060b048c8b2c1ac9409184b98bedccac22db707259bc841ae277010719828cc11260a930b368c05c13160d82b188c233417623ac0be88ccb0419e15d11844982a4c64d14d118fbe88032ea2308010fc1823ec15f60e4b0ba58292c1b7616eb066d8fb3c2ff27c8105a187ee412c6168105868d502cc230dcd2eb087e4410020ca9045a87e0c194a1f110b2e82f44b5c253e10719823ec19f60afb07258352c2e960a4b05d5827ac1836)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadd0b6e82df4151a0d8d06c19fe2413fa5e80a482c210cc8d20a8d21848797444ee0b63056688ca29c0b0ceb0b75958161c96174b06dd85fec15f63e68b502c22d413ee0b5f0f2f826fc17fe16b3055985a2414b258050b6382a1ccc725af93d4056016bc727a80b402c37fc149e267706b7828fc137e082f0fff83004116a0b03393c827dc3cbe0a9f05ff82acc11aa46790b5985a24e1f21ebd0b3f934e4b5f25e39179582f1c3f8e77a905438361c3e920e2906238365c3f2e09870f4b87e0416ba0d8d0b9c833742f8208310f7e56be618020aa9042185b1c1b8e0a870bc38321c178e0a57050b8fb642ed20dc305a4930242ec608e3047c8a1aae1f30aa90421835cc19925b79059485b1c150e0bc70bcb8295c17ae6639391c56de6180208b5042182bd45e560bc70be387f1c104e0a870f438361c2f0e16c705338279c130e0957063385ca41b860a730bf287f9412ca0ca10bbc87e04110a16c10422519e6155208b506b9824d41a6a371ab93cc27dc18020aa9045a8210c8b721e5f054f82ffc11aa168928dc85da45e560b492e1c82ca4150e1ec7064385a5c14ae1e87057382e5c2eca0b650f9c85ce41bca0dc3331c87e043ec60a7305ae87af415ba167f057e8fb64ff120c711a64516e63cbe0bff045a82a7c11aa1689275c546e6178e0a87067382d9417ca77a93d4053ae6180208b504219a2e412ea2f2b05e385f1c3f8e0a870f438361c19ce09e704c38255c2eca1f390b9c8370c3f021f49047c87f92d1730aa9279c82d242ed20bc70f5e82a1c2cfe16c72f1c53ce618020843059485b1c3d8e0a870f438321c14ae4c09057385d943e72173906e1823e43f014d398600998e4150e16c70673978e45e561fc73bd48361c3e920be504c38a3dc3f015e39855482ca411520b4912408fb62cc73084306b98295c17ae0dc3063985fcae4734c090bb48370c2fe608e33124570e62d8e0ce7059482f9416c9543985338599c150e1e8705e382d1cce1148398b68827a2e0731f8304c982d0c5fa2097abfecc22d41b7e0d1f05df89edc133e093f052e821c414b226b71f139e9c41a8d53d985bf98f66193e518927a05f766151a5f40aeecc99441a8d6dd98654825cc60722db72b4c87b24cdb20d830f74823f43efa77193f04828cc1b160a53063a8e41c10b63f4f224059b662e060bfd04008300415521f8304b99f8242eaa630104d19dc041c960a4b0f65820ac1756091b044d8366c2ff63c590f5e837741bfa0bdd0bee9e66414660e3306298298c12a6171305498202c2ff20aeb0b758352c2e96166b0f8d8316c710e09d5051a87d943dca16a52d408799413d20cd904ec87e442d021fc10450838c4d4b25c5905c0835a416d2084f04c7942441c1d6a59860082aa4116a09810bc8826dc466e1eb6ae2cc3004b0b217810657821bc3cde09af31d0838bab0b30c01045a8210c5e6e6b9925f482034141a0d3f049f82cfc3d3e091f062e82c945aae27390b765ae66155208b506b9835f43f7e1f7f04bf85e7c3e3e0a8d062e82c945aae273904f65e66619f60afb0b7d8352c2e961f4b0b3585bac14b61ff90bfc825ccde321ef2ab4cc25ccd432174b05a582aac11d616eb051d82cec2f761ff90bfc96c641c6608fb067d85bec1c960d4b0fa582eac1b3617fb0b358296cee320d83278c82dccde331755200053c66b9120972bb8cc32a42e061ee9047e87df496115b19840087e0c12460b430f319dc0414c60db90fdc85ee41c960a330b4085b6c2ff63c59067d82d0419821f4106a5859ac1bb60d7b270c85c0c794d4e1984b98360c13d217550f798264c3ffa7308b50cc28ac3cd6179b062d82bec100e0a3307198314c81d21713300c8392c137a0bf705678253c119e0bcf059b92fa2c0331f8304b9833acee021ff9049196fa416e60d8b04c58b71c7ffd5be984b99e8043de54be9840087e0c12e60a4b0f658246c11360dbb1b029a3a41b0609fd04c587bccf40209dd0f5e826f41bba0bdd0bee8282c1526080b1c438268c14c6095304ea828d42ff21f650f7282bac2d4a0d4b2d4087c6c13d21e650fc882d0419b216810fe0822841c622d36b474c32a4ffe20972b874c32a469720d191c43503a612e6169306aa8e8e43de54f69840087e0ce6d21e5904ac85cbc175e0bf93d14916a2e6d353a90f64827fc187e5da925d482054142a0a4f06b7826fc13ee0dff051f832a4116a62d10b3f92744bd520a33071985aa43ed27a29062998ca42f060b830fbe827f41bfa0a590f8885dfc15fe0a8d2e6497d043e4a0a9f11748317ac8d30c01042182eb4ff12174d0b2e98c2444ee098d06c68370c3f020d631d4c53ea6186255a0bbd4c2f1c3f8e0a8706c385b1c130e3ed90b9452ea610fa62d10b3f54ea6ae526da92ed482c54105d5da9a3e4982a2db5309730fb9833cc3e9e0b152e54516a612e60ceb0b758392c2e9616bb057d85e0c17067df1071957aa619521f8324e8828cc1c666b29065d8392c17560c3b049d836ec2ff61fa906ae938a4f6515ca98fc189f4c3f360c5b052d8392c2e961f4b06dd8bc1c2dd616fb238082d0ac15330390bc182e0c12e678513f0498f246971572986e78e384162a3038bd94c2d0c2ffa5350b594c25cc2f060b83060588032c65308010fc1832ec1576239907258352c11560c3b049d836ec2ff6176b06ae938a41686306104318318c14020949059e538a63f060973062187c4cf8521ef2bd14c33ac2dd60e4b0ba585fec2d760afb3804828caf853097324e894c2410021f8324e882ff414660e3305c182d4c12460cbb0b5d8392c2e961f6b061d85bac1aba0bf9183d82c8410f147c984b98c0e42f060b83047e95944fc1263c987258262c73c17dc9865a8ef9c1466265707195d726100209ab0b75830a410521ff90bfc87d04697571c9865485aac197625d8a0e4c2eac1c960ceb0ffc8b85c2ff176c986008ffc4108566c9840083924147a168104a087f329593165d13ec5cb2650220a5d1d3758b2614421680a164c200412820c8cae64c2aa45022) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e5104945c1d61802084305e387f1c150e0d870f538261c12ae7109068259ed618020c390502879e43f020c89147b82794125163b5a5a882002876b0dbb13888392c1c9a4db58fad828b2eb6b0c9305a1556d6e86a09ff24e898b4414660e330b89820bc2cfe08010654822d43f060973249a832ec157609bb1dec8392c1a960ccb052582eac1b360c3b049d836ec16f617fb2ee8859ac2cb60d5d1b029895416e671d106058282c3ea60c63043198524167a1fa90424831242d020a350604831d413d20a4f068a87e44103e0dff051f827dc15fe177f0f2f8317c153e27950438823541872543906a2524d612e617833594906c457f20c0b0fbe8392c2d563805040a8293c103e0d6f06ff826fc3ffe0bff051f827dc15fe177f23188297484914c35a9a887e0ae86b4ba91c70832ec2d761ebb072585d2c3e960dbb066d85bec1466087d35a885efadfab087d0b3f53f56d4e20ca8bbeac5be4afab4f690b5e830fc12de09ff35ead3a141bfe0d6f2eca82054162a0915050a9d5543f5a082f0600822d410860a3f133b826fcff121fff05ff8797c149e09f704ee87af42d12167f0b2e829643e2208a9283885b1c3d8e0dc7054387a1c2f0e0c8707238245c112e1697052b82e5c142e0cd705d682d74aeaa16dd04c6836341b861f810fa687d2411f20bb105d055d561802084306b985acc1566552106e185fcc1b1a1f4d046987e041762169cb6aac2a1c12ce17c4baaadf15477b2082f051f8293c116a0a593d4087c442efe1e5f0b4493214115217d10b7e87b1c621a22a8b32ac7e0c12a60b430f6c9bcc4168a0bf8b92ad19c4bbb217c4b12ac7e0c4d720972be2ac28fc149e08b504179c1543d6e0d7706db832943d7a09770b449b942e0ab7a812fca98156153e7dd90bbf5fe56151a4f40afcac30041086080d06069f654123d679587298313414397b9584c488aa2b72b1f83042185c4c3e260d4505a187ce488497d95a10a834fabb2b08010654822d43f0630392ea2916143f521fe926229d454c12a6c15244a9ad941b060d1904018e21c2e960b4b0b758336c2f761ff90bfc8961c12c61fb906dc85ee42d020cc104ec8d5042cbe16cf04bb87a3c15be0d5f054a9ff62912b7e09060199f941b0560958fc1825cc3f5a2ed32b8a8841c16e65c24ab8ac20043f060c433b808392c149616db06d6977942e066b653f04830d4cdca4d158529828caea2b0c01045a8210cbaca080d0606859dc151e08df390a87eb481222ed3059f9c794a28a0ca50b2e82b3c3d3e0a590f88821c4fa221f2cb90ac34fcd82a0acf210ac22d4194a1f113ac45b05610020ca90fc199f941b060c03050c83464fc12624537c28e21c3ff217f905e485d2c3e820b4b0f9585eec5ecd67e58fc185c0cd6ca7e091786830d414660e3331228fffc12461ff8aef2c360c697270e9054985d2cf9c216eb0ffc85fe416821fb90b405c7963f065ce50b819ad94fc120c351f2399b9414660a533a1259b963f0608fb057d8cd1c1c96174b052985c1c2dd6178b0f3185fe2b9cb080106548360c18060a19068c9f824420e6f8505498e21cee020bc9071985d2c1c960cfb0b7585b6c1a961ff906d685f2c3e820cd13e705ad96e6ca0972a5b2c23341339736585b98302c1c167dc912f8838cabacb08b5065299f143f5a0a3f20b259596117217c0a2b2c2a1c1a8e08f0acb2c210c1ae60913058988012a2cb0c011a4082aa282cb0a4f3fc4837b42cba514504fb82aa4a8ca1f111d8d8321c130e0a8706c38351c3f8e1769178c82f4411e2087104de85d3aa8cb0c01045a8210cd54a08cd0fa69769418b22f1930c482f1c3f8e082705438361c2f0e0d4705338261c18ce1f8104e8836343ee216ad19fc87d0c2d462cb4aed2c300415521ed3281295a942ed20bd105788351c168e0a870f438321c148e1f8106c687a24f4c217c1045c8304aad4b0bc73d1282a1c13a20d4705785aa96180208b5042187b4cf64a0c59178c98624178e17c70fe38209c3e5a0aad054387a1c1b0e178704c6836342eae0c9704c382c5c18261f8105618358c17620bad0b4e5ec96a04a43250f968305cc3120d8705e88c0c2864b0c0105548210c3da6098d06c69e8942ed20bd105788351c2e8e0a8706c38321c122e0897060b87e04155a0bb106098358c2d3a0ac305d65e89618020bc70fe382a1c1b0e0d4704c3833c417621f80ae12c30d418063e473a12c2d0c5b8e346906dd5109613460dc2bc12c7e041b8608c906d887de417415025855485d5c11ae0a8706c382f1c2e8e77c58bb482f4415e167c58527835ccfb8a0bf30b7b94f1416fd73c58b848936aa78b0a8d2fa0826f43f9d7dc585ff827dc147e7cc53ce25d7163ff255c58bfc8376413b230c8bce2c22d41086177f0fe897424151a758905b18a8242d4617932362896242eea5021178c51b16155208b506a382d1c150e1e8705e38599c44621768be62c2aa4116a09111d8d8321c130e0a8706c38351c144e1727053385c5c3f8e0867068b8bc642ed23a0d0b6a85dfc151a1e5d0b7e82bb413da17e90bd685e4c13124671065c8221487115d4584b99381478b21ff9072587b6411f677010519838cc668216932022545163faa46453f048f91c16a60a33047d8cd1c1c960db935285191612e60b731c438841c2e960db90b7585fe2c48b0ceb0b758392c2e9670e937a053116153e097327028f1643ff20e4b0f6c823ecee020a3319a098c04808b301706c58e41abf0b0b8d0be05be162d561eab04d5836ac1c960d4b0ba587d2c14960dbb0bb587a6c18b60afb1c4387bac18ea0a330ffc8ccac62463060a2c2c2eac18d60e4b0665823ec140e0a33300c838ca830b087104785fa16116a0ca505e8821129d0b0ca90b5487da4dbb20815058a82454142a68051dec837fc1ade0a4f0417828fc99096c858b6d836b2990b0aa9045a827dc16be1e5f04df82ffc3ffe6a050b4482964b00a16c70f638371c150e1e870bc38321c178e0917044b85a5c14ae0b97050b9f1c42ed209353d409241416ba) (ReplayFast.packedGroup 6 0x16e924e8966c42f0a0c3311748308c49d1695d91db8d2e292bb0ca904b98324c49d265ed0bd09f674196a0ab50fea83754106a3ff90f798c05c5a1a0e4b04038281c45d2171b065d827ec2e960ccb0b7182e0c1a3617bb063587a943f520ce90b998299413ee0dff16b582ffcef3a0a3f23ce5de76109e0a3f0fff96e728f3b0bff052796e761ade09bf045a8207c16be1e5f0552965b2fb3b1f832e4e9a674170673b1065d8ef6416860e4b358498672d33b519d051982ff45a19519d85fe9867610021f8304b987bcc602e1ffb060385e8c3f460d4b0fa5830ac14361fdb0f8387b6c3d8a772d3e4ec208415615c9d865487e0c12e616a9278e8392c197608fb05c188ba412320c030f798c05c3ff61fa306a58286c3d894f1d8fc1825cc1b7617fb0b838d2e416861ef305c19b6c477b1531d86549f474bee9431d8fea87ea2fa3b661d11b45747612e60bab06358392c199608fb0503970743de5591d86008321c1c8e24bab88ec32ec2d761ebb072585d2c3e960a4b04d5834ac66724aacb30ec2eac1c9617eb0fcd823ec18ea0c332c0485d14eb622702be0ec7eb47b355c1d851282d4c14654c1da9388299c2cce0a870f438321c14ae09a7333892a22e03b0e2537985407612e60a4b05a58392c2e960cbb047d8201c2f060b830fe98302cb9115bed8bc19344417054bed86ff859fc1ade0a3f0527827dc3ffe0bff04df949242efd55edbc2895942cbdb7b2d040a85ed4156a09b5058a834541c2a7e6d0bc182e0cedda0ce320b653bb62efa3ab4bb76c2ffc103e0d6f04fb828fc116a0aa52bb6859fc10020ca90fc1825cc93a259b120d893fc417fa0a3306198392c656e2195057187b8c18166b291c569a934602e16e90f2c835643d09576d86008210c11220a4f2ab682034181a08bf24e88afe418660b3f3594859743ed261890456555b61bfe1fff05af8797cb2db2bf927f882ff415fe219526a485dfa82db4ed105195f9b63f060cbb0b5d87aec1c96174b0fa582eac183616db0bed836ec2ff61707066d879ec2df60a3306198338c2f86786d06a19a93417c5786d84b783004116a1f83042199bc4168617a30fd19dcb4b95a0bff34d682d64196e080f0657821bc145e340306d78eca4154a165d0f538369c150e0d8705e385d1c5e32298906788b264125d69ad84b993cb43de63d950b498293c9d5a16b704489b1c29d5b09bf040f822d4154a0891051f87ffc1bfe49cca556c200419525df139f8835c4cbe21fa8ae56c24fc14fe087f0f5782b7c3d1e1fbf04bb945c42cbe0d5f05df822d4154a6bf126a4836fc7b2a4f2d85fe9b6c2ee5b0dfd050e9b6c4746a09acbd96dd434919a732d0b3f52cb6177a6308b996c7afc12de7d2cb196c2e243f12682cbe96df8b457f216bb0ba5826ac8a5a0828b296c28243f51452d8bc482124d059592d840087e0c3cb2095906178249413f1412d8f49830cafc5b62510bc482124d05a0b8320d88392c2d564fd51c0287eacd652174b0fe9830cc2f760c25051f837fc149e09f706b7826fc615a089105ff9df32d05b08010654832ec2d760e4b0ba58292c175609ab10cc85a02ef9b08010bc182e0c83620bfd0725886542d560c2927ea8e0143f566b290ba587f4c18660b4b0bdd8338c1c4a1681070487ffc939b0aff0b2e8b5ac153e43310bbf5fb366dc27d0caf66c2d5c8c9208470fc3999c2ad9b78cd39d882494f19a303906dd85eec1c96174b0b5587eac9fa97ccd862c82a1c1b0e63113a66c321c2e8e1f810f6882bc2f19b16f904928f6a4afa948cd84009653417561fab072585d2c2d561e5b0fad832ece3920b4b0614820a4d49a178305c19b534cde20e2d0516823042e421680b6a6c20043f060d0104a194534105a3535064656536d71a6a4d04b79b932e29b3107065d54536147a6250b0a6c38d418f21fe4bf26c22d4154a4d48b726c7e0cc49a66f105c1838b4145a1fd3071194132d49b08010fc1837d417ea082cb126c7e0c12e666f10716828b414661fd307128388ca09a178327ea829b4181630df0f555413610020cbb055d85aec1c960d4b0ba58292c12b609ab06149b92411820c8cb5c6c336c15b6174b0fa585aec1b56510cbec6ceba42d755d8d85469c032db1b0c010421835cc3d3a0a9d05698334c119a17f306e1885543f020b9304e2827441c895e8d86009ecc4579a2fcb0f538269c1b4e0a870f438361c190e0a47071382a5c891a1f8106d8829e416e22fbd19d887e144aa1448d851c8aadaf11b08010620825041ad9488d8fe38af341b0e09571c48502367d9e6d0cbf86c7a9c130e09571c48899aaee1b16a5057255c36116a26b70fe8919c43f62088528b2892a42daa7e850bc9832e2fa1b08b50f9290612da1b1f9d06f19df52ea1b08fb057d85bec1c96174b0fa582eac13561ebb2886d3f541705610d867e8260a821b08430546821f42d1208a90b6387b1c1b8e0a870f4385e1c190e0a5705738285c19ae20ad0f969548416c62a090b5185d92a81b08b5292483254120a76c906825a036190e5a4904c35c03618020aa9045a8210c11ea16750f8a8a0441a8e0b470ba382a1c3d0e0d8706438231c178e092704538291c3e2e0c170456823343e9a1f8105648370c1ba20b390be0838142eba1e89057c82bb42ed2087129d05bbd617561fab072585d2c2d560b4b1f5c830a2b5eb0c01045a8210c5e320c5905e387f1c104e618905438361c2f0e0d4705338261c18ce1f7105d88b2d43f0208b90f468370c3e9a08acafbac7ea43faa0c74a7bac305ceeeb3ccb140855dd6106608fb2b3a82beaf6eb7e491c0256dd6180234ab3aba8b622e6eb1f830b9f8e38475520b42bebac25cc16e60b8b33248d2e2eaeb0cc906e385e1c174e09050682879e412f264750fc0545d618fe08910ff7505d61b7a66f0bf3ac32a42efa1f7d180b8300c3f515675872585d2c14967a759f5c9d722b4eb0e4b0ba58292c1b760cdb31da589d671223bb11fd55f1d63fc638910bf18295c7de20a871648591d618020843059c837041b86))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4b0ba587e6c197608fb040385e0c146644bd3cc05dd8e12e662d13f248292c12960b4b0465940741c960d4b0ba58332c197608fb0bbd8201c10f60b83071998954676d7963865d8976ce2396963af319058c1c960a4b3cee820ba82c70cbb047d9b98abcc70a3f27315b98eecc61782a731de98cc345766384b9838cc14660c0b20d15e98e3f060cbb0b5d87aecd8060e4b0ba587d2c14960dbb0bfd8336c2df60b430719828cc13460c6304a985c4c17fe0dff04179668ce7464ba30fff85dfc15fe167f0fe897b3414ba6aa31c4896bd297477e4905165ce8e116a084306ba87ffc2efe0c5f057f87f4410e25ecd2a1c8370c1c720d44acd1c5e84ab2208910b3f5c68e3d92096f3b515868e45be1782a0d1de68412e60b7304c58f37c170576a3bae19d0d42f425f2322419950cdfa96aa3a4ee8cab295470801041085ac2a54708b5052c9940a85470c0106438259c3f020a790fe25d28e18020aa9045a82fc42fe2098f07078363c121e0a590652919c4534e0928af91c27dc153e0d6f04df8293cdfaa6543040f87ffc147e0dff045a82294dfaa0dcd05ff82aa4116a08430bde85dfc93a20a590fe8838cc1466171306299ff0c3cbe5183057f82974d01a4331140895a941a8e0b470ba382a1c3d0e0d8705f38225c1c4e1f1704e393ea42ed21fb13811827b42eba09290f8c83524133a0b630f665c08e18021f5d05c69c60c12517fc3845a8210c11aa0c390b44930741a8a0a670b338799c150e1e8706c38321c3d8e09a70b7382814cf6a17631b005d70e149e09f7051f837fc137e69c2ace1ca9bc2dd969c386b79990cfd8617a13bea9eff4f9617ec3845a94d0c2d2a2ae9045a82964c5860b1f050f85a2411526cc304e39ddd42e3d62c38bbf87f44b18616890f2f5b30e12e66c032b5e8ca342f060e3306058fc8ab1870c010554822a42d8e1ec704e382a1c3d0e0d87064382f1c148e0e270ba393ea416e2176904d887e0414725f84a9a1d350c89061eef24219550cd8063e2aa6a1d950c2efe5543a101859faca87097320468292c1696501d072585d2c197608fb040385e0ce0120e33060592d72ec8708b5054a8797acc87518331219090c102a4483054f85dfc3ffe5090b121c5c44dff94243b42185be4122a58432a2194f6414fd5443bc218347c84060b1ebc21d8e842efd584391478cb3ad0875b832421c3004155208b505b787bbc13de0a5d052c832946d0256a51e6082d1c8b061746adc1caba418020aa9045a82a7c2efe0aff052c9a03450220a5d05a385d1cad4a45838f438361c1c4e09c727d498d22e3070d490fc05460e19521f8304b99b00cad7a178305c1838cc14660c0b34ae890b413160ce90f749c024f3420e4b04038248c1446171b0ba5859943cca0d1b24415120e4b9608b4bc41c23ec100e087b1b025220e182a1ea4b841c23ec2df60e4b0fa592142fe0717a13bea95fc2de071f830719828cc6c0a62553f9887d4af6071f832e88825cad6076203071952c0e3f060973065d87aec1c961f4b06dd85fec2df60e332e88828caca0708b50421835cc16260d7f047f87e7c3fa2281104388351ca8720a8707228259c14ea5964b301c300415520af11e608351c3f020a870b84881aac407625505195080efbb20a9ebe01c285c5af26a7cb601c32ec3d760e4b0fa5836ec2ff616fb1b025600e2e8e22c10f965200e19c6081f06f1859fc153e08b5065292222dffb17a10f8899ff4d7e257d4b3fedf2c4d7e27bfd8f5e98b42b7fb16990fda8eda417561fab06358392c2e960ccb0675832ec11f60b4b0bdd8281cfafa0ce30519838cc6c0a3e69062998954d5fa17a13f3e87bbc13de0b6f0bb7829743fa27ecd3e385abf62efe0aa9045a8210c3da64b7d3dbe827bc16de176f052e87f44194a56a504389f4341a8e0b470ba382a1c3d0e0d8704b38389c11ae4fa90bb482cd43f8a176305095edf69cfa0a7f31d08347a96fb437d31ec959f2a6fb174d27ba87cb286fb7f9505b75f5f6103e3da90519838cc7cd262553f3e85e847d9e717d0b3f82a34ccf9717d845a836fc163e0ca5253e5f9f63f061ff92d808cd629cfb2ecf1f679af02acfb63a1054f599f6116a4f41253e87c94183d6a7da2d8822a294fb4bbd26de5c9f67fce3da8a93ec25cc3de60bfd14815f1f6d37a63110ff38305cc3120a8706c39d33288fb0b4b0bdd9d2f2b0fb0b5530d85a1f6116a0aa525de936f41802084305ac85d64135e553d07025def619760abb07258352c13d61feb0b829c072977b0c0105548364417220d770f2e90c2465821f70a6dec293c8d7a177eaadec5974d37a1fe7060b9f334c31169bd86008210c2d5a0aad06c6826343e9a08cd1bd85baf6116a4ebd8b4a82964959156bd8b7d8c2a44d1946bd84df92222f57b17530619823ec1c9616db0bed8ffe4135a0803065883472d97b0a4b06dd9d2f67b5269dcaa5ec27dc1bfe70bca25ec2c54ad9a78511f5c8ed247b5170bd8654827749da22bf927f893ac41c661fa9072587eac3f36174b0bdd8f6a4103e08b5055296f74a63a0815068a83854149e0a3f0fff9dd72aa7b37f32184594f61ade0a9f0fff98f72b27b0ca9058a8f6a41b7617bb072585d2c3f361fab0403831d4cfe21fa8ab1ec7e0c12e60cbb0f5d8392c3e960dbb0bfd9a9442df61ef30fd182d4cdfe20b42a61ed50f42cfd743d8b5e956d2a87b09bd04b982e0c17fa1ef30bfd8392c11f60a33071985d4c49d208933cee8aba417fe089104ee827dc1bfe5bdd8fff828fc149e0d6f054f98f76137e177f057f97424d01a5ecd3ca482a343cba700d25445e776d3ba081eaceedf924c76969dd9f5c95f5293bb0aa904218aba43fc617e306ff8293c13ee0a9f06b7828fc3ffe0bff04df8370ca4926275052b8255c16ae7f8905438361c108e165d06a387f1c3f0e2f1937c49df12b1bb09bd24ae9f574401a097305c1832ec93a20e4b061985fec4ea9775d86b78207c137e177f05af8797cfc9a0afea5aeda57419fa0b830f9d8352c15757d5d865487e0c3dd2) (ReplayFast.packedGroup 6 0x482b86ff99f2ae05708b50652896243fa20b47111682bb2df9726f1044b53f2e180263111fdc82ab2cf9709dd35e5859faf7971f4905a494592d79709bf045a82964bbe64e8b0fd682ffced9608150b4a822548b960a3f21015172eec86081f05af8295415b2543337b987ae41c663351047d85c141c9609eabb65d952c3ffe0a3f060082aa4116a084305469f00c86121f2d3fa482d8c84062a091dec85a8c1146754b29a585b1c3d8e09c7054387a1c1b0e0c8705e38249c122e1f170ba387e042ed22fc10bd685a8413421e7506768fa341531534b860087ca47c7209a10b43827343d0e17e6baa5c374415122380b2a5c7ffc147e458b210188da4116a084305469f00cc0a21f2d0fa6823345412600b065185bd43cea0b75252583744b3154a4b8600832a415520d730fc094594190e168704c382e1c3fd21fb1054387a1c1b0e17870fd48351c2d8e0d97041b8375c146e17d704cb835542ee21f2904549882416ba1f910f8c82d24101217f3046e879cc16fa0c4b04f48314c2cd6658b96a8828ca8b1708b529249124ab31708433e0182a24c0a21f2d04549fd243e9a2d810b518a8229d17177f2c499fe2417fe6a8aa345c3004190e0897134c5aa2e3ffe0a3f045a9942c102a1f750b3a85a54112a6189060082aa4ec86081f05af9df54b8e60a9f2a3287ec419e20d4705a385d1c150e1e8706c38321c1c8e0917044b85a5c172e08d705d682d749a165e810fc087c64119a55f2a685c2a241b1a55210b6e5942ee6e60c010554822d410866c0b0fe087a04119a0bb112fc87cb4121a0aa33fa48a824103e09a30bb19df5469920d490fa485da44cee7a25351983294153d6c0b8554822d4f806600b065282a7cfc661fe928b285da415122e9905e35802e180208431ee88f3043f020a8906c6822a43e5a16c70f6387d34150e1e8706e185a5c172e0ca305ae85b72bbe71e5d36f9c5974ff114df385bf9624c19fd55f3840087f0417622a99207982e8418a60e410b5c828cc78d20df8bf79c79742cba0d3f2c4982cfaede71f830bc195af411fa0e3305198fc8c19262390b979c7f9c182e0a8706c38321c178e17473449533ce3cba1e8d06e8993ceb0060af0a279c2aa43fce0a17054385e1c178e0dc7144285da281e708010b408af4415c16f738fc1950cc2d260c930bdc8c05c168643730bea97a442f7573738fd69624cb0e56373a2399fc0a86e71f8304b982d0c602e63c906dd5d5ce100208fb057d8392c2e960a4b0b759cf8292e708b50444959cc1a5e7673051785a54154a344104545d9cec0e677d4ab39c22d4152a0cd53048822a2b4e71e870fab5a9ce10022af93164950caa4e708430b5182a8c2f817c73ac39859fab8e754330bdc9b0ca98e717f30501821cc11a60c4aa239c5e84efaa7cb0ac39dad4ca0e617a13bea9dfc2a0e70d6f35d9581ce100209152dd99381455f21e93056c8e2ec2d020941062094ecab767661107175aece13ee47d30fff9f6caa7670e3321b08ed5411f57db38400832a4116a1f83385982b3c1a9e52933bea832943e4a0b4f0ba78abe466821e933f1987f5411f60cfb0b548392c1a96096b060d85b6c1b760ddb0483836b4f11a168106108208414420b190f6293bb4697209530f3682d5416860d2304855c2ce18020aa9045a8210c14b20a4f289982034181a0e0d059f832b42cba1fe7040b8285c150e1e870bc382f1c172e0dc72c9987dd4194a08a9048f8222445ba7e32ac99c2aa44042618906f48b2a2a2675fd320199fe22826709d132b25f8ce1952236919a087a4c3f5208fb0fbe823441c966c853e705a8ce100233410f498cd2411f60c4107259b21486c16c33a70282b6471764432aa19d381415b20df8a219c200466821e93056c8295466920cfb06208d2a280670c010b2e9f1f2bfa708b50fba8293cf8067f8933e9c5974d37947d3860082aa4116a0d73058185c3c11be083f0b34825a413e60df3046787b7c14b2165d34de87f9c102e0c17050b82a1c3d0e0d870bc38321c118e0917044b85b5c128e0b97042b87b5c2e8e0dc705d687bf4a9a61f750652822a415121f81051882ec42ee154d38600822d410861ed331888a6243f020d8d1c108b8843dba0d29066e82a54112a16c9065e87acc117a17430b6983272d6a70c01045a8ce54e2a61fb70b87832bc11be083f046787b7c2d2a0aa5052c85974c6222e211fdc9a6f2e2a70c01045a8210c98a60b59065b8203c129e0daf0b4a82a9414b2165d1d9487a9c1b4e0ba705438361c2f0e0bc70ba38371c41814c5384fb9724ceb255453bbc98bcac52f62b7b0b6387b1c1b8e0a870f4385e1c190e1f2705d38285c9e266392bbc9c2f1c3f8e2bcd05438361c2e4e1ea70ff38261c12ae6393868282414195a76c904c683634157175938600822d410860aa5234982034181a0a8f056782cfc195a1695052c85974142e6189101085e1c1b8e3c04a349c22d4a5261695052c8293c95927f88a949c3004116a0bf72ade8273ab92708b504218270c109e1fcf067f9124e154a4ebcbc49c26f49a2558938fd68ff2ad1270aa905789ee245fa95093852582d2c11960e4b0ba58332cf1054f1386008210c120a4289068251c4e14960b4b04658392c2e960ccb047d98c4e100e087b3e89c38ccf6060a32b689c302cf5794d13b28992c0ce3a25becb289df78c77b2178305c18abe487c663e305ff8afe489c60a4f045a82a941bfe09f7051f835bc137e167f044887ffc2efe0aff29249a034bd9a794905fe950343cbe0d153c28957b41c9666510654825ccb1ba1ef325ae85fec3ff608070b5487ba41c960d4b0ba587e6c17360a3b06ae9b2c41b920c49051a831d2c7c73339202850f8efc9262d0bef1c2a7c1ade0a4f3af15378eed460b4ebaf1c26fcabc709f7045a832943f0671a304b79a58c1886082f3f719b00c57f17ee3bbb19138c93a20a33071987c4cb5c60cbb072597742b5c709730bc182e0c96ba098b380487fec100e0d4b0ba585dec16961f5325f6930f289c7081f365e82c5488fa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32acac03c200c163168078fbe827a2900f0871052e9166cb3b56007b9fd87b24d9f64ffb17e398dca9ff70aa9045a8313ca4560c690b34879a410b278eb3efd5cfeec9f60c4f3c4958feedfaa6cfb3efddb7ec189e6372b6fdc3004155208b504218313c7f96522b0634859a43cd20859237d99bec101a0c0d049f9fbcc123e0ca505e8993cacdf779eb0b3f51bee1802084305ac85d643eb208d90637879bc1986722b0f57573eeb6ea461ab67dc2aa4126e0a6931b9948aac9f716cf059b837dc17ee094f056798dcc87d550fb842c9e3aac1f70993381c9e6841af60a5332c553dee10fa7c0304548cde4155a16c705438321c14ae0c01042183634131a1f810b668370adaf717833f3a82e0aeaf7457b1db4555ee1c4a092505b7515ee17561fab06358392c2e960ccb047d85eec140e69dabf3dc22d41a8e0ce720848a042ecf70c0105549092471221e7f052b8255c16ae0a8706c38211c1a8e1fc70fc3833c415e20bb10fd888fc2c8f71ed90649837e410660b4504c2521ee12a6707b8b49820caa0f71f8304a987d142e8a0b430f6c8261450920df8abddc7e0c17fa0b530bc5820cc1b6675b4a5ddc2ec43f622fbaa9ddc32a412e60dd50f5c9876ccd760e4b05258306c1236089b0bfd9936c2d4a58db0b7585d2c18b60c7506aa82d543f521ef3040c82d4c3d8966bb867587e6c11f671db06fc5aaee155208b50bb492d6c166a1f931e7d5f2ee12e60ad93fcd8f4ac2e0a17d5380e87bca89771f9d0f5e9950ab1770c410b685a2ee3f060843279d837e419b20dd906a282d0c2f264424a79dc7e0c108616b90bdc87f1416860cd305e18370a96776beb20465ccee3f4e086705438361c1a8e09871d8d8da029a770ca90fd4828241caa663b2a1d827641bb230c90bfc8862419d60aeb0bea8392c1a963ff90be5859ac9071663b84b98fae42ec20a4b05a58392c2e960bcb053587e6c100e16d104f4831d411fa581aaa1dc7fe415d616eb0f758352c2e961f4b0f8d8316c1b56720904325ff6e17561fab072585d2c19d60b4b1b118fae4ab897bdbab0d82e12b7b70a19318d5af6e100209730bfc87fe4105216ab07258292c12d617fb0f79830d418ea0b1919958aeeab3b70a5d1cc45a76e2f3a4f9b159a5c76e18ea0b553b6d5876e3d724adaa0edc2aa414ce5439054387ec440d576db8f6c85a1449d20832a36dc5fe4d3d608c4ad6dc2aa4178e31f0a56dc2eac2f561fab07258352c2e960ceb064d82d2c1a3616a52c6d5936e1236089b3b865e36e173a3604ac6dc20042ff225bb05728fb3c184240f2a06dc7e6c10b60c5b07258352c2e960a4b04f58246c3fd61f1b0b759756a96b70aa9045a835cc178e0bd73ad085da2bab70801056c837e471761ff90b40829041882481b0f4287a943d721704a8adc200412e60ad9052a831d43f36085b062d8392c1a96174b052587fac3e360dfb0b7587fe4717616810520831043cca178504058324c2e65645b8fce8abe48119785b860487ea2b0b70aa90fe8919c41a8e36710543821a44aa17f9b86ea87ae450d16f9ba24d825ca9f377b0307195de6e10020dbb043d8392c199616ab06758232c45320c2913f387fe287373da9058a95b3410f62b491f5c5d66e195209732e789cec28b376fcb0b4e5e66e17060bfd37815a66edd366251229685e249d620b830725828f49b696e9b86549f92414960b4b280e8392c2e960cbb0fd58201c9fe270090fd458a6e9fe23d34a14dc32a42d5609ab072585d2c175616bb347887ea289374b03274882e0c2f0608fb05fe887d2a1370cbb0b5d8392c2e960a4b06dd8336cb3b9771b86549146c106a1fd50fd487eac8392174b05a58fae2a6374cf327e558c6e1952451b060c87ea43f566ef50ba582724169675c8a28dd786cacea711b045d85aecc219711b84b98316c2d760c7507058260abc3709730fcd85cec197651f0ab0dc23a44d35661b8bfe9306a8c37545315bd82b34199a16c706e38b6ac150e1787045382e9c15f20904a60dc5e241279741b8fcd8596c1c960ccb04dd906c2b03717d50f795a06e3cba27d8a40dc2b6410c9701bb02483002a0370b5f062f8797c1baa3d2aaff5c297463116feb8f5e927449d2177eb8654825cc1a320c3506c185df43de56beb85a58232cea22174b066598c4a87d70aa906e6957acf3d61e692c1582f3aabd70aa90b34960ac119d79ebb8f5820bab3d71ed904595a7aef93a0800a4f5d0bac116971eb8554822d414b2682b04349e3acf9d608b52ef982224115216c704e382a1c1b0e0c8705e385d1c153e42eb86529a24af9d708b50fba85a54c0aa1fad3fc4977cca8ca0a9ebc75cabe41ade592b3875523ae2fa2300cb875c59fcba561fad2c4987a4c668208fb067d8392c1a9616db06ed836b4d7560889045485b1c3d8e09c706e382a1c3d0e0d870bc38321c122e08970b4b8295c172e1747050b8335cbe56686b3e39999ac9cd638912935539ae155208432455835caccd708b5042187b4c154a526b046185b0c1825526b840f9b7cc10020c013bea82454142a788d248285a0416ba1fc1268587e02d0d708b50421835cc3da60913068987d0c158608ff0b2e91a2c3da20d8d057885ab4154a0c12b5d5c22d410860d73375587b0c12260d13047f85974111208a90b6387b1c138e0a870f438361c190e468b052385d1c3da2472b197482bc2dd570aa9045a8210c1ae67c730444822a42d8e1ec704e38371c150e1e8706c385e1c190e0a57052382e5c2e8e0a172f9599cac154a38912455c24cc1a664df3056e8597417d20af0af95c30041086080d06069fbcc3e59672b840f91cae10020c013bea9e2342d0275730fe0833643f021ed11c54574ae2efe08b50be8822242dfa2da7045482dd47219592b845a820542d2a089522e59624c3d263341047d833ec1c960d4b0b6d8376c1b5a081f3bea9e234d4e67642b915d25ccc2c1522b86b7960aac4570e330649838cc1466169306a98394c602d542b86549dbcc4219442b8ba6913cc3e59582b84fb9a0ae149e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c3505195b2decc6e0c3f0fc1825ccfbae2369157c8ef64da92178305c1950ace66e0e33051993a441816098b31488318ca64e1ef30fe685fec1c961e5b21645ccde19521f83047d833ec15f60e4b06a585d2c105609eb060d836ec9dda1feb04ad8336c168642c93a3387f3412c67407063185c143d8a091934f5598dee46e0c3f379392c0c2f06555105c15c8de19520973316885e541b521f7333eb828cc66821f83381b8392c3eb60a2d063190ed4168570378fc1836ec16860c6305168236ccdce0d4b0bc187cec19f967d7847d969d415f57bd7aeeb8324c1c6616fb0fa587aec71c20c3f24e85f75edfd66f26aeebdc75c11f616fb072587d2c3d7638e10bc182e0c187e4eed37935c75e4dea09ff061f9bc9a83af09ff061f87e0c974e0c25051283894124a0d25043a85ad4bd2e0c4305e1828fc103e61970f649120cef2e09dd045a85c4414b250d731ab85bc41c6e6057212b9d28aa1af0c01042182034141a0c7704478247c3d3e6057212b834fc167e5817052e97fac3fa21f932ce158d5e189e1ef7045a8210c16066057212b827dc1bfe70570fff85dfc18be0a9f3c4382bfc14ba28112f46859e41ac60b6304388351c67620a87051c8225c18ae42a304ce85cd4166a0d02a12bc20047c56084d06fe9939cb32e0cbb0b868392c6fa216db0bed820846021705784219699c1ae5605786868224c58ea59973ecb9465c2f0577978600822d410860b590bac87d64196e080f0437838bc125e171133835f65e19760abb147a8392c1a961f7d0b6d8376c1b5a1e6caccbcf8ac109a16bb101887f32a32f177d1d7a5865e105e1ef706279a66abd2f0973387382dcc3fe60a3f0400832a43f061ef7238b85df4556a0a930bc1832ec157616bb33738392c1a96174b0525830ec1b7617cb066d82d0c149a0e53043187f344b520b0d066887aa41aba1681061093c9a8e2f71170bd09939cc5ce54f1045a82bbc2d6e0a0f051787bbc1a9e557b0bb7827bcf8e21fd1052c821c414ba456506435c45edc2e5e17040f827dc149e6616af0bdba6cc5cd6e178b78824dc181e76e7330bc20bc89060c4f34f383004116a0843052c9605cefce0b590bac87d6410de0e2f04d7824bc1b5e08712c2d5605e1ae608bf065f85afc1a7e1e9f059f9e29cbfd60ad334208351aefcf0a9f045a835cc15fe0bff0fff85dfc18be0dff0438919c43fa20d4705438259c17ae17f30b9a82b4c85461fc5051c8adc2d3cf1f831f15837f4197673b1072582d0c2db617db04d699e52edcf62e706279ba6acdcf1f83065d85aec1c96174b06dd8336c7b020b42b173c7b24f1ce5f073358836ac149a1f4b056d828b2c9cf3e2b04269f632f1cf509b312882e0c9fe27a50b873dd59c189e1ef70fc1825ccc6ce0b8339d8832ec16860e4b0526830ec127617fb06ae87bcc1b660e3cb1b3c25cc401a0bfd0fbe87bcce29a1782bab3de19c92ce08fb0b7d8392c3e961ebb26535259e3f06097335338c05c3de679a10bfd87f4c1c960c630f2d87d6c3f9a42c905165699e1c266ca6b533d099c1c960cbb04bd9821c170542678fc1836ec2e0e0b43052996d1ae8cf08010b4083234129a1fccbc33c25ccc74e6fa70fe98264cf3420d7b0b458352c15760b82b7d3c25cc11f616fb072587d2c2ff61ebb0f7985a2c17054ba7bc9387bdc189e7da6b1d3c7e0cd90e0972bed3d3a9cb34e08fb0b7d8d9d41c961f4b3c2895944665159a78fc1838cc14664e9104319bc9c77b20c930b4990dcc17054ea78fc1825cc3d323b69159a87eac18d60a8b043185d2c19962d0d0bdd8281c55720e32b653d4a8c113d4ca78fc1825cc1b7617fb0b8391c9af14f0c01045a8210c181a0a0d069f8247c3d3e0b3f05929201ade4f7893294353c9e3f06093b06dd8dc441679472785a187bcc14a60bfd05c187ad42f1553278fc1825cc3eb60cdb072585d2c1b7617fb057d82d0c9a2a1ef2bc93c25ccb78e0b7306278200412e66fc70f4c836643dee3b6938e88acd45a1a0bab0bd587eac18d60e3307258352c2e960ccb060587c4c3cb61f5b065d832ac1a76177b05a5828ec2f760a073a4387a0c1aba0a0137818a844cd920948b7e3ddf1c96062768bbe3c7bdcf126785129438ef642f055bc78654825ccd68e08fb067d85bec1c960d4b0fa582eac12760dbb0bfd85c1c1bb61f3b0f5d87bcc958e56c7376382e0c2f060cfd04d495942dd8f0999067e82ff43d0556c78654825cc3d520cfd0f419d31c2f054ac78400832a49e8e54c704f8837c4df360d3d04b99d31e13167b46aa63ddd1c10020ca90fc185a44132225d306b68343416860a5337cd87ad41106178aa7a3dec0c8e8d77479db48d9d4aca20b82a3a3dbe6cf68f1eb52da3c2ff42f156b478400832a412e60e33051987bdcb08e099923239d5ec4dea09f106f89f91c177617bb06a585d2c1a7608070f798262c1a797e478fc19ec0c16861ffb06318352c1a760b3ca323c7e0c12e60c4f1db482eac2f56339311b4974741c960d4b307d85cec1976177b0621833f45dde1f52ac23d3a44df0e0dbb0bdd8392c2e961f9b065d8201cf3016f878400832a412e64d870f798d8147cd20d8b04c58294ca482174b059d9b61c13e20df1069e5b61eeec65286a6c3c32a42ff6080706038392c2e961f4b0b5585fac3cb61f5b0b9d832ec16960beb0bc1833f43d521ee93dba94a1c192622e93a4385c14e80e62d0a943dda8c9bc60acf04a782fdcabc56c8785458218c602d74878fc182d0c191a0c630fe65e21e10861ed31f168370c58120812a843dcbcc3e59608784b982dcc13163490af83c200419521ef104f887f241bed6707850287a9c134e0a870f4396b6c2cce16d53f4258c1e3f0e49eaa183ca624f66230810ff185f8c180a3ef0aa83c3004155208b506c882e442f220cf70f5b826dc11220b7106a382d1c150e1e8704b38295c2cce38911c3e859d41aea0bc5040282112a40f488d178c5881e178e1fc7244682a1c1b0e7f0d060f5d01e10020e41062087a12880f34a504005e01ea492) (ReplayFast.packedGroup 6 0x167ea22fdea043d7e505f05ef85f7caf3e7f9ea82fc2ffc3ffe579f2fcf5fe7e187e5f9f84b7859fc105e417538db55e7e116a096f0f5f859fc153e0c5f38db8296419c65e8cb1cfdb87c1b9a17ff354f5767ebdde42492f669a0348ade7aef105685a54965a5d8cb4cfc2aa4112e0c97054387a1c1a8e17c7363057a7e180208430406828341a7e091f0fe89c0ac76720aecb54fc22d412de1ebf061f8313c13fe1ef704df82ffc3ffe4bef040a87dd42d2a0c950f8a820bc3cbe0b5f06cc826f4ca3e53b7067191f3c2efe687d054687974bdde0bbd298f9113c15fe5ecd380654c7e12aa741b24e88312418ea0bd52b7b823f414122b9ab28fc3674173a179d057f85dfc151a79492f66915bca492488925969c032dc3f17ff04ff830fcf502096f230fd687cf43f1f9d0b3f5687e3d7e741f0b3f5287e1b7a082eb90fc35cc2fe64b5b19dd5087e10121fc8be0fc210c2ec60b6305d05307e1c2a6270ba0fdc6dc6f360dbb0bdd8392c2e960cbb0fd58201ceb6d501fbff7859fc3f3a7db6bff7c59fc3f3a379b06dd85eec1c96174b065d87eac100e1ebd3adb52fbe1b9a7c6f06ce82e742f3a5deebef7dd9eca1dd5defb8f78e244c4ea095706c387f1cb3dd45ef863a85d14130959ef845a82a945e32767ab8f7c22d4154a08910bbf9ebbc15fd5eef8f538369c150e0d87064382f1c2e8e680ebd77c3004cede0842b577c20042d020a4b07258272c2d56219abe77c32ccc4115cef84b983124105216ab07258246c113617fb0b5287bcc2faa0bb30b72543be18020843044893dbcd4de676f058f53dbe2e3e3fcd15e68b032cedf5ecd34069e524a6de09050f4685a346fe1536f86008210cbd9a680d3ca4834148ade08ad0fa6823347f29456f845a8305cc3120d87062c85d1c91d5516f8400832a42f76087b0ba58332c3f5608cb2d37559be10020ca9052582eacb4df785b0b405a9be7f9a2bcd129a9481c15e21fb11d065f1bec4ee54f7322787eb49a5e16bd3c37911be137a082ebc37c7b24192243af303782bfcfc1e67d2b037c22d41bda27ab0f498224c152609dd054f8fb2c4e067c8f0452958f413464b8f062f8b80c5f9543afa38992c0cf0ee60071f6583004155208b506279f23cda5e0a9f04528af34b55e0c5f37078bf2c11521f290f5382a2411120a870bb48321ce3055aaf8400832a4de5e0e33047d833ec3df6749107258352c199609eb060d85b6c1bb60b2b0582836b4f11a16810698828843ce208c504a890c72de5f1f8304b98224c152624e90519823ec1c960dbb0bfd85c1cd4a20b430f798798c106a5b46b697dbedc80a14d2fa7278313c8f9e6a2f0fc1825cc16e6177d05498e7d42f06580913d5832ec15760e4b06a585b6c1b760ddb06d682d0c10461e6cb517c25ccb7da0cbb0f5d8392c3e960c3b049d85fec2df60d5d0f799643cc6ce57cf04178324418be7c8f370787ca411520d890544822241a7a7bcb1ede55f3eac7a0b53209651f3e1002629b065d82aec2d7664cf07258352c2e960a0105d582d6c2db60c3b049d836ec2ff617070b358376c13560d5d376785df4152623d33e0e836b2dd9f0801065487e0c12e6636728a787bcc2f121fa90fbe85d44181209e904da832d418526db104a082d0c2f86176cb267c200412e60cbb055d87aecf2c60e4b06a587d2c14960c3b049d836ec2ff617cb06ed8241c2df6168106ae9b53c3de663670424824f460f60e210545997b2da9f1f830bbe82a4cb0120b43041187f0c5bea176d2c3e85d5419a1514f8fc19d8c4127a0b4305a685f0c76554e4fa5819e1dc2f060b830fbe85df4a89e590f30038313c19521fa938418d2e412320e330725859b45c09544f86279344ac89f0c4f2c275113e57f20dfd36075613e921e78932387837b4a126570f0b5e98dcccb1e2ae929db9f83cf91e5cfb054f92e3c195a0a8d0bbf52e3e10866d8f054385b1c3d4e534b047182412db1f0c87052b93c4c48823e38b2c7c2004195223692187988ac80a208fb067d87bec1c960d4b0665827ac1b761feb059598a3c18a20e410f3887cc42e6217052f5887ea2c51f30f91d828a632f91f0c01045a8210c15ea2f2b05e385f1c3f8e70753bc982a1c3d0e0d870f538329c130e09571335824141b4208e3057c55c3ede4e56bd311551c3eda1e650f044890c3ce87a440704e5958141b95430f845a993eca1f6482ab687dbc9c2d7a082f06489683aca1f40510bd09a43cb21f6fd504175a43ea21e082ea487d203c19225c0ea887c5dfc15fe410fb0289f83e3fce60213e015b83e2d8e0dc7054385e1c190e0a5705d3899aab41f08b5057f82a7c2efe08a515e6981445e567c02ae07c21f4d0f96c0f8fc1832ec76560e4b04e985f0c2db609ad170a5a03e5e32701aa407c2244d0fa16bd3a0d820bc93a259f7045a87e0c2efe0dfd15fc82a943cba0cbb072585b6c2fb609ad2b1889c0c2f860c2306198ecac2ea60c5f3bde9881c5e324f30acfbc22d4177a0aff0bbf82a94d01a653d3ca497b344cd6540d22849406aadef0ca90fd482eac2f560e4b06a5832ec2ef6178305c18afe4d6527d752c04830cca97a1f52aa7bc32a42d321e9904cc8366417321eb505da8224492ee0c4f0fd482eac2f560c6b07258352c199608fb0f838281c105e457737ea822d4154a6ebd36bb8a2ec15fd6d7784b98274c15263c35279687bca8aef6fd50bbf822d4154a681aa4bbc313c19521fa93abd8acd417561fab063588da41c96174b06658aba411f617bb0503838cc6c0a62553698589de19c63891313a8295c12ae0a8706c385b1c3f8e5db729db5e1de17561fab06358392c2e960ccb047d85eec140e7d12afdbcd61c19516fb7840087eb47f9633410f4983544a76608fb04a08392c1b7630f8a9dbc20bc189e0d993c495f6de3d7a71b6aedbcbcac10fa22433fa45d6de195269b70f4c826643dee0c4f0fd45a6de3dee0c4f3acd5c6de83ae17b50fda82ad4136a1ef70627832a412e67bd7365b859f43cfa38e139ba832ec3d760e4b0fa5824ec2df6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9b05cd8346c17d621d32ead85fe44b760df90b529a7ac2d020a85544089f8c2f660a34eee0c2004106608fb067d8aacc1c960d4b04f58246c1b361feb0f8d837ecbab6e9c10bfc87fe468562abaf4e0ffd04b3d60df8e4e0c22d412e60c5306e9a0b0418be0dd50fa2941ec2e8a0b5f06dd85eec112a0e4b0ba5833ac2fd60e070403837e475960b850f79833643cbe1f910ff98242c1666b2c105438351cfcf64bbb0bb86cb0615520bc7049382f5c2ed21fb175c060b06116a1f25043897face6760d470f829b55399830973063a87e6c10b60c5b052d9036c1c960d4b0ba587d2c1b760b7b0bfd87fac1bf609070b7585bec3de6587d0b49820cd5e82ff412cf58fea3fe8308010f7c828842f0a0b510b406bd063f0617f9332a8298c3ea5b7418554822d43fa20ca520ed95a94b7fe456f23249ccecd33e176906a382d1c3f620a870f438249c114e0967052387c5d7a820a75355d6f50610865e812104881ec3d1a0b495680833e45eee0dc31a3b906248266089d05149421bf2830801065487e0c12e688810ba587f2c3f561e6b06f58206c2f360c5b0fbd8201c1a0e1fa90fb482ff43de61755063aba9047d72779b43208d88c2ff221d31a1591c2416858641867587bac1c961f4b06d5aca03d4830ca905258232c1c960ccb0b55833ac13f6087b4e2085a4caeea507b0b829ef6c14699c41845a87e0c153e1fd106529076c8c92c84105048797c11aa5b952bba8242c6d360c43059187d4c3e8a0df8e420c200413d258bb06146c10619520ce318568278c2fa60dbb0bdd821ec1c96174b066585aac13f60e070fd58201c11961fa904b982ff43de617550485aae04105e3eb91b4d830a3d7030b49390f6ae0610fad580e5c0ea6042efe958106718c2b47dee1e5d06dd85eec1c96174b065d87eac100e0dfd3acd826f415fe16bd0417b5607ec0269bccac0d4edcf12657d5225d859fdb302590f38f57660641722af9383082a7b53031fad40c094edc7f9647133c4995f5496767e33105c98feb03030ca9045a8338c615a16e304f18fbdc1b7617bb072585d2c19761fab36bd8bb4c3f5216bd057f87da42cba09bd04179a6f5ac026188c540c20bc87364d12d940cfae5e102566f061478a0614e21f792c8e70a0617624b64c140c3004116a0843052c8225410fa410f3f0787cb5a4020b63046682dd55202a5010fc071206116a0a590fde833252c021e8d41007a20616ea410cd440c254c1b720ac4c440c2d2cf4e9f081853088a63610308b5065287f44ba12456f23249a034b5ea368105a387a1c148e1f1706008210c151a08ad046687d343f02dd0106e171c06180208b50421835cc1c6a284105e285f143d020dd10f4685de415a6304906e185fcca4e6b5010456822746c31dd01a09985e4c2eba09ecd680c210c3e9a08ad06b1826736a0308b506b987c2c1a1609f4d280c321d20020a873de58289cfbfdd901845a929f43eea4f7ad480c22d410860dd10544b7804541216a329399d52c148e1f750f4382d1c6d01de01842187b4c11862e770609969cc172df601845a915bdac031f753f0765806180208b528a094df43fce0a170fba82a1c2f0e297b22158321c1b8eb80139e2822a3a4033e270fd882ec44592660316d360806180208b50421a40043f0208cd05d8b2004150e0e47052bae0043eea531b22b79f07c3e5a0aa306e16e0063e520dc70bc38285cfffe0aace400c22d41a8e16c71b4087dd43e519001845a8321cd01a0a870fba8e122ffff0c01042187cb415461e8d06e187e042ec60bb11a6456ffe116a0ca52ced52ffe1802084306438391c14ae7824beffc5f448b415dffbfcd94eeadbff16f9052798e7c184a0a2507128349410ea16b506da85ed4d8fe0d9d05ce85e743f3a497f045a9abfc1a3e089f064f82c7cbb3e171eb57fc59fc116a084306b99d5fcfafe085f06cf82e7ca0fe7def3b3d87f448ade5eef2f669a0344b12733b067a859d41aea169510568351c168e0885054387a1c17ae0c370b33821141c8a5d8d071c87e4c98e60dc2bebfc7ffcdebe507f328f9f7baeaff084306b98384c12260d1306bf89c6411fd497f86008210c1ae6080d05068247c3d3e0b3f069f824fc10e21fd12f4f87dc41a8e0b47054387a1c178e1f17178c85bb42e165816b63fc5ffc137e525f06e6901fc137a0c5f054f820bc3ffe0bff37af541fe116a08f52903501fe116a096f0f5f830fc189e09ff0f7b82ffc3ffe0a9f062f9bd7c105e6c3f047a859d41aea0c950f8a8797c16be4ebf29248e2442efe0a5705438351c53120aff215f8b28cc65a082917f38200c85354ebfb99f989c418922bf9065d85aec1c96174b052582eac12d609ab3b9f50afe10020ca91651832ec157616bb07258352c2e960a4b05d5825ac2cd609ab3b9f82e2413920c210fd49abbc2ea26806bb9fc200419521fc90520828242d021fa904109601ae67f0ca9057f82774983e0c490b2e821c45312653d06a382d1c2e8e1fad314d82a1c3d0e0d87065d85aec190e0917044b8295c17ae166706d38392c2e960bad041582eac12d609ab36c692a8c4d3609fd058c994b2d87f620729039e01c860e177f057f8b28cad7a0cbb0b5d8392c2e960a4b061d824ec1b7617fb04d58357497be7c75296f831e41052632d05af52f7e10022fcb0f5382a1c190e0e470f739db7c1bfa59df0b4088a641c420849049e5677e10020c01042087e0414f20db105d088ab41b12732d052087f22edbf08b50fc6837f4127a0e3d06c4831241366614d05af54b7e10020c011c489f1d414ae0b57053c83014150e084718408311c3f0e68930fc082cb4108209d10b4085f041842421eb7afc22d42d2a0a592d2f9881c86be38913e3a85cb416ae0c0504238c204c60d435fbd988bf2c3d4e09a7054387a1c190e0e4704b38291cd1260d2d04969857c14723ae0b0afc30043f020a7906d882e8478620b7117de895441a920dc510de5697e47a23d9117e5889445725525f845a87bdc189e09ff222f85a543d7e0c3f2fcf9917e943e) (ReplayFast.packedGroup 6 0xb4b0bdd8281c7b523605159a838ccd6060c530b899f9f42f423ecf7b88836441722179104bb826dc16ee1eb705928a6241a8e0b47054387a1c12ce166711b27f14697de501ede28c28fd18a2ac513e58b114358a30b372bf8bdc4318a31ebd5ac87d146147eb451f228b514613ee0dff61c87914613ee0dff46c87114613eef710c228c3094144a0e250492835bd8f22885104fba4e4310a317a17bc8bfe442d6e0b370448997b412ee0bd367c87fe47f7228f9132f682f4d9f22089169c873e461b9a71b6c7c8c2f3d1b21f79184778233c112265ed056f82f4ce36dc7918f64a0e457721fb9185f7b0e4377230c01045a9f2c527220d810b7b825dc2d6e0a592a8374e463f7ee390c9c8c28fdee21e391c6c887afd8723bd9141c8c3734cde271b6dec8e7644124a081ecec8edc44103e167f0f88a2a031b23b71104489187b6b230dcd3a0f756461122f710cac8c5b8c7b520dbb05dd87eec10f60e4b06a587d2c199616ab0bad834ec1c7608cb784082d341aba3eb9330d945bc1851fe918fd59c9f446d1de918b499bcc4170a16d9056873a463f060c7510c487e6c10b60c5b052d836e41c960d4b0ba587d2c1b761feb0b7585beda621ca9184b987bcc2ff60807072585d2c19d617eb047d85eecc8f6e89104b982ad43faa08350f798c05c2ff61ffb06dc8392c1a960ceb06158286c1bf217f905429a7ad5101e891a83d820cb51230bd5269d7224612e60a55056c8eb2c18ea6f310f4287bcce8a20b8b04c17fc461952097305aa835543de61fa906019dc6b1e230a552ead7dc461bfeb711b6ff827fd6621971186dd85eec3f76087b072585d2c3e960ccb067585fac2e360deb058d8232cbab5b311861fa4c43a623647b05a164c4612de1ebf0bff8313c3dee09bf05ff87ffc149e081f0492a57842d321e9906cc82e643d6a0bb50fda8eda4105e0bab0bd587eac10d60c6b07258352c2e961f4b0665833ac2fd6171b047d830ac14361f0705a58346c2f760beb05038c2b4eaf6177f4308879754c2278db057f698461bdaea114d08618462cfe1f9d25d385af4b7f99a1186e6a5043d42308b50fba859d41aea08953b21919246d020b5f2ead8351c168e0a9f058282a1c3d0e1fd104b38599da8220c5f0f5c91b6ba8230871345d6504610020c01045a87e0c10860d730581a8f8416bedbe130ed92b6c18be17b905dc87c9410e2298905a185a048c92680d06a382f0c10820a8706e187e0412ce0897062b87d3419a6e28106a4b0a049e764bff04258340bb7c308b52ead82a7c194a56a52dff9cbccd01a174706c38271c50f5a3e1845ab8b85bbc20ca537eab4803bbc31f8304b982a7d25c20c5f2bdd991ec3de6487b05a1657861952cce1040a9f424122a267704178797d3dc20ce306f18fbdd43c2177f0bcea06042d5217fd6c7068786116a1fad37ea8797414b216896c8067b87f9c21fad0b38822d414b2eae10b5ebeb8415fe0b9d284990fac811a167efd70c2974f50208b57440b4803d5c3a2e106ce82e743f3a0aff0b3f82a35050192e1dd50822d3c5c3174d624068b86ed46645b37ea90c3bf9c3177f0bcebdd848e26408d37ea93feb99c30ca97490aad842efe179d54c085aa5eec2d8e1258192cecbc926006ec70c22d419c630ad1f7b836ec2f7673b1072585d2c2d7a0cbb04038360c5da677eb2c9e82bfc105e67d3052c9f83c3eea4032fbb0e6d84615a0dbb0bdd821ec1c96174b0665838ac3f5608cb2a3066d86afaa4713105c6ad863f5a896106e6822d412e6167148b082bfc173ab1610b5eb1584105e53b7223e8338c94fa174b0f9285aec100e527d062f8360c16e66d12e2b0c22d43d920a5938f58338c900623992f44b5804861189618b3f8fbdc8975b161b9d88c2b4ae1d916186f68297514c20ce318568fbdc1b7617bb043d8392c2e960ccb0b55832ec3f5608cb65309cec41306fa6155c0820bbf4c30ca91f5c94fc410521fa9060c9786b94c3ab81223762986116a0973225d859fd4d42082f04dea22042e960deb070d8316c117616bb0fbd8201c13060b7d4dd087bd412ea1775057a8bc648c920bc70be38209c184e0a870f4385e1c108e0d47041b8359c18ce1fd767d082a7c160a1fd10fb8838c410e20c5f1b06b9a839f43084306b9832143e0aeba16b508317c10e217c505698334c2fe67cef06e166e879742eba1863a9c46cbf6dcba1845a825cc13aab5a1054f87f44194a0a8d58409cb242e2617932bba8a8241b1609a30f7987d4c11fa771adad0c3214116a084304b9a22042e9616bb04038260c16fad6a1062f87c94bfd682c123248351c168e0c53066982a1c3d0e577506e187c5c2e2616930b46827b43de60dd10bea8a10416bdd6a184b9820d5cd4332993b8d69a86116a1ec9052cbd285e141baa18f92821c4bfd6456f23249ccec7c4e0d4705a387d1c3e0a0a870f4385e1c178e092704b387d9c3dce09d705eb8291c1bcec700fa50c3004116a6fd50546bd8055702828130a082d7c119a1f4d2effaa40418be1f810f929a033e1430aa9045a835cc153e1fd1065295a94b7fe464934069ccec1a8e0b470fa382a1c3d0e178704b382f5c1c4e16670f8b8379daa424fa95ba085da4113209030f8c832642fe61f930f6a83914110a952105be82c2c130609f5065d85aec112a7643072585d2c16be0dbb0b759a2ebaa4316bd2101654861802084318b787bb43d1a168d0f8e87e05c5020dc2f490c22d413fa17fd65c083674173a179d0fce8217419061f03057f85dfc2cfeb0417ca0820bc14b20ca905feb70843f52200d05d587eac1c96174b0fcd823ec2f76b221054f96ffd6e820b470f438389c9f51b221864282d542d260c7504198275418a6507b41608317bb84309730fb4add04153e0d554c108292c16960e4b0ba587e6c11f60807063a87bcc13aac9c1383d6608612e6ccc104eab270500420ceb0b758392c2e9617fb057d9c1ec3de580218400825cdbb821693064987bcc602e17fb0ffd8201c180e0e4b06a585d2c3e9617eb0b8d830ac1436)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1ebf56d885c442ffe645f44e86b6c62ffe0c4f0f7b825bc187e8961040f656c72262dd30f2d8c7e757061a5b1c19883555ba620c750b82aeac3b3631e9904cc8366413fe0c3f0bff832a5ee2217a1041787c442e221ef7062787ea417560e4b0675964b4f43e8f50e758c2aa4116a0bff4b586dac7ee221f11041765ac6194a1fd1135b95c343f62bd310bb46eac619521f8304b99de6d71620a3506c582ff4106609830649833a4e8a20b430f4287ee42db23916ee58c32a43f52a4b1041485aac1b560e4b0fa587bada1620b556f48692c6b7b60ca8e258c33ac1c960a4b43206e2c63f060973485885ee4b9de0b4305b987c4c3ea65774e858cd2e4d7b590b184009ff6ceb8a0ceb057585bac3dd60e4b06a585d2c3e960a4b04f58226c2ff61feb062d836acf9764d3b544882e2418ea0bc9070482e942d020bb9057262cc6184a0a250712824941ade09f77b8885e85bfa18331c89885c159121bd318b7e9ee53ba630ca9444085d2c3f56081b062d82bec100e0d077f88b3a443faa0835654887ea411fa1693048595dd5d12245ef06dd87b641c9609fb0459644c614aa515b4b88820d5952216937448823ec19f60afb07258352c2e960a4b04f58246c3fd61f1b0b75a3c438c631ef70400832a5686216f90492b30c5a8a209f106f8837dc162a5f070b55826ac1c96174b049d836ec16f617fb0b5d82bec7b52799ae618c29dc3e1e1f3f71c86d0c748620a770f9fa364419dda431c218824dd68a18431f2288303df721b83186e6ac0c3b0630d99043a834dc1c9e1f4f06e78253d1ea1b031e01882ebc2e7e64f177a88373b80631ebd061f825bc3d7eb590efe8e7b441b9a1f9d6de8a8f442cb21f370ffb822bc155e1faf0b37828bd08a2171106de8253bb7a31e9505db8343c3e5e1f5f06ef87f7c11de84510b88836f4119da3d1d8e885c45aba2ddd10f7fba743bba3e9d1063e87ddc2f1e17af04ef87cfd33a20bceeae8c2a44126e08b70bdb829dc11ee0af7059b836f508a199d186debfe43d3a3645f04ff85ffd13a30c3f04b7a364363a30cef06178303c156e0def0b5b87fbc17de1f6f0f5eb0e433da35175766882bbc19de0c2f0517823bc181e0ab706f785bbc2ede0b6f0b5b8283c17de1f6f3bf887c4476360c8704c382a1c1b0e0d470fe38bc64137aff9105ce85e7413de46710f777b34618020891182a85f841c2217111bca8d00c3cee17bf056f825dc19be1fbf0b478347c2d5e1f8106438261c150e0d8706a387f1c5e3280d1322fb4e4301a30b9d0bce8dcd4177e26b706df7bd461b7acf90d7a8c5d2c88f9cf51fe288207b1ea308010b4c87a6413320d990fdab2d4414ee1f0f0faf82c043e020ccf7b8885e847ec1cb518554822d41ae6bc5154a887e5410aa0d0f1db482eac3f560c6b7f488392c2e960ccb070f823ec2f760a0706528f6a46c0a757b159a9ac0c3dbe16df062985a7c10e27254d4a8c3004155208b506278eda417561fab0635bfa441c96174b0665833ac11f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8756fe8665c612de1ebf04ff830fc1bfe0c4f0f7bb79c51ea2f4510b5e87c442e226bf135ea8207bbce30b9d0bce8217415fef6710bbf639c610ea8b30fb38c37b414ba1fad5e38820543f6a09ff061f87afc3dee17ff04b782ffde4e20b150fffb3d43e4e30bff7b888313c3ffe082f0bd0b3d443e226d0d0b3f6f1c7b362f7110bd0a0ec41b9a08910f888244476361fe106438261c150e0d8706a38289c2e4e0a670fe38219c5e320c3f04ff87afc3deee07104deadac3c0e317ff0627820bc103e096f4ac8822d51102174b0fe587eac1bd6081b04cd85e6c18b608bb0b5d87dec15f6080751d88317c2e0a1f2523389f434153e22c96e5887fa58962a5b10bfc68ec79d6295b1054f60ec613fe) (ReplayFast.packedGroup 2 0x147e0d6f04fb826fc2ffed5714738a6dc41bfe0a4f6f3866dc7b062e5b104b7bf5c42eee0b8f0b9f85efc71c20dcf6ac885aed5ea20deefeb8c32a55ae217a9069b826f58c61ad718f5f820bc187e0c4f04debd143aae30a4f7b8885e8532e20c25051283894124a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 106, 113, 120, 128, 145, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h87, h97, h106, h113, h120, h128, h145, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b60 b64 b72 b106 b124
