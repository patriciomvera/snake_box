import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863536647) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 48932092846101))))) (.fork (.fork (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))))) (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126943852662114104741478532)))) (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 57727112224777) (leaf 57728185999369))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 97318121824421) (.fork (leaf 101716168335525) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 33538124849165))))) (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 61026049810471) (leaf 34637770743823)))) (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (leaf 105015105872015)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322573461) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65424633258023)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125907571875973) (leaf 125907840311429)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821732469624815622)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 1646665)) (.fork (leaf 57730333745221) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 119311039013061) (.fork (leaf 128107668971721) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 59929625469003)))) (.fork (.fork (leaf 59928551710733) (leaf 59929625468997)) (.fork (leaf 51132458639373) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 121510062301381) (leaf 130306155323589))) (.fork (leaf 114912724033677) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 1695823)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (leaf 100949364581849158054887438)) (.fork (leaf 131405666967751) (.fork (leaf 113813078204559) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))))) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 135804250415303) (leaf 135804116164807)) (.fork (leaf 135804653068487) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 136903762043081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626341195803)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 105181121517887267174711324)) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538517150)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018385)))) (.fork (.fork (leaf 53332287299617) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 62129722466349)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 1957999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 149311710749391465442033838) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (leaf 2007157)) (.fork (leaf 66528306044981) (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))) (.fork (leaf 66528440279095) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136904835801273)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846250203)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 141304224768237)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 141304358985975) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4276519) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4276563))) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4555191) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4424133))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4489729)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))))) (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 116559775957036))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 14698266670)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 136351656640566)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))))) (.fork (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 14698512460) (leaf 15772254284)))) (.fork (.fork (leaf 136353133035596) (leaf 116562057658446)) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 1925339) (leaf 1794163))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16644923512)))))) (.fork (.fork (.fork (.fork (leaf 16643981427) (leaf 37716295688)) (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38387613732)))) (.fork (.fork (leaf 38656098346) (leaf 39461732434)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809))))) (.fork (.fork (.fork (leaf 42820592185) (leaf 43625996859)) (.fork (leaf 44431401533) (.fork (leaf 5505687) (leaf 45907976769)))) (.fork (.fork (leaf 5685933) (.fork (leaf 5767863) (leaf 5849793))) (.fork (leaf 5931723) (.fork (leaf 6013653) (leaf 6021709))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1f201e0e0e7b03ea03f5caf5c57e0451382aecaf4cd73d075d95dc47ddd5f610b580b5a02d701d700fd407e26bbd07e5aa7595cf41e0c10c6073d14df9191c57b32be6a3a9c0f815ed2af86875003b423e19acc8078e59a5a29b819ac0d3b387b0eb707eb155bc1dae8ede2bafb5929a4d4574602980159014f40a76076734930767d55bc3b54235c0e480752075d955bc3a2c12100eb8537e4647029f8118e097b03f557a5855dd6a9ab2515e841e4e8fd6a94105d647eb01398144e577944b7812e0156e0aba109615e410bbc073503e001f54a93e8b5ba94b040042eb21fa4af0a897e04bf8393c0e8c077a0274a79e8956c39e8aef68b5702d602d6816b60f8607dba1f71addf5bb21f1f527a16bf5dd6218c0f0607d383e3eb1dd5d710a600aba03f4d770ab32079487c783e9c1cf40fd7078303f58aeba57634242029b8ae7a53b56b2554a7a72bb5d78adb65724ae45573da75d564aac770c8e9caf571e272ba3238ae76574542c081759aea08bbb2b32159290ac95d361e0c574b2b320f2787eb15d1e8fcc13980fd20fd62b56216f294e41596b2543f5cae7a0fbb076ba1ce01f0c077e0757573c85add4eca48d556f8242029f81fae0e7a086315b7c0922d728427303c18ae52875003e001250125e0f86509602d6d6a3c3e9eb1dc3c181f1e572247d394ed516b7236aac0a0791478f81d26b20c25b812de04b8025c82adc0fd20f8f02eb2327d1fac56ec42de15bc117740bbb06330319c0c68074203b001dc12188868443432335819b6069806c7033680c9207f04e2e817081f7e8b5b16de83cb90a3228fe0e3b0b6d090c404f156db01314147e3dba9cae85c12a75a2d6cfb2c3f5c9cae8c8e2b71153ad1d8c072605ad94eb9adbd5b421cf456d06b6d229fab25412450e88076a66995575ac950fd61096155d41cf456d343b9352807635529516b60f9ea76b04006b64220580e88d4a5453f02d6cac943aba092289374342233580cec0d1b069303e9cad6a55752b5d1529516b6564aa76b0fd60fe881dc91dce85196a4f040042eb21398ad5e897e04bf84e9aa52a2d6c1f748fd628fa215928fcc1005175c8511028902898144e5689425f01308130c0987039501d201dee0f0e077321dd90ee8c03b2b4883bf916b654e3453dc49982c0813b90aca0a7b2a55955290b580b5a880d04014249359c5082808d7025081c901d1e075203aa81d29acf4ce57429f02dfeb02c3abd16b649322a71b4dd10ec48484053d816f2ab9c3e3c1e0c0fa7073d959850e6c073e072b2396d0e58d66424ab214fab31c3f5aa7ac3f58a4df255a9cae8c8e2b2ea14f8793c1f501fac5653475d01e55ab18d26a2ac0216f016b74dd21fac564a2b23a1d251d5c8e9658f210f1c16b7534a1fac0581293551fb8793a3f58ab18d27c42de02d6eac142d6c9264558242de039ecab163c9e144e563042de158d51f0e8b5ba54d491a2a6a01ce40e700eaea6fb0e7a03ea03adcac56bacc1f7507c803f51588d1f748b5b16e4b5351160ceba21fac560b47dd22d6c5b92d4d4458307925a72054e343352336912f60cd6066d839ec1afe06cc19f2158300f52879e428aba5093dfba5a87dd22d6c5b92d4d445830e8f4f24c1005092484e62ac62235c08dc08df0251025180e480e8f03a903aec103c0410272ba3238abe2556f028cd57385d723f5816ae05ac05ad02d6c1d6c87594757aa3080a3255b72aec21bf90e00870146cf0369c0daa0e1e038f038e80ddc11c11491a9bc85d7219411fac0b1b483e82bdc0bc88e1e470fa1c411b3c06d0036901ba01bae0e3606eb01bd01bbe0e3f0278213c513ce11c1026b232790c9c8639065b219940c840cc7095b04e585d7219411fac0455265e0d870ab380b1b483e82bdc326e05e46698a38790e2085680563836780da406f1038c038d81bbe0c9e427a031dd0cb81402175c8fd6037f21c010e028d9e06d381b541c3c071e071d01bb8238204f069c706f6c32741f201fac4e574647149a8ab008b5b2a76214640fd55606a6e923621fad499e1fac07de292c81ce01f760f8607cf01464926285120513527c829f029f83b2412491fac09462a57074a82421556909cc0a27053701f200922d4ec07d38cd9d6e2c9267466d818181aec86861890819c0126e8cdf09bbac00aaab03e9c1e4e853eaaab07c8a9d9051903e4155291e0e075c073d83f58aa9807d4a95b0512051355498783d526aaa2a100508240826aa65554303f555398249219411fac0a8702a301df00f840f87479bb4d643d341005175c87d42a9921308130c09878923075c07eb154ac0e7207de25b5a14fa93e554a457c5395e1fac0c8e073dd26a873d01245aa0a84e6051381f50aa145511424b01d1114dc409c434021a0919ac0cdb0358835bc1b2c06c10933a27e87eb14deda1d40c8e072701d141dbd4a761fac0e6e075381d540fad4a961fac54fd42b5039b81d4e075503eb14a5478fc3f58a9e6d374446b81c940ea8074947573395d191d49aa0fa80e7b298eb395d0fd40fd603ae529082c0d4e3825c82aec0e4c0ed6076301da00edc0ec7a94b10c62a5795350a9b054d203b223c7c0ee40749072b01e3a59e412f80e500ef7077dd4b687d383c1a953413980a3254af07c7810011fac54b842048102808800724039b01cf892acc5906949214f80c0c051205130396d0e589ce618f203f583f6149b21e0c0fa722c834a49181e060a02ae14dd13f941d1216f63b6e68266fda9da007dea94d053e053d83c590b7c3b1e1e5ec8819263096e025c812e815740fa7a93d0519a4cd51f61f3d04924328350b909cc547e2a2fa15100a8c07510956a1a110d0c8d0f683f8335819b60670079ba35fc0d720d9b028c0499c27c43db50c412cf901f1c87c5461f81e9908c0b11e0924865042e202e381d7412ad434221a191a1ed07f066b0336c0ce007a146bf81ae41b360518093384f887b6a063259f201f991f8c861907aba2d7c08aa05a04f2721258200a12491d6e12ad434221a191a1ed07f066b0336c0ce00d1b06bf833680d720d9b093384f887b6a188243192cf90187e061919c8279241fac5434422201114088c0739439721cf11cb48515090b21b650db48d9e03680379c0de450829caec3692a1783b5d3ecb476a3ec8cf66a84488d7039281d441d740ebe03a4a1d1114f64881248bb24c875741249255a868443432343d19ac0cdb0338035fc0d720d9b29f921cd01d4c0f97024f03c790ed28a7b028c950000f9cccbf59af84344956805bc05bd03e39255407c547c3a3cdd221534c6a7f286060e5a83e1d0b84142c29bf8f8e9eda84f88255407c547c723cdd5b1534c6a7c88e7f03af03f681dbc8795428c829ec9cae8c8e293501f79396a12aa881953a729d734f649cae87394743a395d21a2051919f204aa9f9d4100509248c8e053f14f2d08dc08de075f81d291d5e891a4613814640b84a4d20802849269e021110088a07410207024ec0e728e5742e1538da9d9a16487b6a942c030314ed50b8453b643cb2dc5c7e753b1a8fdc3ef892621e461fac53b042e148da99ecb49aa9c8c39380e8a0edf03b223b5d9d76853e9caf05812949324c8396a05bc1eda818c567c813e2095503b6d40cc5397074381d881fbf4e4686d25394072bb3d9828c91010893724c69262cf660c1a36d55bab0a2f31ef051904bd82339682606d9436d236d9204e849046cf01b400da406dc038e2bd882d84e6583e45375875783e7e96c4f7cc1d0e076207ef83f781f6d4a8e1cf7395e08028bae428881448144c0a2729aea1308130c0987039501d200ef80f0e03bb23b990ee8c03b04ef213b90c0c053e29340f16a9a081f501cf607c8a69b040146470309c3362b1eb0e30222ec1bae8d9e036701059133c475a9cae8c8e298eb4d11967853460757d2d883ae03f5a76841d141dbe0edea52b530962c82303c92640606062d881983150531003ea14cd40f9d395e08028492432834c79150e0546075303e5c127e0f1e479ba1e99336287c54ce6064f03f2a98da045d8375d36b08d9e04cf1c6ca98d01e580e940795a54704014249225ec8818846e046f025181d7e05c1149a091a8200a20980e820e574397239693508d2be0802d303441301ce51cae897b7e7552d6297f34b511d4c07c2a5f94e57693407ce8200a1249175c8650462b8323814fc52d44543815181f2e0cae07c3a3c791e6e87a642e10309c12f634a50e30266c563d646ce02482375d0dd888bb06cf01b40370a86ce071702efc082c8c3e25830fbe03ef52a5830314b4c0fd54ad608028492432822a1c0a8c0ea603e103e5c1f0e8f1e479ba1e9914f6097b23670718133b00dd743e2a367894e206ce03e7266c50b8408bb024821059107e042136b14e57453f01f50080284926953a11b811bc0ebf03a523abd12f605c21a09891a87eb52a58306c590a94a83e9ca540c59043068f279f638f7cc9cac8fba68fda14c00ac80565053d029f814ed496209cc528c29484e5682c0924ca46c432380a7c526a07d3c931828881448144c055c272b232380a7c526a2938949f1896a8c0f03030316c667818a8a4f50f3b693787a8a93c225ee20641d950ecc876c56c5064f063c85269327b079c47a72739863c82d8a21f2949a6930c1606768510f42495330a661d24b469ec85c10e9d924a538ecb47218ae05d2023522339327a045202d926d1e1eb53b403bf548f80edc07644767271741d9e876803a201da80e4c0a2729220231c7aa686060933a35bda4060cd628b6076585ab816b016b40eda43b6280b28fcc1245193ed23a05c3d233839901d400f8007cc03c72289c9ffa70f61fae0e7a291221448144e3db443c621d2416fe520e1a0b01e4930040f2642d82b9f82003483d102e0749474db02711d3c8b7f034021a0919ac0cdb06b7836581a7c3d55093383a59682c075845ad3e89a9048f2785ab816b016b40f2668fc879287d3943a916ae05ac05ad02dfe8fec35bd0d728cd6066d834ec0d98f5560fcad1f90fc507e928fb0f27a4068b6d051fcaeb6144e0fd7282c143d41e0c51d8425c947b5a1b81da27d0451ea686d8726a8f123a9c0f38876a686d04ab558041c1d0fa551de68ea84ab56716f6d6a3b4b3d9474b2d2943ac41d95682c1db2a2a25164075bd1d4a86d8744873d03e9c193ed1c942420cd9d6e2c8cdb030301a180d991d42a2e89f6428df14700a1b60765476d21db1a35546f29c90ce5124cf19c61b6fbd8d85d72194116bc0af627fb21bf90e008d9e06d381c241c2e0e1e038f038e816ce11c114de2fab55ca419410c0c0611060f0425559a8ce48070f2387d0e20871149b521db11b3c06d003690369c0cd48cda5b6f81bf80e420e0e0386038fc1c2c0cd6066d83b6916ce1e7f48e0835fc0d980b5e057b02b9c9056863143192cf907d5a0c3f030c81d99196c851502310153025ec8b3602ce032ed0c7275daa2cc07655eab214600c0c126746b7a33581ace1f6415eb01db1582c2fc41db505c2286d3d56839901d400f800f364e1ea34ed1a7e8cd6066f035bc669606c2093381da10b802c021a5281f1922181f1214dc0532029a14198a0e4506a28a421da1a1ec1ebaa2788606084aa38790e20871246cf01b480daa06de06e381b52831d4458a26e4fb403b2a7d92890d44d49c90d7a6182c126744e7867181ade86b8435ca35d919ac066c066d819c00cf20d7a06bf8b5f40d640686066f87ae635ecf9dd0c100c160933a146057ac0d6f435ca1db119ac0cdb7d8d05bc1d4803b390ecad10068872499d26eb442259a8ce4809b521db16dbe31601db5126746b7a35d919ac0670033c8337c3d7284667cee9267428c0af585f880d6f43b621f9519ac0d67380705c2a1430f06283e9437d090804b92874a1cc80ea007c00e1ea49f19a5ceb49b8b43adc1cf4049147d3941fc6e2c86060304030586242b5361f1e50d943b5217083ca8ea420c0cea42a0fe50862860143490e889fb22850d0a5a86487d90a19a872668508e5e8956941b0278050a657530a8e0263143103ec850be1db704004248a1104110c13e61a4cd0841a4f509828542181824ce8d6f435ca1ae919ac0cdb066f034ec0d980d2f1eaa828d874b89d514238818d438b6049042b4202b89e00ae4126d51bfe0800849142360236df47c824153ce1095470f21c411b3c06d2036f0371d08e410010922896e055b84ab508d808db1d2e03a6d407ea9e7084aa38790e208d9e036901b781b8f416e0d308699466b019b01ade0d96036012f983432ce2895542ae814dc0532029a14198a0d45072283721ee10ed0b4f50f5d1fb8039321cc153e2397a118e3d56430313ed076dc1d111d368e9e4fd929f183b523d7d69ea1eea118e12ed281a1416c7aac876a47afa170a71dc1d111d369fb29c7704004248a2d5c0b580b5a02d713ffd0812040a022081108110c049a039d239dda04c8606084aa38790e208712547f236780da406d5056701460145c06de06e381b500e588e5b6818a29b80a681fb80393338ec72f5407909720ab70fdc01c999c762917072f21cc1098c09af24434edf27f601c990e5884b90537140789fce396e193ed016435c21ae50cd80cdb034a81b32762c327d24ce5009455702a7ca0168c36032a277911b2e91fa9c7f09f74899cefd82eb33818177cce3d46932349d19ac066c06cb01b0278353d301f1f3fde1a768d3e466b0336c1ade12679c174fea9fe7058e458da2b9a425d3fc09d0cb5751e7d4fed03cf214617e243cfd0a3028fe74634fe603f2a3d59145cbf129ece4f9d27db212e414dc0fa727e2012450fc48eb71d7f83d9d9fa885481ec2024dd4c20095b9ed105d642af2484d1a76869e469f234fd09b00cd603360336c19bc0d6f0693834780d85394e155c0a9f064fa19511b2c86cc466b0336c1a360d2606bf81ae47b244faf9dfb4fb303b62170a7d853e381db49f6404bdba87864fa2abc153c0a9f032a277911b2c8d97426c033580cd80d1b033c01a5409d289d644f70e8c271fc1820182c4f7827cb21d690eb0cedf0e8907e267c7a4ab50d0c8cdb035c83e9c933d3e359dbe3b6e0bac87d2076d22ef90b84209004bd835bd0d74b97107b32335819bc0490429a02a38098c3ad8034c034bc08e262c609720a6e075b83e9c092285d6464fa2ef91ade86b9466b0336c1a760686036613bae7774aed1d53c10010bac897e04bf81300101e0eff43c0b3cb09dbe0ec645370a3c95eaa862e062d13d4119ac0cef034a02839141e8a9e116f06760693013e90a90b6ee080085d64303042551c3c87104389236780da406d5036c81b781b8e06d42793225f812fe04c003bd03bfd0f02a8fe4976828b80eeacf2c0274aa3c80a640ec643bc2170948bc327d1a368cd6034a03658949e195209228c9f677013b909e0e854002a082a180ea0049403e221f190ed0a8fe6733012e414dc0a2e079b270f5242687a5469da34f909b00cd6066d847450cd40d1e04c71c04875bcf0382eb2327d9c0cf5de9dfe0eda43b627d92770c12e414dd3bf27b18317e25da4e66277b216f00fcacee10fc54e0b466d81a181a7c06cc079fb3ba59dda4eea0abd0491464fa15209b5c7c6c64fd3b980fc2b9880f533a5245170f5683e821f4916fe0af6758f05c2529f040142e1025ec9c8cce4555da0e5c47b868454037f2247d08ea08cf46cf02168e36413980a7c0c2703f513b190a3219d905bf859548d271ade0a333b1231ba19529d4a8b57275c03f5c0fd20e7a07c783e9c1e0d1ffa0e4c076e03b44e6b851302dfc1e7ead8a234d859548f880b1a457d02bec30fe919a0d8fa13c50b6c05b505b70375d1b3c56ca1f1e4e720863139e41fae4e8605bf93a550f028eff674c13a309cf939a60a240a261f70ce8485bf93a249cf84e696745b3a300fa0073a03ac4739861ba1d283e9039de3ff41448144c3ee19d0505ac05ad07e183bab39fc773c3cfd1eacad8a9cfd1fb00e30244de7334b7645b1416559ccd096e025c82aec9cda4e7349a0877089a0ce6ba73702dfc15ec4693163705c28e751fb8099f872683b503b1a440c1e700e580ee7910312ed7431040145d72429c217804164367236781bae06fe1cb52417d09e08b1b43023d9483f5133140fd20f8f9ca53d92177d4e430fd90d6f435ca35d919ac0cdb0338019e40d0c0cdf3d732cd35b6a936a9c2a02c6d20fb212e1fae0fa70783039ea71d4188809b0283e131e0c3613ed053c3ffb0eb7266f138290b7c05381f639265c93864a15270e8f7c89c4c8f276705a336c1acc06c10366138519c244dde092289374793b382d19b606c103661384826ee4cd60d0086824683a335819b6067006b7836580d833832092289264451066a466fa33580ce00d8e06bb487683654876866d2d48a694933089c04c8019c0704d8031104955eadd24c87dd538007d8ef7ce16ae05ac05ad816b89b9e079003cb01d280f22876443c923c9912f64df0457382bda6c3c10059ad4cde542980299c0a6c0f1b478d2e5cd11fc047638ab4de026f1214466cfd270c942b377e0ac9367e08029cc14248a1b395b688d9e028c01b781e2eb783490d08098094c0f1b478d2ed5449bc289c0c180a6f07eb1350c0fa807e245d733681159c097b04bd025dc25da8ed7476d29eb00dc48dc6547f0b6d01b3c06d00ceaa1b641c0e0e0e26d5079f915cc0ae702f22afc90bfc045e02d4a167023441005175c8af702be04815082c925005ed84b19169c11a29b123eea08028bae4328240cd5b683a5a436ca10590a740d9e057f8117811fe0709070b81c6864328b6715ef216e1180e06640c8d0edb66c007e5858bae2690e00856406d38e2490dc0dd0e15ec040166bc22b9c9ad488ff020b333f96da410053cfeb3a7437f21c010ac80d9e06d3874ec730e86ce03701356557b2124208028bae66a8010590af8045e26aa236781b5e0e1e26aca15907590c80d249b02c5d17bc1792123e86e046d381c009a982c6e0db206de0819a159048fc1b395b688d9e02b212228200a2eb9162e8bde057381791082c8600022f124d8200a12490828046e046f011c00e8a8eaf43aca3ad912f6091b436f21b811b3c0da7070b81c0269841461d92c2eb915ec1e7f42dd2846d17bc0bfe240b05bc05bd01d700fa84d1d45ad03c9d144e060c166a2db5426d4fa367d8e4cdf45ab816b00b5c0fd607dd21f8908028bae476da3c9d0fca897b0306029bc15ec4cfe19d3aeb2151fc2db40819ae26815cc0416436ca179111fe0d9e05ff2b6885d721590145c05180e9d83d591e7eccea190522c5d15cc05e445ff133ac1ef6921a424001b791b3cada275b0f5ce0dfc870046cf0369c0d9c06e203700a45c404c0f7b5d6c0f679ef93e7184b702aec255accbf434221a191a1e85bc02ea0335819b6067019af835fc0d720d9b0ceb92ad0254233e40c41230fc86c0075c19ecabc0827301d7265c509da1abc2d6894e242763f190aba055d92854956c13380a9405264e1484f1a58e214440a240a26028a02aec156c055c262d22d5c0b580b5a05ad931c41e7e8fba45d72194199184c8503d4a1ea998a2487c422a8a3f82430bc8d02b302afc0ac406d9436d213d01b3c06d0038f039180de404fe42802267c0c3c37940bc90bae432821858185c0c2f07e3a4bb07e7531447158487c5ed302afc98fc84600fcb046a436ca36781c3c0bae43f121f9515ec058c457382b9869d68c4e0bc9040145d72194115b4056e079d23d3d1f4c87d147cfa118008aa49a0423421b650db48d9e036801b880e0812ed059fa32ea1f7c3f5c0fa84bc542c0931411eac8f3f55e023f5a627c1595f79d30a43f6429ec12f64c1c5f709310d21eead43458b01c4913b606d50813c01a8fd8071811bae86ec46cf01b400d9c0daf06f3836b86dee858a02c4130d1133c433a0802841644df022ec086291624467269fc225488fa02861a7d87d3843181cf40eb7260983e3c1fac4c184773a1dd51d8c8a7b04bdbed588aa8442838c0911b383d42764303129c866c44a469815048407c7930201e0c42764303129c866c40fd603f132c66410c1594157e0562053b814e497de840042eb225fc09820404040781de14e9e4bf1466b033980d000d67043f0a50059aa93f45ff90684069b1ca9a13b230380c120c5b0868a593194e4318b46b7a1ae5171e0cd6066d82e580d00068a034c0357c0d0c1ce207b3a3d595aa087e2479fa1249243086d946cf01b88979c0a464c804b858248a11c409502ddd024921154243086d94eb986da8248a124992ac495824ae12d910aca0abf02b1029ec14ee053925b392d4496d64b3f65c003b5d0efc0f3b43d8b20d4835e8c0e03048316c21a2964c58c5a35bd0d7286ba45c78335819b60cde05cb01a280d300d5f06b381a181a5e1ce223af8cd885aa08fb743ee26218912e045508732afc00db286da46cf01b401b9c4b85235e211c40950095a904f0a3b02e4a2459094c0478479f040042eb2327d92648c1704bf025fc09820ec643bc324e40ca88d9646cba366d19ac066c033801a601a6e0d0f63eb4b69249b87e085bd016f876bc1f691f3c8b7a96af4b6264be87eca5ab92d791f2c4b3b96a54b5b07ef92cee59fd2d611e1e49321f7d4b3296a507c003ed23e795af64b2a63494b4e43bd03e6d92643e1a967e8f06249903ced84ec86060868a654032aa0d6f466b0359c8ebe33620c66482183c501f810ee2b33c8b210f8f259901e280fb407e047a323d698b20897b963b040042eb32c9115ac0ad707cf2b5ec160e86a546a7a335819bc0d960364c1e684bd92c851e0d24ca0efc07a8479db09d90c0cb7d2931a858107ebcb1882d8485b83f621fa496024b0b2586839e808008f8f257fa205c961322061c9e074695ff073603aa4aff8298029ec14ee0744474da12e40b7c483581390740075f03e3c9566896e04b7812e0097204ba02ac82adc157412ad434221a150d0c8d0f466b019b019b60670033b034981afe0678034a81ae41b364adf45ad017501f4e0fd625674a15a56392b691f4e0fd62567335fa569a15a80fb007d243b521f410b6129121fac4ace250aa1f5094eaaf021df40ec64fe883b9d1dfe8a7b028cbed382002175927e80fa7255a225fc09800efa07878203c1d8c9fd103c0a3b9d116e0a7b028c814187ff61dd621a2db32949c4aa6478301f5095560fa725398cd8a380c16f81db68a7b07eb03e9e3ff43c1895380fa725508dc5a55051a940fa80fd6076da29ee3ff4164894de0fa72539a16f00fa84a91430303b6d14f60fd68f6f0c9f5b6a8fa359266ca75076f91ff90a60149f5f14018c50cc004004248a327d0ca8bebf46cb2365d084c0cd60336010310cf20cfe0417823dd095c119214f60fd68ffd1f8c47d38434524bf1d7e090805be029c129a50c0c0fa76691049142eb2f69d7b8805d905db929500baa9e314f098335828f4868006c3836380960095e064b21579122c851e18df06b659110337892a806c20c630c4763dd0b5702d602d680b5c0fa707eb12904948a8a7b1db707d490d928f1053d8146642dc16f80a700f060248b270c942a4a36449302e68520849f30abd049142eb2327d126eca166505a153818f6055e45478152090a0c842466b0198019de068c034801a501ade48454279043445d2488f6243d81b2109b88cdb05d781b0492f6317e93ac327e0d0886864687a335819b6067006bf836380d720d9b90ed0491464fb27e5181c06090868a77911ade86b9466b0336c0d0c0b9a049ba1988197e055e4547c8508248b27000abcc9e4449302e68092285d6464fa19511b2c86cc466b0336c12bc06801d5a32021122c8baf028f3f588248a327d93b08a8f049ba1a110d0a8cd60336036380d6431e20c950c9f64ea88d6c32a4327d93a28cd6065fc850820021245193e867e0342024dd129e0cbf167921b290ce00d07048b326f0246434ed1a7cc9941a7f0c9f45570a4100cc526ee084c11f209228c9f432a236591b2e86cc46cda33580cd80cdb033801a000d140d8e0363120211a1e064a449bb268d0c6c08e6242c90215293c17597eb08baf18ff040145d722b680adc07d1479d2115473049362167d0d67435aa1ad919ac0cdb066f035bc1b2c06c80361487687eb9255892b0495c07c7926000f1407da03f023ed81fbe493164af4960a4be925f1182e3eea16f43eea92ea3eea0c389eae46bda31e80cd80d8f0c950b5b0783010010bacc932456b02b5c080a040818d22e9c40d4a8d4e466b0336c0d6a1e3142eaa15680a6c188f929907e045adc93b85bd829ec3b8c1e100faa0fbb649907ee82002205a4a8410010813254e316c327e0814073864990e8682002205c1d5cc9320ec30f9e4f182c6910d4a86a646a72353d19ac066c066d833781b2c0d27036201ad40d923dd80bab07da246c07e082a7031ec90ec2dec3b8c2eb90c000bff08631ee68fef0b5b8bf7491c425d016b8924c3eea3910a05a46e3a4694e3b474ec38ec165575054918246c21fb11d6e491d1f6203b6d1e7e8a2f69f10b0642954917648ca2d6c7dd43ee916f723620a32491103f623b6d12f634fa1e7f04004248b23290b240b5a061b887480fd8c8da1a09923a191b0c8ec4303072d50b040eb706b7a1ae51aec8cd6066d819c01aac068603548337c163e0b2f42cca1720089c093742062256c084845981db713c0076da25ec1d6efaaa1dae8eae04bd845540920891f64700f6d637fc10050c0c04f04278a21780842595a0b78202c62c821818181e060a0e5aa35bd0d728cd6066d834981a760d5f06b381a1a2fc522a10b5848c643033947a456322f80ed887e444bd817042caa25ef8bf348bc2457c590860781828396a8d6f435ca335819b60d26069d8357c1ace068622fc216f01db6897b74e10ed747dba25ec4058e9c29130489b644f22d6c8b2085bc03f623b6d38ec897b3a7707e047dbaccb43ee5221516b648868b210606912b0fb745af87dca442a2d6c181e060a0e5aa35bd0d728cd6066d834981a760d5f06b381a188bf085bc8b4907e0476ba3edd86d81f720b0247fe45ab816b016b521b27b4d209a08008c470c6eac7b9085222de0bac8c9f574924344192c8654463d032f8177c85e918bf4865487ba1c410da40dc7028c84bb5ed3414640fc4c85b0fcb0dd746ed236780da406ce0371036da35941005903c2eba08008d9643662949d19ac0cdb04cb01a0019b45d161b0e0d8e0325219250c1231be175c8af702be01791905612531c3d0696069b0146852bd20e119ac0d8e174921ae10d74866c066f034dc1a5f20da0d2c0d36028d0a5683402341d19ac067006b7836580d9410d11678b056032541005175c8ae70573119696ee84a58200a2eb99042c805240f079e879f2655432a0635651fc2db414899205d09e08ae7057311f68200a2eb951fc2db41489813c5901a058c457b815f0ab1437fd4f5886d204bd036d9cf841ae40d9010d159e319550ca8061597de720020b803b6e11ac88bf31b5461f233e91ced0b24476b42de11ede3eec327d8fe206304319218240cc11f960c3447ed23f2a43463f3c35bd0d728cd6066d819e40d0cfaae193e86600c630c9f432a277911b2c8c0e066b1184c0cf2faae8fb02bc0475b8cced0b4271f6186e061a23dcaaf01191c1bd042fb03cfd8d621655051791f1016348afb08cd0b4f409e291c106eda568dd42d1ef409e2b6d944cf0267c1c3cb9890aed0bae46eba376d8f706f821d6f185217ccce26090847a963d90146466ca1f960b420eb70e192359d0d6a8cd6066d835bc1abc6fc66daa34111f46b1e910b4272260800c78863c383adc8efc861a095a818c51afe86c04360a36193dcc8cd603360336c0ce006a80f8f2355c0ce8067c058f8213810fe844a235d02e982cc51e191d6f1db229423ee10e4403d591e7e9d3b0e30244de383c18c91afe86c046c3233580cd8067003540355c0cf80b1f1efa010013dcc840c421281191112e4dbe8c147c328e9e8eb723ad11d891ace8cd606b7843447d051d828ebe34c323638edb8868a1824181c06b94809bdb6824211d540baa85c819a43341864fa359d19ac068406cb0c7e432a4d0448c2605d542e411cf48e8ebe82475bbda79f46a3adc092289375a0b84dbd12be0632466b02cb89f1c12101d6edb221d6f1ce640b51bca8d9e37162380216848e0285bc1ca3814648e38076c43b2aaf012caa472446eba376d1b3c0da7038f038e82382ea16175c84f14278271806db2899f0cc82301cd4bd1c653910add91e7f04924885074ec1e7e99502383a1b391b3e8d9e036801b781bae06d8048fa718008fc08ff04631a808200a12496db28ddb46d381b80e984e51e1abd1baa37d412497ceeb983424e01299f3750d5d0b780f3f43f121f95145e0b5e234dc6ef96c6274ec159eea7a0b1c8b1b457302bdc0af85b366d9446e756768edb876db1b61641486fe4380236781b4e06ce037101b80391029170ffe83ded74a23d9e64148f56437f21c051b3c06d50367038780ddc725e8d831a920dbc86e046cf0369c0d9c0e1e06ed9c97a3628b6303f642b38159e1d3b1d4f07ec9676814640fc4897b74bd227c32b305225a0c0a468200210680838119a0a3205b115da041f437b412ed74a50bae432821bf90e00c69346cf0369c159e0e1e038f038e8401c327a0b7d1a828d2c85bc076da98410a7006090607059315b08c9de0dfc870146cf01b540d9cdb6e8d28b3481db7467f0fd90bae437f21c010e028d9e06d381b541b740709070b838780e3c0e3a037702d9c23820c9e4278a13c1411c812e2caa37000fc5049144b7025bc097004b9055b82ae88c6ec65c049ba1a1919b606b9086883b6d8cc2a02c028c8cd9422aa293203f4272f50c580c370ccf03d1938c03d6a4058465d03f2214656c641465d2f410010922846c046d81d110a32465303ac21701d2f5191521a28d6f466b01a600b80336508aa81d69398e84f1461b8131483623a5a080287614fd90d04c39da11d5048fa1d69398e84f0430d0217837a085f623d30eb70248a24dd7b6a188243422343d25540cd60338014641afe0d9b09f10b1147dc24621631187e9869ec7f8e3c4485bc6737076c5f69876583030309c8bf845ff630b212e40e883db5147a876ca30a2ccbc3a24dc5876dc1a110d0c8d0f466b0336c0ce00d7f035c8366db66410010b242c6b083fa30dc0898378246bfa106819ac0d6f276f077143b0812e5b8b4b3b5f6842de8182f16423a76ea0a0922c5db44b7025bc097004b9055b917618bb8459142002124508800441044301c900e500e66039f0b5e538be0726428c90e8513ee85c1061b8e9c039d51768248d17542eac1cd80ea824de09228e5603a48937a2cb039e809228c9f42e4a249c12ac333c0ef22d30c0cc40b9702af214c00f900401424921f508b7e882704a303afe2d341005175cc5b5426101ca81e1c0ee64763a1e0975ac1e020ca0c5a9432c81d041d7e0fdf47e3a1e591f9c8edf44bd814661ab41fa81cf645a44feea7cc0dfb516791db68f27502d01f898b321f960fd087714797a1f9112f6051974b5205a0e9dbe9a8248a17203bc88b9a073d03adc49bd12d50ab80aba0557815681cf40eb7227e843188aa48f8f02eb2327d8aae93c0099f0a4580baab94722b8818c53de406600f7422fd886aa06544583a365919ac06a15233049142eb235fd0d8086c1466b019b019b60cef034801a501ade188f069381a881a9c0bbe548c90dc5160e8bfb1f6c22fd813cc850944afba30a1aba7bc91afe98b0466b44b9a29d9153486aeb411227185d58248a327d0928092f0329114f00c64863162943150119ac06a506b39cee82eb21ac41ade434a177d45330bad049142eb2327d8a4084940497819488a548d7f4360a335819b606b106b783538177cc34b0b0d0631483f9148d19ac0d5f06b3817242eac17590d620d6f253513c00f8604cf80baab9470fa3a10010bac8d7f436021b0519ac066c066d833bc0d20069406b78623c1a4e06a206a702ef986e28586458722fd817f60578020f0107009f289e65921822dc284c12450bac8c9f45d79138452e810c602eab1391186c44b0431922a181afe86c04360a7bf819ac066c066d8623c19dc0d2706a71131858743e3c89728cd6555144c2461b018c91afe86c04360a1b0919ac066c066d833780cd40d4706770349c1a9c06b6148b043180baa8f8f0248a1759728e188f148d82c1d17b40570027e212a8228512e11afe86c2466b033780d6c10c602eaa3e3c311f0d5e317207e907c7c3578248a327d86280b8707c7c4a982eb230d80c6491354360a2f6819b68f420bacc349428881448144c0a27055d90f91175e07c80793b121540cc4499891f0bae61ba06508200a2eb90984098604c381ca80e900f0e03ba300f03bb410050924897b22082105008dc08de04a303afc86d61d8a88f6447d223f911e01dac074588ef0724039b4477846b81d5223bc1ca01d1c0ec762354448a2342327d1cf4446a604e21a010d048cd6066d836580d820654433018918c5426008c5c511950a7c44580ee34456222f83b7c0ee2876547274459a22c311701cf511220e4a0ebe074b2c792229c3a180ec311220e7c0eba22240ede82493112c1dbe076643b2a1db139cc2d8a887d442b222423afa222510ec3170318b58eea903874b273985b14049243a621d61327ac430445f1e66864fb102519ac068006af8359c0baa8b9702e4a19512754b61a08028492445d822f8883a12960802849243a00396d0e58873a422a873985b1408ce445d822f8094a8a97220d22678234f0f5a69cc2b8d450b8285809dc8dda4fca21b48199e0dfa3cb707d4073d83c1c0fd887ea079fa3f59a7d419a80d0829038289040161fc0bae8200a124908240826022201114111c07410743a39d91cb4c3730e7904c204c30261c1e1c077443c021dd90f04846075bf065047d781f640fa28f4f47d330d8174788c4f0f3e86d9823043e2a1ce90f261e6c12495b142d8b04672129508a40aa721eb2375d3f288d9e0627b4eb8200a718138ec8c1f030901c4963c686d504df2027873d03adc1db6c381193f20660783c3b08200a3ae81d7c076143a623a595be89ce616c5071d9183e0612070f21c491b3c06d5036b01b981bae0e0f036a0b77828e8c78e0f90097b03ea039ec1e4e87ea03f623f580b8234fa0e9d845540f309c760b2a9c97839f01d001d0cb4fa0e59040142492209c082808d70237023780e480ebf03b123a5d1d34874a429f10e0d12f6091a436f21b811b3c0da7070f0376c38ec125744cf9bea864fa1d1586f4a903466d2c77519b61ee84366129b82eb2c62d82889ee845fb07bd83424185a1b6c14f816bed7e20800840c42b9015e0583cd3b03d1425ee1ab424690b82d04e097212ad43a2a343d14fc067006cd8b11427c4d37e08028bae456d815b80fa28f3a47a7a3e990a2afb0a6e2d0c660b82e96a0bac8c9f4352a353919ac0cdb06b7836580d821ef4177d0aef1737062144f9434146bfa33580d080e7a075b84ab43c7c62c20c648631473d10cbd86768eb77b6b05d6464fa3adc255a86854e0e84aa86452066c1efca35f8175e77e23de40c9f49ac212451b2c8d974366233580cd80cdb03400357c1ace06b2066d017550b92892604938b6188632b94744f934f41b0da3b581d8e07456c0104004248a1759191c4276216821268126c0806020310bc80c948d8e46c7a1b210d928cd603360336c19bc0d6f035f036580d4406c106a7818c90c6293e216228d05483ca8baf0f09862582eb2327d85b88d7f436021b0519ac066c066d8351c1ade0d960362035380d900c9660ac0195118de93f0063d02f5df66c1759193e86324318a32f80bf40c9f432a277911b2c98b9061b1e3282eb30a5c0c948c96486310b143e5c9c3d469da1a79853a34fe0800849142eb2327d12de04b8215121260101c42b60319218c50bd20cbe02fd1de482eb235fd0d8086c1466b019b019b60d4706b7836580d880d4e20ac0aaed18f40c6f42f482f5c160e9cc00af50f8f0956af6d40d0892aa3c650cd60336033781ade06c403613dcf8248a327d1b1c8d8f436421b2519ac066c066d833780d080d4706b7836580d440d3e03608353c0c648631613c22e1c1f1e040042eb2d054255a93e2040390795175f056e387a10c63e5d0511028902898144e0514055d81560156c055c208a907d484a2424c446b81c900ea40ebb0757a1d2982f6c240066b019290cd40684036421b2919b60670035a8341c0baaadbe09f810554311e34df0e8b044003928399c1cfc418f0e73423e612321e181f5c07a060f8079487c7909000f228efe07cf907c079dd03413ac505ee08028bae4325236391b1e86c84364a1b2919ac066c066d833780ce0066a03420351c1b2c0d7b035a81b040cea0d4f0683843180baa87d42108a1308130c0987039403a381dee0f0e077f21dd10eec93f00c478b6f80f0487804763a118012f6eb7e1f1e41f8610481ce00fbc0eae03d4306b879dc39e808008491464fa19510cc00b9720b0a3179311e8595023602368100e080e05872245843dc39580e92417e0f230a7f073301d440f94418f1f0f0f8f073d107850d008d07466b019c01b2c06ca08631034032541759177c857205fb0b078200212450bacc1af42360236811b60499075d0201c101c0eae43a630271122c0a7b04bd906f583800c966068236590d988cd6066d833980d4a06b9043d81619161c85fc05eb8bbe86c7233581b2d03420c948d8e46c7a33580cd80d36034c8295c1d3c84de08c921314099c0a3e1d3741901f75064a46c72363d0d908cd603360336c0d2c0d3606cb01a640d600d7b035a81b040baa93f00c4781f711f6ea9132099014680f628a770267013b9135c04de052b0f7783f4905ed19ac0d4706cb103400c948d8f436421b250cd80cdb066f035ec0d6a06c106a78175527e0188f20b093db82eb2327d0d4a0d7f06c3836380c948c96465f819510d988cdb035c9059d0c6c0bbe4876017f018bc9cd53d5d05d65fad831bd7d9605e90c5c0c5e82eb2327d8162866005d7831790bd40b07548d8b0e82eb2327d0c6cbaf608008a7b053b814e482528cd6033501a101b2c4142548181231122ec14443df21ed111ed045a5c022e106317076e0a4fa3b3982588d8f4364219b019b606990358035ec0d6a06c102eaa4fc0311e05d6464fa195181628baf031b40bb864fa192918f61952193e8d6706c7043180c948c96465f819510d988d9b466d819c019b40d0f16df0527d1d9c863e031b1de48473840c864fb04291ade86b9466b0336c1b1c06cc086301929197e7122218c406d46c72363d0d9086ca466b019b019b60670033501a301a6c06b106cb033b81a2c069906ab81ac01af606b503608341c0baa8b8f078383c9d819c07c807c781f501e7e8eb7206c0fce881be988f439201cf80e800e5b5ffd40af85d72194127e0075c03f50fdf90c2ccff20ac00ac703ae039ec0ca0c0d1432cbef283f53ef3864fa32fc32a415940acc0562053d829dc0a72409c03e410210812e0f5642eb302b481688baf073d0623c27e00f674248a17590b9298b802540317917ac291a1cf4188f09eda327d0cc043e6242c13f01cef05d6464fa18d40ca8865e033002e5c18bc861902f481871311e873e03a0039dd7da4ac2d242d04004248a11b011b409160e8904004248a1759193e8542039901d400f5c87b843b42295914ae88f602062137111ce0baf051f27388246412450bac8c9f465f901bc55768542039901250125e07ae451fa17255aa6899705eb02f68113e0b9b462f216882ccc327d7ea21952092485d6432821929192c863c031a901250a88054503be01f081f2e0f1e43d323cdd80b08a77029c83d7966c61ee60bacc02e07af218d8177c863e03dca137814b686f9437d236780da00dd7070fbecc8200a2eb9805e84c204c30261c0e540748078701dd11dcc8776601a013b91bae86ec46cf01b40762886f2054bab8d82eb229dc0a720eef59b1877983ae40259092213381bde86f846cf01b401c3c06ec087b92578793a1fa80fa83f241f9d0fd501fac3ee11ff383e3c80323d5a0da8e8620bac8c9f600001cb01d2c0799431b02ef918f405fa031f019510f348d9642a8813787db60cd60e4621d951b3c31e1436c86008242c3cfa7da63fed1fa30fd387fea92164fd82409d184c061004ed91bd82eb2ffbd0c6c0bbe431f0fe243de43d9930041eca0aa204de16bba7231184c06105a7f0a3a07c781001092285d65fe7a1104110e0e5b4396213387da61027039d248581ceebfd142f482f5c27e08599466b0d5682eb2fd645df417597eb60bbe42f2817a47efa3fa05fd62154409bc3fb01fdca1340208e8d9e036c8375c242c2d12479f2a3d430041e7a204e04ee490b0375d1e7c8d9e0c9107f01187e317a099c054a1f698409dfb5c12490f3084ce1f698409c0f52980203d5216c011ac846a4453a7ae85d72fe400f3084ce02a50fb4c46b0102703d4a13b924ae9802030001ea9202405b06def3f8803cd213387da6102703de2485830043dea193e8c7b032a2365919ac0d7f062f262e130040f3f5f6987e2820021245193e88da046d83a590e9884ce02a50fb4c204e3f6b11ac03a7909dc8c7b04d7070c032a4154409bc04ee46eba1bb11bb48d9e036801b480d9c0de7070f01bc81c5c0dfa169c856982eb22ebc18f40c9f4637a19513ac4361e14ee05391fa5a17590f5cb3630f7105d6472f2cd8c3984fd0d0bac85fa05df218d87b3c17591d36b3631d3d05d65f9d82ef90c6c05e907ada317918f65f120c7c3dee08028492422201114088c0741072d21cb9119c86d9436d236780da00de7070f01bc821ee1a84455f815880a1c89da09fd0401424921759193e85600563815947de884440222811181cce0741072d21cb97dfc3f04451d018d8177c8c7a031f019510e628d96426f0335839188d7f06cf031790de2b2f640c88e5f487ba13381c3c9ded09fd05d6461f817e8143e8bbe437a218d80da02064470f90f79f793ee296ec92ed85d721941185c061803d121eb125da86e246e3264f11b3c06d0037881bd0203889db143d12ed43712371d5bb20d9e03690b73c3cc417007da0342f38510400420c820bc27cc17006f30718651ea67620ca08e3e642d3798487ba46f8e44415e8583c43dce14417590bd20bd7148f0c5e85138f2786b381a19edb47c312780a45a08c00b5f1d66bb2582eb2327d0ca89d5906cb2365d19ac066c06bf834dc0d6406324318a1868177c8bf702fd0793c296417380c822dbe3e30119a0fd88a7e0e9d8fa881e4e85191a02a739879fc1001186e37755f488256c081884240793a10050a3234131cfb871d82290049055f921084278c2b7c089cde0a1d368a8e74b93e8b42423e819f3ba3addb8b41a010d048cd6066d835bc1b2c06c16d991f650fd93e7d424921c941276e62a1d6e04925cc5224e80fa80f077aaf0ed7472701d100e8a0ec7076b3a3b8793a29bc7c5ef9b60978e816193ebe3d0319218c50cc00e7a1f2503adc7c74b98a4253012450bac8c9f432a2f7e526de8d9746cda2ebc0bd20bd6066b019b00ce00d1b06c7035f80d8c0d0f1edba63d9126e89af02e6062582eb2327d186c065454af236590bf40bf7066b0ddac1b0e0d8e0637864886bfa33581cf4f8ce1dae8e4e03a281da41dbc0ec7076b3da9875b84dbd094c398a1db73e2b4248a24b8450af7221d6e2cd3513b136a8200212450bac8c9f46bfa1b010d8286c246c3233580cd80cdb066f019c019de067e034601a400d280696069b036580d8806c8069f819f00ca8866205cb82e680cc00cbf09b7a15790c9085480547812a409e40c6f428d0119908c8b41c45d781094399cf7320c38ab374f57235ed0c40e59e5bb871fa7be2860c1e4f10c60f97215680a700a6f029b039580e9207645ed38d3d1271a05d54fbd233581ade0d960950a1b010d82866c066d8349c0d8806c80248a1759193e8654593ba32fc09540c8f5d2a0c6f8319218c50bd243b208008a0e4284210a44dd41001092284410221046492b88d3b8200a1241275c86de437022b9c1b3c0da7036701c00082c857c16370a6f4df92d520bab3db2255b0a2605138f17834221a191a1e8cd6066d819c01afe06b906cdbb248f97216f1d1942d68fc6410050924a8f1087ba1f851c3c87104389236780da406d5036c8371c0da8046a446b21178117e4762080291a9175d098f061b013a518be8a0609f5136a59a905d64311014140a080bbe44c7813e9243e13a60bac8c9f434221a191a1e8cd6066d819c01afe3d5b435c8366c09b0065445df2311c186c317e09228c9f454d026bc76403d5b466b019a80d280696069b03658760e851a1d82a347919b60d3e02af21520126e865442570311c284c346c1a760d7f1d9084e99d1d8fba8fb23a32864fa9ac4e3cc15900acc0abf02b1029e814ec0a7e076dadc5975980b5702d602d681fac3c8a5e9b83e980fc287dc5e9c0486013ce8dde46efa36780da40b7f576f0b7f57693ce75e9983dd87a601ef27a5807b003d92f23409e889e75e8121259e0e0f48413ce8dde46cf01b647a441033090b0ed803cf44859dc6c1005175cbcfc44ad8f41115b4056e0208817840fa28455046b212490ca086d9436d236780da006e206ef01c780e0804a5427a22cf908c005ca0ef62313c65b4f3f811ac86d946cf03878212abf1231b4845257d70491449ba2398151e3cef1e4ea13200992123504eb2484d1a36854e28330c9f49bba19a919b48cd6066d834ec0d989aca09228c9f47dba1ec51eee8f9f1e0e0f23908aa3cd349bba19a919b48cd6066d834ec0d98221f049ba2a3d3594f2e5094c3ccd0234a6219772eec9a0db286da46cf01b401c3c071e03790f310772e275e175c86504262813240a048c3b030f01791196c85f6032f1de48248a1249175c86505d8f8f2490db28d9e0371037781c3c071e0252a13d112b60937447302a3c793a84c50281230ec0c3c05e4465b231380ba006403d0d09d74347234791a3e866c066d833780d320d3e0683092d851f4124908d2a125045f912f84f3a37791b3c06d920673bcf1e2c83edd0fb887b147bba3e7c78da0f3b42630eb60776a87a844730f1c926ee9033433521b6519ac0d9e068d8ec51135ca3ca080089d75d722346d7810347e09ea04551d8f814010c3c04924328240cd57e006d94252a367812b608bf06f381c7878280cb643d42313c50fcf00509ea3c5307d301f8516feaefa175cbc4e5e1881ec078961eca175c8f7603de211547644bb1f0280218640be4049245d729eb057e028fe15df2ec95094a909502f2216f00db288bf057b8b63d1b3c058c461f81c18166e16a608028bae53d60f0a515b40adb058ba325c2c64124957e004a544ad822fc7828046a436ca36780d9c06ea070f02dfddebc1a110d0c8cd6066d8346c19b41c0449bbabac8248a26bc75948a8f049ba7c790d0c8cd6066d8346c19b4137713ad0cd6066f022680cd40d060206223d8244c1005175c8f7b5dfc22b6815b60fa653d602dfc58bcefc816fe3bd15dda81e7977883cfa77d6079e479f29eb051fc2db405bfabad82a40eb2816fe3bdf03f0a1ea9576808d6423522298117c08bb57e527ac1ded236780db210336bbd06ce03750387857f0abad057b815f00f5284e4763507b25de20f66824921270094c26111db68ee2976563bc307bb03de90f78abb420673ba5046b21b651b6c8d9e036901b381c3c0dff1ddb2eed41e742bad0f3d07b0774d0a8e02630eb6077603b9776531377421c819a919b48cd6066d819d81a4c06910228126895d687b28200a115008a2079e43d921f850fa23ad803d4a1180242cabff436ca15f09ca412451a368d1f466b033780d080d06049ba11e8174e245e1e7487b05d6c0f4f87dba1f710f628f7747cf811507702bad81d958f3b85d7219410f50988616e521b650db48d9e03680379c1c3c071e03910287d189c0c4f02f2232d90c7005ca551b04015daa0eda01f6ebb3f1e773b5f1cf8011a90f3c87bc43d921f8508c03ad80f530bae436d236d90da006d20374837fc09a8861102fa058e854d9c79845383ee908028bae446b21b650db48db646cf01b400da40e1e037481bc81bfe125842f901355103e0846084a858e83ee21ec51eee84541d6c01ea1310c2dca436ca1b691b3c06d003750379c0dd23ae5450fa269d189c040d09c908a708d208d684eb2275d098cae4e135e275a16be485e16b43ad331053b1f75cd3b170abd09af762504924378aacf51b3c08bf391b0a2e1d8a246e890b4263c09f012b518bf0492437111c3834221a150d0c8cd603360336c1a360d37066d034b80a34ec160d2c0d365b97040044eb273740a549e4902133883820021318151c055e469da1a791a7c8cd603360336c0cd40d27034c81b101a3c09d74e66810310830082f0523213f1186c31ba16b613c05bab045509fd04604a3904c605470275d1a36926c0d1d0492422a884950db291a446cf0127089542a68135e4a2212f60b5f028cb7359a0a86328933a29b85d3e8d76491713779cbe85a985ad821e971e426bc1534484e7134e5f209248e1e470fa1c41745ea8fe46cf01b400da4045e056701bf81c1c0dc70467a2c5d08a8059c132184a58200233e80d000d3b06c70245d122c855e420c011d10a3c1de443048c9682492adf0421884a549768367873e08e360567a02985d72194167caac15436f21b8538b68afa06cf01b540bc8871e071d818e0cabcea1d0ad01c88437121b951b3c06d5071b01c81c2342eb9403219420ca09a865c229be08200a2eb9525e340542482247d0dc48dc64ded223fc1b3c06d005df810591bae0dd602109265825d18c183e4074ec22aa3a5a1d2ea181874bc0fd607dd21834182e0f2743f62e7dc680ab4130278ae174ded416c499fc3c19d2dc131851f4e51c3f2c124916be10e65ca0a127008a8e7fa186c05ec09f928e408030a9a38f334f445bd01fb10fc4ba4345af812491e7e87c8022a840cd73fc849c72830f3f43f2a1f206dbe2dd51a030f279b6f87e585af9215824921604746a3a32449f0e61476f41249093c39850ed33a271db710955ec1324408010401470f21c491b3c06d5037f01b50259e2c5e0924897b1cc221270094c3a051d0b83f5874368564053d829f9d054e86474203cfe0b621f8a0a30dbde0b2436f91d070e8191f9c87a242d801460114ee7fa0ac80a7b053f03f5874102bd568c905921b7c8e1c9bcac1245255413c0049badb281e0e398e73df08d646db21b481b7e0490448fa23fd9f6c10050a3234130e3b01241123e965557b3045431a10fba5cdb216486df20c37083fa35fd0d808cd6033601a500d500d9606ab82c7c73a68fd603ea01f956f2a85b01cde214641e4e8a6f029a014c856663dee1fac379542002327d0fa807e542d80e6f10a320a2e0793a3d5959a88a9e16ee015790818b835427b02138131e12b518f706548200ae6dd21eeb979420691549c080f2787eb0e6940fc4845402d881f50734c0f564517023593bb0910a0e8a8cfb511761db670cd3417257707e2422a016c4732e07d403f6214d814de0a6707b3a3c9d1ef68519147aadd483ea0aed072e208d642482146408ec0f27429a0f678298029ec0a78053a70cd0f07730b0d9e1bf70a2e242d0af61c490b17873d81d700fd4e59a0a301218422a81b6933482cfa23741c1a08029edd09ca8b1b8200a442821ee846a438921178efac23f811f6afca0dbc86e046cf0369c0d9c0e1e03802bad86db81b7811de1242226418c60f900401424922eb912f63949456d02b6c15bc0f9f5ca682c5d0dfc8dff5c49236780da4056403710385c1b6c046a4252a12d008fc16e20b6205b003e8adbe47d34e1c572743eea0bac99220319218c538200c3622170492436ca36d91b3c06d20371036fc9e5c3f58711439361bcc0f27820021759175c84e6166a2e3c915f40589057b02bec161e390b42980159014fc053c029d048150bca0bdb1c87a20b8710684251c8881f910fc287b243de2e03c3d52b3865a322335871580d6f088593d984530a1e046b410056f0604165c5806ce8200a2eb93a76389202f222f7c17b613d34200220b871068425042701f89675e88a6081f8a1e011ac8a2e1c7aa14d1bb5c3d1d1ecc862427b30401424922eb971b285300537874ec7124388042d882c5d17bc0ae71bc18247d0dbc8d9e0367036bc0dc404164252a22e8086286000bc90401424922eb97116389d1bc18e2f0123e86de46cf01b381b5e06e2020b21295117438884218a346d1a3cab5603000335819b633af1c21836580d8213e20fc30bae42b2014f00a7438a503f124e18162e8bde0902a2ff856d08d9e06db81b7811de246e0dfc8dff46cf01b480d9c06e206db36f782d8816c00fc887b243de21f853d529925670d389642b201f890b620ae704530cf7046b4e2480fc485b105738b17824921bf90e008d9e06d381b880dc04f2e14fcb0560b2436f970e50424045d04935710689ae39bb040042062456821f410053a7610951446a2bd80b60379746cf01b780dfc091f424822c5d0844de0e705c1f961fac385f4298029ec0a78053a07dd2e1a070881f8a0b2433af47bda3d9d1e4e9ea95bb5a30d809b4a57a3a76385b1f75091f426937839c2201f89175c85b11c2a041f4338e2c6e092486fe46ffa1c0127948d9e03690369c276206e206db01b80119e9336094b293b0ca11b2d193d36f96f210401424921b380dc40dcf070b81c68082c84a545cf074ad16ec855502a906468200235fd0d828cd6066d819a81a3c7b6a0fa80f070200a1249175c8c571c09211b811bc04700757a246d0b600af6036f21b811b3c0da7070b838780e00071602dd243dc212a0b1745ff02f7830a4de6909cc380c59a9040049e00a471bb5c10011f7485b0057b0df19105c37e0160a81fb114de37e7428c028b81e7e8f5655ab04f0020feb7754206235fd0d808a9e04270733519ac066c09498263c0d500d6f06cb01a880abc8571058f827bcf6c4df2d1b3c070202c80a08108a204753baf0bae462b8159014fc37cb46cf01c080e0c059014102114411ac8db64369037fc0e2a0b1745ef01851172c05fe169f0401436c81bf811ac8420162f0bae5bd5229f80a7437bc46cf037ec0dfc0b1745ef05768200a2eb90d9c0702038301c241c2e071a09aba10590b200b6702e7023fc08bc12f642dd217f8323412456f448518079fa41fd6eea8d7f449318a98200a2eb9211a0416447f8117824928600249b0f2747dd229ed49b41c080b20a0826f203eea196c85ce0322818986674dd081e0e040142492de1108880445072721cf112f605b016fa88cf83e4377f847fb36d831927b312ce035fe1db6897b1bb481f500802b76303f2a16c03dba336c4b3704914955041fd186e093746bfa1720113c0cd615ac1ed995ab01318274c10050924846e046f03ad96e30246e0ac805181b8d010011e4e87e5479fab3512780107f461b835fd0d808cd6033601aa01aae0b1f16ee010310848040152cda2bd80dfc87005356236781b4e06ce03700105908ea12420f90040145d72dcad0984072a03a403b1d0f048a7b028c825ec0b60125746eba37691bb68d9e03690369c0dc40db6037010868200a12496e428445072721cf10a32097b02d80b7d4235414640fa80edb453d825ec6e34291d0fcb0eb64dfb24eb12cdc14659b2c12106d9085bc05bd816f86b5a84e61b7c2168467c40fd6078381fa81f7487c815e0214f8184e07d41367239ec2caa0401428c81d700b6226cd12f789b3d3d5c1649635cc9f5b7a4124911aca85b2f950fd607838dbbc1d0e07ce6dc9053e1b75ada54184edba61cf636e807c3b6e383ea01f200eb805195ce307ec58b501f500eb8333b1f75066a466d2335819b6d0de1c3c06ee0200a2eb909e0a70109e3066a466d2337d19ac0cdb0338035fc0d980d7603192d054318c34ed267834fe193eb6ab42c90d04458d605d5599781720172c34170318a41fc3de40660032a21b3119b60cda19952139864fa36b003ae039edb574b9c166423efa1f74b32b0783b34199970d911267c12aa02eaa4f006c94364b07eb0d91c6b5a84e603ae014646d28a4991b4a8da39184e07ce078b03ed9b364a30039cc39ec64fa368e5b4621df00f84d9f61f3e0efe6cfb040145d723c1c6cfa8ada056d81f451f4c8b5f02c6237fd4f5886d204bd011508aecc9f46cd88f8e43e723e1d0a7c0c27193c21bf90e028d9e036a81b381c3c06ee0e4b8cbac3d34d9840fc08fb743ee214f851fc1c7616da0a44c392e33030f510c9f5b2681f910fd0a8f516da0a3f8522631f916dc03dbd0a6a0a8e0f1f2195119ac0d97469d819b06434157a184e261166ab13603e1929030fa3ad67dab0412450b9835c9126f35ff1b1d8d8f06b580e57078ba1d281dccd7aa0a32d8c208028bae456d02b6c0adc0e6f03ab01f081f5e07d15b068f3a879fa1005175cb61d426102618130e0780477f23c596642053e022a8277d36b08dda456381b481b6c48620eb8d86a3508819e69e81d9608028bae5b0022b6815b6056e073783be80f840faf03e8ad83469e83b5a0908332e1aff83ed91f3e8518022a816c46c028c2702c6295b9a514d6b03c8439edaf54d7f568e4a40e6b3e35725ab0033581adea7d6175c8468436ca36d91b3c06d20383038781bb41c760278264dd180c06040b5305186bcb35991a7a01d916960aaea0bacb4fc07830d655175e0edb599735dd890b07a982eb2327d6b9eb3e20c91017550c648631433002d1c0bd41df205838d72593bcd6a81fac07c81ad6a13980fd4d7160922892602530a3d1890cd70c6b7a18c61afe98b0466b0c6785cf085303c7d35b959110c6784c22ba32193e85d54330079f11b2e8d9b4336019c01afc0d0f0312ac67999d43c9d6696a27466cf0c9f5acfaa40d19ae8cda58eea19b019b60d7e03660b114efc4a5d0554c05d54fa3ab3d1268e1b0669fe05d546b3a732190a417596a0435711ab9233580cd40d6f06cb02ef96ae83580076f03b7c0ed88764555d2cf6868e60771476bab41d5eb4ccb86652079243cb01e541e5e8f2645af8d5d96ac07bd666588b7f67c7076959948f1e86bfb52582730d54d1f2e076943e2accb80f9c853e022a873981f1c8b5f16c5011a108bc35555a92a10011afe86c14ba12335819b60402021d035bc1a9c10f463170f87461398f482eb2d44c0baa8b8f1a810d48c6a4a8d7f4360a335819b6066a034201a401ade1e3e4341013c8177c853005578d4e91dbcb32e1976327d9a962ccb8687e0a6703b623b691d9c8ecf54898133809dc89ae026f044903b34d44165d8076c43b8a3b695b1431e421cd06325a7c863185d7219410c2c0c2f032c83f1d1f9c845505af816811c0e870446cf01b400dc406da3ecd05d646b3aa68835b4d4290fc4ad8a18f20739821cc63560fc887e843f02115451fc0b5f1a76a43dd6d946488172e1eae0c650491593ba249949bc12101e0cd3d239ccd3da3cf67aba39cc1c8802e0b40582e129f19a592b3c169a685301a1f27cb868e680b26642676212f6cff2080286ce06f381059137c14420de286f246cf01b401c3c06ec0e3b04f18200a124908dc08de03aca3a5d1d6c8e9a44bd81460424a9dd512350e7b079fa3c1c0fa8075c1a6507d940fd8b3da6993347303f503c9d0f900a2f07eb0d3083ec41fb23e5cb43f05338d1f80fc48f6747bda1f9512f604ce08732a44c09dc84e1026f01380f0541d701cf6d2ba6958124612f6405e0f9007ea69473422593ba2498095434281a1a8d0e8232425ec0a30b0fe0fa8d26611ac86da436801c10167e8b3e430c82e3c316018ca1e0e346e0200a2eb968f88a7b028c83cfd1ece8fd603f12133812f61155092ba13b90c001c6b081f81fb13e5c8a671a3f03ded0fca905616da04168c9107040c8943c9d5574b3da1a3983f5868c88fba43f12d0583f64b75519b4b1dd466d81b30f3e4d0fc68ae346a453f07ec9a30213980a68346107dd2d1883f143ced0f3c897b675f1e243c910f2747eb014641e7e87e243f621f9512f62d8a21cd049142eb2327d67c4192202eaa18c90c62b27749f821980095009560f3e27ab919ac06cc45eb017a40d300cdb0291229191a5cd0620a6c7cba0a600a7e053d87cb8797c4da96650194568390d7f036613e2833ca19f119ac067006cb036191384375d1bb68d9e06d381b380dc406e053d10cef433c233580cd80d7f06cba27082eaa62c01ace8631466b03658f3e4100108c884664212845c82988a368c548d7f828c2bd682eb27b6c64fc1b795b10a4d20bac8c9f46b3a1ad919ac0cde06b7836580d8406324f6d86318e730a4d45268091f4248210050924847e047f85954e9642eb90ca0861807e3a3f390f5884550873211800db2ab3d06cf014011bce0abe57ed0401424922359211a06d9420b2367808ea72362caa802e588a18c60a30aefa1ace86b6466b033781b2c06c227c50db6484b0b1785379f2e84b702ae8255a868443432343d19ac0cdb03380346c1afe0cda035c8366c674886060318a18c927c412a1061f8b1146764079247e381f850f52b3904517011803c920fb7490b21b651b3c070203830164015ec5f0a675e0f2759c68fba82d883f5867520f3f428c0aef83f643238674a3cfe15ec2d91162f051857ab338c0793a499c0c62863249508b11467209e4903f1210051eac8fba43f2a3cfd145c05b10f6327b745b684b3e0bac89d74f36931a8f249e838cd013e2834327788933c36781b4e0e3a53790d1b034c035e81afe0d8e1800a79f13cf606cc466d8336866ec061c4ef22131809b413a6080085d6431b02f580c909ccd0274a10310a52b61608fcafca0dfc8dff53d6236780da4ba5a19b406b966930a7b04bda91d831b119b860701824172e77920d0886864687a335819b6067006bf81ae41b3610d127c50f27428c83c1c0eb807d403f121f9551fc05b15b37137624cf066a06b78499d994c4345181c0609035ca779119b6068663f307d403e40c9dd3004333b0fd90b7b64112f480fcb0c9f58fc819511b2c8cd606bf818c50c6492b5430d0c48593bc16f80a707cba51fc71da66521e4666420f2749bbacd3864fa19a919b48cd6066d835fc0d98c86e09248bae427301464184e0c26030809264518428c007a323c580f9c0fdf07db0179151ea0e1e438821c4951228d9e036901b540b6006d906e381b5025da288957c10c9f597b8cbad0c0c12bb46bfa33581b2c0654462382e986384c62e16f63208191104aa825768d7f4360a335819b6066a03410a40d67a42e9864ec323318908c9dd65ba85380fc6218300c12322c495a82ab864cec62e0800849142eb2327d172c136f466b098441aac0d7f0c01018c12576a39c0b3d0311c256a947a432a22f3c182c0a9e04af0365d0d98859957380c9f40cd80cdb0227039ec1a6e06c6066d01ae408188c7e19440cacd0a601c7864d526194793a1d700800849142eb2327d26de8cd6130881fb119f40680034c035581afe0630495da8e70188e12b54a3d21951179e0bce02f402a7812bc0d974366216650cd80cdb0227034dc0d8c0cda06970103118fc328803ea0146594342998136e14b2146c32801941214d4ea8411d064fe245a0ef890020f9025ef62410f0e07d781e550fbc85195dbf0b7f4b371cd926df0491464fa30d8256a318b5933a2a78153e065446cda19c01a1ec1ca39508a76029f0f1b99218c9882554063158fc97c482002175964a6b1f945cb81a150d0c866c066d819e00d2a06b905df217e464881426080085d6464fa19513bc88d9746cda17e40cd80670033c01a541a1e0509583a0109445bc12450bac8c9f449304dbd19ac0d7f095da257c173406544ef22365d0bf2066c034a8509864fa34ed1a7e8cd6066f036580d8459c60922ad93590392aa864fa1a111a1e8cd60338035fc1b36c86e193e8d67435b2335819bc0d9603610c7b432a41ac8f27c10050d9c0daf399f0722065d8cb686b3a1ad50d6c8cd6066d833780cd40682067b84d8184541f8942361f9663eeb8360d088686466b0336c1a4c0d3b06bf81ae40abca2fa031828e700a081fd437a1049145cd30728e5aa48bd481c14c00a720a7703bc23bb939528a8f39570a9f141d0512062386318378a1bc91b3c06d00367038780dd89c1639cc4bb6237a13ba197e2e6e1af40d7f06c704e4c62f412450bac8c9f43352335d19b48cd603360336c0d4a0d6706bd035fc0d48068603660175518bc865445cd02e5c126e85c8030e22ebc0bd4291b160f0bae4318a35fd0d8298b0466b0336c0cd40d4e0c910623c3c7c8a6e029c0c639633cb1a0460f8184863482903425f01ca41d1e0ef6077d01e141e1e078158c80eff82002175915ac0ad7160f078a03ed2903924c8c5c9175c8c27060f818481f7c0eaf07cf83bf81f0e073903ee23edd0bc8851951fd0772078f84ddc793cc1c50a60055c0557829b80a70053505330c4740baab1624303018c51afe86c14c910335819b60d4706a70c5a44932188f0793ac5a80fc08f1603e701d881d0e0fdf07db0a3d43f24309c7dd410010bac858657170c479101e05dc0af50fd618af0f27857b02d792f4cc555097c077c077d83c381e2cb11e077f22dfd200439ec0f900519189d0c4f40eb8314c03ef0c5143f04c520628a078a03ed311e83c281f58623c1f7a1f74b14047d383c185c1ab4262caa25ef103aa22282b503be8623c3e7e0b023131189aa3ebc613a3eda0fd887ea189022dfd2f7c100509248414046f0237c128c0762474fa1d39175c8b7f03220b0d0350c1a970f9a8a5e988f8491948aa2228493293e97069f5782eb2359d0d6a86b6466b0336c19bc0684034a035bc1a9c06bc0361018c50c60860602f30c425176e2e2e0c1d040042eb2c39d097c097f026001ca41d1e0ef6077d01e141e1e077243c521de11ddc8a0e03baa154409bc051603282b4495a380dd746ed24bb41b3c06d2037c81c781bf411c11486ad238200a1759175cae0d05df217d80bf23074184223f58619084c2039501d200ef80f0e077321e0924ae851902d80375d1bb48d9e036901b881b6c12ed090b011a925ea1dda08028492584c8c2e911bc047003b123ad91d3e8b7f032202bd84b369c900b7530ac078f01e400f2a0f2f478d23c6d1e4c8b7f03220966d482607004ad1a9b9828c8c2950f8407ce43dca3e3916fe97fa613e0fb607bfa1fa14b3426104b37309c47d782dfd2a7cbb7c5e9029151ecd04014249220980888044504a3812901cae8e87439e21cc50a3205b005bf86790234410010922a20f110f21199441424de1f3e0fbe077f03e1c1d5e07de039c884b90fc087b147bba14640c882d12568621978a4a412450b98293e126f2dc717370baa85e9e0fba582aa12f80ef80efb078701e205d3e2f4647732bdad1ace86b5466b0336c1ade068217f88245d1e2caf7d05bf814f8184e9002600686060318a14440a240a27028a0c0e10e520e8f077b03be80f0a0f0f17aaa1dd521ee8c27070f21c410f148d9e036901b641b8e12ed090b01e055d50bdae6048303517b5af4682b5039b80eaa07c103eb01f601e3e8f4e547a843dd0fa08e1e4388260081b3c06d2177a07d28200217591ace86b5466b0336c19de06a8035601a08122eaf631805215a815ae056c073701d540f8207d603ec03c7d1e9c85a5087babbe03e9410015e8c9802058f0169510ac05cc5da32fe947d3afff851381830318cbfd45ed60f065e8d0c9f4342a74590cd80cbf0331034dc52b4359d19ac0d6f07830175921a22e92462f23259292885e9063d0bbe8249219415f90854402a281cd01d4c0ef603e081f081f2e07ce574f8bd191e3caf6b429f01ad519b60682048ba11e05efa07b94322014b90df286fa46cf01b401bae0d9f070fa54797b6a13980a320fa75f8705b05ec1040042eb2be4112fe04c0039483a3c1df407850787817680bb8078a539e0bec85ed62f480f03049246b3a1ad519ac0cdb034201a501a6c0682035e0245d0c1c04780318a1448144c07754773a6a1032a01c6049768375d33b0121606cf03bfd0f0286f90c00ab8ed0cbc04a608af1f9497a32bdad1ace86b5466b0336c0cd40684034101231122ea61103f501f500fd8853e07eb039ec0eb8bdee08f408f65da31655103a898000800af72423c811e8081888e71eb704915768a24dd11ec08e61eb72f5517b08f2785cb84f6d19ac0680166aa343d0ce00d9b2859040042142e3087d3ae9f8200a2bd816fe259b55ff0afe10dfc897a06cf07b745d1c235a080085d644bf025fc0ee48a2709d10d1b468f2347d19ac0cdb066f01a116fec14f80a32a42a08028bae574f8bc285e6c84c204c303b991e2c8782429f0309c16fe051912cda713027741759175caf08439a03a980f840f97078f21f391f1c853e061382dfc0a3205b012cda1bf90e00870152cd036781b4e06d5036701ba81c3c0e3a037709c1409e284f04e4b83cdd0f4c8a26095da18c10bcc1bd042fb013950bc89edd45f396df82eb2bb1c64fcbc190a323c9e0fa82edf03ae03c9d5de2860614600309c0c628fdf03f42144821ee8f5a470f21c411b3c06d2036c8371c25da485a080284925772a1110088a07410743a1cf10b600b7f057b0aff82344bb851fbe8b7f05cb25fd83f6214f9738c12490ca085c505c7039fc0ebc0fda065781f990f2aa73a124c83f7916fe9bd20800849146b3a1ad519ac0cdb033501a100d0412f808192ebb46b3a33581ade0d9608688ba4918bc8c9642f482ef918f419520922aeb844932e8d864fabac059aa8680466b035bc27b68cbf5d250c9f43432745919b60cbf035cae9286c7273216fdc327d1ace86b5466b0336c1b2c06c8032a232fc3254289c5d22934b06b7a1ae519ac0cdb034001a1966ac1b381b6c0416422888d68868864a82730289c24ceb34e08a271b23152a5025d04877c03e103c790f9c8f3743d323e390a7c04603363040145d723c1c5cf28ada056d83e7d0fa2a8151e75273703f623c9d5ce207dc47dba3ced16be7ea652141f961f7ca6104bfb0400571fa1a110d0a86864687a33580cd80cdb033801a000d4206a506b38a50019fc0d370352033681b36048c448bab8b80baaae50170682c390b0c883b042b040c820021759193e897f026081010101e05da02ee050b00af4058442b9251e90cc40cbf052b047c97008b8b81e0cb8aa144eb722092289374e548a410095c0778428501dd50c880551026f0a5f8248a12b845b410010bac8ad6056b858482eb2b834161c85864318a3179144c05ea170e8175559aa85950f2b068182002359d0d6886b5466b019b019b6066a035101a080918a902041d8572970681619168eb82e0c140c0f42e705d6464fa161917ec06600312a1af919ac068006b3acd586a72353d19b60cde035a8341966ac1b210d948cdb033801ad41a0eb356212e966e08029fb00ca8071811bae86ec46ed236780da006d20367036b81b9c070816ef01059117609be0467269fc232489fa2255099e22e3095b126f04004417810682ccc371d32a086d2038810f78f24adc98fdf0b4495a380dd748691ffd86eb81b440e2010f7392f051a0a550a2e571d0b5b0306acd486bfa1b050d848cd6066d833780d080682035b2cd59481acd58306879254a6c27380872045013ed28f5053b813c1524013c60d9ca8fc0da3040145d724bb512f406e246e3a1b914f580d9e03690369c0db206f1036881bc008d0845e0c4721059134c0ae702f222bdc2c64aed021cc92ed44bd0371d4f5806d2036899d5849ba2a782af437fd389a439a18be8d7f56a586c1902d293282301a7f836ca65551b3c0e1e38ed290327bf04180a4305d6464fa2ef90d728cdb0366096e032a412450cf273e20fb48c171f3d0738460b8e868200a12490ca08c5702e9065545a381c2849768375d0dd88dda46cf01b400da406ce037a81be4391886f206fd0391c146e0a5a56948233910b408be020b21295133c0a970281215a5198c0cb70cd31ce00801049142e42d4d8248a28f909501de445cd0937866b0336c0cd4137752911c3d5669a34ed39ee7926184c10f7430803879237a0d9e21f5040145d721c792ad038fe175c8650462b817915a56840145d721148114e2d29020b28f2d1176060122c50502465b8c3e8200a124908a408a7020b21204252c1941478c8639065b22a980ad28a4714b7040145d721b891b8e8d9e03690375c0da2071012a184f185d7213c509e093344268813848cac375d478c8d9e57052cf003f4ad068fb287719681a7cb90a703b6e4c200fba55542aa9819ac0d6f14faa1b050d8498b0466d833780d0406b6076dab35514cc7d5e0a70192a0a70325a090807e91676017007dd41759193eaaa84fb1033581ade0d9614faa1b010d82866c066d81b101a9c06c8058721fb142448536032a232fc191e8bd718df2121092304e6155d216f01f1e0f0603f48ae2c0fd40f0714e5214c014de0a6e029a014c858c68592163583b6d0f9007ec47bda39ed65e418642804b2700eb807d407b3ab2910ad005600e4421b891b8c8d9e036801c501c6c06fa05d72315c09000644052faa6d50c9c8600031d06158240019100fca8fd60ea78123908ec2b4f5685075c0200a2eb958daac76163ea2b6c15bc07d90249212000c882c6a470ba1c311c348d9e036801b540dbc0e3606e3038f81bec048e48e0811d8193484a54292015494d441910587aac4445b3a1c251b3c06de2435056802b0072210dc48dc646cf01b401c6c06fa58d107b003db2c3b892f2c168240019102dd412000c8829a85555a149064d4124558a692aa049ba3b6d0f900e7b03ae025ec0fd887d407b3a3ded0b9807e547eb29fe8248ab100126e86844342a343d19ac066c0338035fc0d640d9b44fd212555970a1f89ba0c9f824002bd80b74ab441c2f095b585f121842d8abb483f423f3853520f6647ada191015ec048015b82c15837ca1be91b3c06d0071b2b7382e60b0b076dc1b4036d41d701cf607c803ea03cfd0a30097b03f2ab07c0f7887b247e38a7f83f242d7c57e010e64846836d93a2a06d207ada36fd48bc1684e1942eb93a7610950b2a8802d0dbc86e04370a716d1b3c0da7036a81c780e000e3b08e082c690c9c8be63391097b053f1cf585cd251b823521b651b6c8d9e0369038781bfe77e64f5827b716370bae4328230b80c304f720802902b092506e255f5a367808a406d911ad040143712371d1b3c06d2036c81b4408d4845e082d0e8742df0e4e8252a229c46b410050d9c0e17020b223fc2dd411d4e60ca6f10a4a23be0b62aefa0fc4845502d8848610db28db646cf01b480d9c0e1e15e4837fcceac1005175ca883457302b9c0bc8841645ff023fd5b443b6d0b7c1fb2576812184976a1b891b8e8d9e036901bf80da20710575b06d946db236780da406ce070f037fc212a675613ac84c902641235864faad58261089d7466b0263c1afe1e720318a41fd5cb4118008d486d946db236780da40e1e06ff842552cdc77910cc275924018193a1eb6898f04c7123582630ad584ebc1180234c1460114e13fa0922892602530acb50a600a6f0537014d00a64ad8a175c8650470f01c780bc88c76196d06e246e3a1b951b3c06d2036a838d80e20072056e30e1f071f04255016c158039108dc646e3a1b400da406fa037b1d0285d721c241c2e0e1e05b38671c2dd41fa81e0e075c076da1f200fd8ab4f07eb039ec56ae3dee0d502c7e0c88ad0a1a368d1e466b0336c1ade0d96036092a1873d81fb10fa80fd607b3a3ded0c7206440240025ec56828d9e036f202682402b3f82492a54832847094536a247e0de286f246cf01b400dc406da4d0705d6430e22ef922b635ea1f7487d407eb01fb153e23d9e223e1b663bee2b0a42420327d4a368660065f819880c628d7f436021b050d848cd603360336c19bc066a06b784c201a2c06c4068f035381abc06c8069f8275d13ac855e45478175955ce2ae24f3c8b7e955e2336c19b40cff03410345c1a340d1e034d035181a9c0d5e035c81b140d9009d744eb2777455b6063246bfa1b0919ac0cde06cb04c201a7e05d6464fa1951197e066202af22a3c55ca864842f60c6f9571279e451f02dfa0bac8bbe4e7582fec09b4058512f38b7e8200212450bac8bd605df22fe83ce48bf7026c026d809b40cd60318a10310d080690035403658261006c0441b810780cd80d5706bd8ab0112ac7742193e8654430e22e5d2de41b05138c195064fc10010bacaab244bf025fc0ef4078414cb04ea864faaa78218c2aa0432903e6d14dea7960dc48d9e036f091e86b3835fd4fa41a110d0c8cd6066d835fc0d72a7d652b28a6f0fd929c7154c214c014fc10c61548a9ca83ae0aa310b8210c615488a72914dc7d8a193e865203b4229b94f2c30e865dca99d550c8b8603c301f281f5ca8761f1e29ca429a014c80fd4040145d72315c54d0841504c3013100ef8078802f0017881dde8779552e0191009000a5e437ca1be91b3c06d0038a038d81c7c0615405b07c8543d10c6152f8a984543c8ef7152e8ec7853f8a9743b4c1f241dbc8a6e5395049243282a92d170c05c502e303c380f920fda14e5214c81efc86440240016e51c2eaa250e19040145d72a8d5130c04c4039503bdc0ef8078614e5214c80ef286440240029790df286fa46cf01b400dbc0dc60e44091f824921941543a8a7f02a2015140f940f9714e5214c80f72864402400a6a10df286fa46cf01b400dbc0e36070f842542cae247e0fa829d8486303e3c5394853402990a84d1fac0e7b14d48f6794fe21b0519b60d4e0c9102e5853028586457703f581cf62a010ef8a19100900097b05bb247a870bc3ded0fca897b0322012014a74327d0c62a9f6435ca336c0cc04d661f74a9f30fa385d586b3a75894e64a79c41209095470f21c411b3c06d2036f0371c3910a45e0da89c7c405f05d64e1ea34ed1a7c8d3f466b0336c19bc0d6f0eb7834780d841e6f177d10c614e721da114dc1c3d469da34f919ac0cdb0335294894e5229b876dc175952e8a676193ea51b54aa136f8248a1250092a29594298029b80a68053203ae07d88536c3b6e1c3c071e084a91d9864d2326d0cd073160fd4a6ca0ad01c884c420c9a82eb23c1c0f9007d407eb03d9d1cf629a914d30fba8f2a20908322012002974a6711ace86b654ba0335819bc0d6f06cb01b083dea2efa0bac85d54fa3a5f1153208baf52ed0d1b468f2335819b60d960360a27094af218800c6286c04360a62c10cd80cdb02e401a881a3c0d4e05cb0a5f40fa807ea07bda3ee912f6710a080085d64587216190ae48bfb020f04ea94ba0a5b42eac17590d6a86b6466d833781a9c06c23e6f040042eb22e5c3e8e8d7f4360a335819b60d47068f03538161c858645ed064042bd417593dd00bbe4318a486c6b7c327d269605d54f1f2946d19ac066021b106e2038f0823ce16c7220e9dc753d013434781a9c09d744eb27934200410010d040d1e02462245d13ae89d6441d1cd18248a1a0099ac1298496804a64f230c9e4327219042c806f6a094c92d23a7643de3a7671da0dbc917b525f1d3b0b2a8802d175c86de437021b8538b68d9e06d381b540e3c0ddb071d8470409e284f04f87864e8200a47e05d742d1c583c16c099fc213820641001109e15ea0800841a0ae51dad08031ef308010b7f1017a07586eba37691b3c06d20371036d8c64c15a50c840a96196d0b7f02d802bd82caa259b52cd27ab8258049188e9840082002245d161c8856398d0e1e4388236780da406d906e398c993c8a18181faea3d20b62a3c61f748f0651c50a6e09d30401428c843dd1c3c87104389236780da406d5036c8371c0da812ed046b242b13edc9eb44c22288c453709264518028c21462216c451ae8c271e4f0f1607db03f7c0f9c2570428c81840184c10f753f5238790e208ae706cf01b48503c86d906e384bb48564a2450b60a2fa0e948c270ec50e8746138e5782492a2a81e2c0fb607ef81f384ae08519087ba38790e20871246cf01b480daa06d906e381b50094a92ed5113049245d72309c183c0611078f01e581dcc079002f2238791c3e87104389236780da006d2036a81b641c1c0dc7070301b50094a92ed50e1288d461381e4938c43c9a51161f9250e81fb20fd0925e4dc1046a542d822fc1e8c87e8499f26e085d72a0554fd40bff057b02bec50328bdb0f4fa2b1c243086d94967236780e041646184e0c1e03088a154793c16400f2485c81434249781e4c85b0057b2644943183c5d50b685b0139c0f26883fa2278186e0d7f4f6ca33580d501c16163f0401428c0235908d48452045d0416926904ddc269613a9140b0a1300eb807ea073da838824922eb90ca08a8702a301df00f840f97079ba1f150bc88518022a838791b3c06f1027f21401098a06192531040145d72a05d0b62280d456d02b6c08028bae42b703ce908aa281f07d32a0811b3c0e07059fa18640c648d7f531f033584bce73a64c8e124a172e946e08028416436a21b540e240bae47eb05e483e8a80d8e0b27bc82d882c5d0dfc8dff46cf01b480dc40db631a327c313ec09f690b6227fe4517014600f308f3e4312099600c628d7f466b077852e74100509248bae47eb017911c3c8710438929fa91b3c06d2036a82c3c15ce06d9037f0371c0da81dd3485404168200a38790e20871246cf01b480daa06d9037f0371c0da80b17497682bec11ac88a6082d07e24e1927bc8200a2eb90984098604c381e090ee8a658028c01de514ec27c446cf01b640de227c70f640780822a84861158e13fa4a62124a0b600af6078389ef90a303cfe4f580fd64f6f264212f382e6d3ac2a6820d630492484aa38790e208d9e036901b641b8e1dd3445f84a5829c2693934884928200a2eb9163686fe46ffa1c010e028d9e03690369c0daa06e20375038780e3c0db6071d01bb825da1c9708e0811a909e0864e442d8301c272c9c210a60056402b282afc4f06a75942de02dfc4c22a78513a7a7508273095a937ec12491f7e0efe07cf81f780e720eaf07c381df84d2607e0429f029e814ec079143d8a3ddd49a408e6054784ddc4cb0263403ee23edd21cc86d946cf01b88094a8b9e045f88f3d08f0048943402341919ac0cde06b78347c24ce6486080085d6539f216f84ea0897e04bf81e244ae89d3e1fae9a4e080085d644bf013040808080f03b9229dc1ddc88e60547828f90d32866c067381a040d6896221fae27354e6f078a429f077287ef214f83cac70c83c943c9d0a7c1fb24e44840042eb225f80982078a453d029d81ddc87784547872b90d308699466b019b00d3c055e42a713db926904ddc4e2a07ea07eb01f200eb80e7b03f6229d81ef6a658135687e58200a2eb915b607c207d783ed914f40a7603d823dd9151e2658131a26549312229981fae9bfe08028bae492ba13c1133e099e23ed26fb5308a3c19349c1830274c9a241e0c269307eb01f500f9007ea4dc50bae462b816c04b368af6037f21c051b3c06d5036701c181c3c0e2f037702d3d392e04f046030629878389ac136fc70c83f2410050fca875c073d83c9d1f7487ec428c8595440ea0f67454789ae44d9a26ce42d8a10f9086858e8e1907e285d721bf90e00870146cf0369c0daa0dba03848385c1c3c071e071d01bb816ce11c1092ba13c1411c204b193d0c9f46b3a35b919ac067006cb01a800abc854e0ca9075c073d83ee915ec049245d72194118ae05b012cda1bf91bfe8d9e036901b880e120e17071789a051b6c04a5497682d9c173c08bf05b7a11a90c020cc74cb505be12dc256d837f237fd1b3c06d20371036d8094a92ed3d770f06126904ddc4cb22658133d8fba89769df4866b1e72824921b880e0c04a545cf022fc2d54124918ae07ea03ea01d701fac0e7b03f621f950f9005b0057b0966d0dfc8dff46cf01b480dc4070603848385c1c5e0db60252a4bb416ce0b9e045f82dbd0b54846a432083218145c18a60b7c968a3800263e0318a311928dc100509248bae456d015b81cde075603e8a3e99163485b1037f236780dc407060252a22fc173c16a2193ea63e0318a198128dc10010d828cdb068f02759380884da026c87661099410320baca628466b035bc4c42926702a702e5c275212134ec7013685df4327d1a76055e4331251b930c01fa80f90983e0d620d6f06cb02e6d24ce13e24361277848e2c3e1d304416f04c22853807eb898491e0c968a4b72964e1f748b7f0fd90c9f52d0219444b760f0612ffa29b92fbc1f811eee8791477f03e7c0e720eaf07df25ef832225ed92f5a5f792cd259b85d721941185c0c2f07e7216c09a341fb11e4e875c073d83ded1e0e07d407eb019102caa1a970d432547926904ddd2f3c843124a42c6e08008491464fa19880cc025ce466b01a000d140d1b069d835fc0abc863144a782a3c0a901267460b012250d70a33b43360100819fc11f208008491433f035bc24ce06314360a1b0919b60cde0341034781a7e09d642af2253c0912842a08f90b1f0b3105be029c03c1809228c9f52d7817553e5c866204ab0434524f6157a193e8d67435aa1ad919ac0cdb066f035bc0d9006c2086881929197c18c60c1824d3423d255612bf213981fae25930fd905b0423506fe4380a36780daa06ce070f01bb92a3c16f80a70256d420021010101e258709eda335819cc0680043f13df86b3a1ad519ac0cdb033f019d00d04047c043f09178200217594ad4257003f6216f84ada897e04bf81dc90c1804e9468da3358f18c14e014dc3cbe26c21bfa193e8538095822fa82eb2327d17760c66063381fc11e5c85be029c019251b1c86c843652335819b60670033501ad41a0e137727bf0c8e07eb83f581e0e254052a7839ed2a6c10054a5e2eba2caa0f7b432206a18352e075c0200a2eb90a32125742782138409c0558a4a42253547dd239ec4a6e8a6e128f23a3c4a101de21e36874a4a1125330783251e8537014d478d41b880df2736a15b40adb07cfa3dd916348644037f264a4380436590d988cd6066d81a601a5c62c61df407904537093681e0e943e145c143a193e865446cb21b3119ac0cdb06bf81ae424ce1e720319277a4ef243ee91ece87d4073d81d701fac0f7b43220124949ee0c9b5016a904d0c740e3e471fa2be837b406d00369012950e18070a04831d448249219411c6c871c46cf01b480dc406ea037c81c241c2e071e126ba37e8094a8b6708e0812c4173e04b50483072690b748cb6457d02bec152c09c745170569847302a3c49903c9e092486e20e16a2418252c4ddd0cd48cda466fa335819b6067006bf81b301aec126744e10c9f432a236590d988cd6066d8346c0d300d3b06c3833681a5c055e49bb828d8443a852042648c6e8244a14a02af4327d46b285300557815680a700a6e0533014d447a68651032f0926916f6043c12512303c0c14881e080085d651dd017553eae880f02ed017710dbc9259249c1f791fbc8c270f2b0fba4793a309c3f641f20489685bc048781220490e07ea03f621f501fac0f0712408fba844b8172008cc8957433d219b0344c59541ef68bae432206a1848da8bbf0ded012491e4e875c073d83d9d09c204a5503aa2418159e23cb4a7e202985d723c9d0eb80e7b07b3a1f891e0c1c28103aa904c1eac8a2f064da311c1e7e8e36471ba38e93dfc0d9e03680369c0c608709070b838781c5e0e2603800186416ce05e4504282b982fac10010baca3fa521c225fc098007850787817680bb8078a43b921de10efc8b7f032206a18385023450eeb049142eb2327d471c136042eaa19a9171e04aa05cb0198019ac067906bb835fc08c886314318222b80bcc060e430c817d80fd40fd603f623ee916fe241a52000ee687bda1d700fa80f6743220904c1cf69046175c863a3e23049243282326d1c6c8e3746cf01b400dc4071e03910129523820cb642a9032ed158e0906479f040145d721308130c07794e1509df8200212450bac8c9f51dd01755095404a802e40198008cc8679433d233d90cf88cd603360336c0ce0067e034a034581af60682035e03618091486314318211f10bcc060e42fc8203c08040428030e226680a1249ea475c8b7b021e23bf86a70b0e824921b881b9e04b6094b0492437101be4094a855214bf0dd746eda36781b4e071e071d0470432641245477405d551db812a823341001471c880f435105d6433ca33dd19ac0cde035b04f6d0bb00bb6433905d6464fa8e1d176c05dc05d788e6429260c9f42eaa12202924067906bf81199112c08970f57017590c608bee0c650491464fa12a827b68654466b01b310cf20cdb0233233689b04359d0d6c8cd6066f019a819ee1360441f0fd702eb2327d46b485da0a498175946f817c411a888880318c12450910236111bb212a825704f6e46c8063146bfa1b010d828d86466b019b019b60670033501a100d620689033a019f0173699b8443d05d642f305f1031845064193e8679110f219510b481ce81b2f0f063bc90f06467d0dd74376236780da006f5037c01471092412450baa9e7c425504f6d1b2e8cd60336019e40d64046442d20b9b8623828390d288cd606bb835fc0c1c18c6466e233307eba3318200210311336042a09d10d675120a33580cd44d8216f6043c445f05d6517c24d8110ee086e0335233690cdc8cdf466b0336c19bc0670033c81a281a4c0698069d81a841aac0d7f06c381a440d5206cc0697835d845f422704f3e018c10bcc0571118508c09112e05c802cc250b058fc2398151e055e464fa195118dc054e051b052084cd0667d112c05480fe6211910abc8a0713cd05be08689f2e8248a88c10b7c2288516f219a919ae8cda466b019b019b606790340034ec19fc06b2036601199443c8896044b825380952221b05cda4fa4ccfc1245193ea26d113d219e50cf48cf6467ba19f119ac066c066d833780ce0067e034801a500d2c0d36069d0351c0d5006ac0358835bc1b2c0689068b01a640d440d5706bd81b100d780d3f06c30499c453a22b40244a253c44de157a0800849142eb2327d090a225e112fa1468155c04a902a4019510cc00cbf05cb818c1163e05e6030727ed90bf20598452b1c8f8200212450bac8c9f4254025580b9013db4244a89780abca21b02a702a7c0cc2047c4318210080bcc099a093d1fb6913b089b444f48679433e233580ce006b106cb0361827c40631464fa19805cdc124508cca24604a7048983352336919ac0cdb06bf81b303cf818c60cc4142c17370491464fa1a010d048cd6066d81a100d620cf6069f01199443c84a909f6a1499129855e82eb2327d151e055e49eda15380cc20a360318214810bcc31ba08008c9f44aba1120112c089703310103109e40b1e05cda10a011ec885a08008466510f21120085010320800849146b3a1ad50d6c8cd6066d833780cd40682067b81199443c844804a70103108501226442a049142eaa4f7d0954068242332336c67b41245193e848c49efa253c0b58852614cc05351eb705e60c611319193f05ae08cb04e849b98a3e8200212250abc842802a7047c8c92055086b3a1ad919ac0cde0335033dc09228465423327d85095472ce095c08af0f89048a90e3087b11ace86b4435aa1ad919ac066c066d833780cd40d4706b7833ec0d040d4e067b8119508cca1f110ab21de8e5ac10010922849410dba203cfb0c1001092285d550f2a1250436e880f428f0491464fa87450ef4092f0329072d51ade86b8466b019b00cf20d5f0359011990b928b9b4f8a816480b4273320922893744af811950cf2867a467b233580cd80cdb033f21a9834221a1519ac066c033c8357c1ace0d7f03590119508cc85d54f8a818c10b487d6e0922892610d40175509540466433ca19e919ec8cd603360336c0cfc068406a3a18e8248a359d0d6a86b6466b0336c19bc067e0341033dc08cc894e3963049142eaa85fd19ac067e03420351c431484aa0233219e919ec866c066d833ec0d44068206a721638248a431112be0465433d233d90cd80cdb067d81a081a9c855a0922867906af835fc08ca846644af812a83e2a10c4431821690e8b472d51ade86b8435ca33580cd80cdb067d01a000d4206a506b3833f80d48068602eaa10010922a156449301720095013df42452299808f88402042b015c82c2410010922893744af01730122e848a429a811d10804083b02bd05848305214782af219885cdc124528069cb546b7a1ae10d728d76498b833580cd80cdb0338019e41af40d7f035901a1819be04664cd90257c09228937444b87d6ccacc1e451e3e72d6182c0608030683efc0e70077e07571eb282301df482a50133852742de8f974245d27be095e126f0a2709d49f238e441ffd85af02bd858dc100542020ed743b481db12caa05b11086236780dfc058e458da2b9c9c742eb91c3c071e08e0880891c748da703800163916368ae6338f201c07eb083bc1fbc07ce03f221f811ede85b104bd874ec404c86de4370236781b4e06ce038019d585d72194141ca07b143da83d782caa097b1005a74ed00b412490ca0a0c442e2817181f8c87de44bd82eb941a08d9e036f01bf83fd0907d06cfa1b510da006d5038601c49063c2eb90d9c0e17070f07fa10dc08da70380041f40bc88c86057d0b6f8249219414120893f032c01f151f0e897b05d7282b51b3c06ce03848385c1c360e1e0ff422d9c0dc08da703800825820fa1792175c86de037f038d8123e9fe846cfa36990da886d006d381b540e18070e070b01c4816ce209602f222b980c740b1a45b70c9b82e90321815f40b6f458da2d782e8c81285d746f2c65b41249175c8c8602710181009c20b6f42dd2259c483c1005175c8650462b813b009a004d1020b217910b000c86058da2dbd386e8b5e03330c568200a2eb940d6202948e0a19a00e3c996006cf0375cff3c1005175c8e364ff60e3a82300468853f029ec797c10050924844402230395d1cbe8e5a4517813380a946d62175c85680567072210dc48dc746cf01b481bae0e360388013c509e0864e4f878c9e85f385e4901fa15a0391086e246e3a1b951b3c06d2036a838d80e207fc2401411c10ffb88004175c86de071b07ff5193c8dc74372a18e80c7206d2036a81c40e7dc1b4524587fde238280863ec87da2193c988439110c9e4f882022836a0416848fa124108fc08ff3a531fef175d06504327232790c820639196d0492425102518feec74ec2caa200b436f21b8538b68d9e036a81c781c7611c1032721904190c59063a3610060e3c8e3f4390236780da406d5036f01b440dca7ff61b3c06e2070f07f9408028492448fa124111dc047626c70bae436721b511b3c06d5071b01c483e64327a0c9c8c9e46431d0d86cf0369c1c3c0ddb3fcf1cc4080304f148fc04f08370a1b54f9a43cbd1fbe07e443f4214642214439a1d7e074e43b126fd90dbc86e146cf01b541c3c7cd20bac85e602f404fa82002175912fc04c00202115882a40225827cc1001092285d6440b0205c08d808da05df22459301835be1bbc0de739ad06de4370236781b4e06ce06ed933483932170874341759177c861c05f7063083a2217083b0c1b651b6c8d9e036901b381c3c0dda392f19500caa84bb4819c7e780ed20ede03b223b690eca876c4caa90e682e103cbd0fd08f5a47a323f780f9c07e44d4210e68df119b683282375d1bb48d9e036901c781bf411c13a191f8846bfa62c119ac623e193e86324318a18683dd08620032a236590d988cd6066d8361c1b1c06b921d90491464fa357c1ace0d7f02eaa18c50cc005c9432a224981b2e86cc43360336c0d6406b90c890b9b83f0217003b8c4bb446b4721876dc170416fe3b5e0b823b6e080084914224025380818842809150491464fa198012be2e6e080084914fa3a35fd0d828cd6066d819f826de868206a7024980950058642452215823e41245193e86314f79019800ca88d9646cba33580cd806a506af81ac83a0805c944930b9b8587217a831947c38278c2eb938b68639031d1cfb829b014c4f8d417593c628cd606bf836380c648631464b219290bd205fa3dd11e314f19a784c19ac1e723ac30c9f46cb05a05153e19520ec49d271d3f0491444b873e449bc124509540b2e0b930836081905e4431c996085f39bdb8268813842f241001092293170f7f04a851b2c86cc46cda335819b60670033c833681a1e4c320800849146bfa361919ac0670033501a1098c442f42c34327d253618c608704fd60bac8c9f4319218c531721ee8431002fd80ca89d6239ab0c9f43301de48200212451afe8d86466b019c00cd40684033e1eca82be0117884cc186894e473342064718c31941759193e9ecc430d02ef90ca886200318a1b010cd80d570f1e85988319271242ccc11993d6811960f04925e3d75049242c7242b90dfc8dff4453836780da406e206db01295117e11aa38641e0a080084914cd18715108cc9c7e044b926182eb23e7821809375177d0c9f432a218711b2c8cd61af5063246bfa1b0919ac0cde069f85f110a9c055e4547936f85d727a551b3c06f1037f014090b1c8b1745ef82be8902c2eb90e040e1e02c882cfd26ce87044382a1b400daa0dfe06f302c5d0a048afa24290650438f03918ddf417593ce409d745eb1e65857b02d7858bc3678e1c44d6064fc198064fc7794342435fd0d828cd6066d819a81a3c0d4e3cd105d6468d835fc13ac8bf70c6305d64956a62090d088bf73bdf1c094f3009d6854b84a582eb22ef93b300d6f4cb8063282002175909940bda094a040c8249222f80aa804a5454b85698336035ec30e442550e209d3b43690371ce4447664248c669036d42c390b0c8857020f040c8e7b04008248a17553c8084940e1ea17250d3c866c0d611e35466b0365809228c9f432a24dbd0cc0066204ab04718318c17593c3a327e3c628cd63c451e1327b7040042eb22b5815ae05d90583a1a991a9c866c066d835ec0d82735e269688763c1d05d646bd035fc1b1c13900c650d1b06bd035fc0c648631430e2198017ac065449d51c09864fa1980197e0631493e864a82002359d26968cd63bf5040145d721b650db48d9e036801b381bbc0e1e03790105909e805e4422b0269818764afa086c493a212a2c6e0cc018960cf2915b264d11f9082d0b5f022a84698a0c86a5829a014c87adc33581a36275a1b3c1bc60dd40de70272051082eb22f5813ae9d6f466b0d1b82eb24ac464fc336c35cc35fd19ac10c60eea1dd982002119908ca883739f50fd727b705b1024822359389a36fe0cc4327e08d48b1b492892ed82eb227983b8a0bbe45fd826d83b540491449ba7675095073420800849142eb22ebc17b405ec04dda1920101c08570215024dd20f604a802448b7e8200a423408d486d946db236780da406e206df8247d244e08fe082d04004248a2de80b0a8c6e020f010310ae4846c046d81658240e05201337040042062132018de70e609602e6e080085d646bfa1b0519ac0cdb06b783478177c897e13af049142eb218680c648d7f436021b050d848cd603360336c19bc06a8034e0355c1a3c0d3f058f8275d0abc8bda026481665095215260dd006f1026a850286cf01b400dc40dce250b05d6464fa35bc1b2c06544e1ea72711a7c8bd6066d834784ebc175922b8750e19ac365a0bac8c9f486307564177c861a031927270be1c327d1ade86b9466b0336c1a7606cc0e1e8654826302a3851fc2eb90dbc9d274e12a36780bdc0709070b838780bc88afe05b385ba868d834ec1af40d7f04eba15790c6484f80c3904014249238790e20871246cf01b480daa06de06e381b500920891f423f023fc3a2e129611f40461096d04014915049285d721b790dc28d9e036a838780e3c0e3b08e08193924760c870bc90490448fa23fc3a148475082d1ce80d0b0492436ca36d91b3c06d20371036fc266e12960c7417920ad2854c196d04014249211f811fe04a54e8084168318a2d1c2c3428dc29741b890dca9bda46cf01b540ae8714e39021792085210320922895f08cb0cd60cd50436380b051802d804d05212a8c1e08aa21178924c7348587416c0184e4d060800841e133706b11737066c03590b9b86e3a1b480e201c7632a10400420c84cc851fa148110741332080089d6420c84e98e4d04a5866b0357c2e4c18703194279c50f41a941ace0b0742ca85d58215040c823e048982188416847b8a57892d04008e5a225bc09700fd7398f0cd60d090f8f39810adf08191c75212b0490448fa23b811fe105a218c0e7a075b81245126e86844687a33580ce00d7f06cd969f8cd305d687eb9caa82eaa496c3414122909188a6608f90530053d03bb911cc28fa218c721e14cc729a33ae8a771edf04004248a175912fe04c103bd01e10126e8a9b023d052a8e1ea499c8fa419100aa4090614bf040145d72145809e284f044df826f8ab14673437f415c5080411f20dc412960dea06f9051b8a5b873d1c8389ae849287c79c8582e10fba873d071e81f4e0eb738650650471d81c80cddc1128233471e8e1941b540e24425638ee327e0a620a8e0abd1c471acf106f175d0650470f21c411b3c06d2071b038fc23821c64196d06ce082d040145d7241e509e2840d0309045502f24190464d471242cd44978e194455421a6598a0e4c8a7b1cad0770453f07f0836f21b851b3c06d5038f038ec8ecc712824844da8232c1bf81c6c0720058d2470416dc193a0da436da0e0286d50ddd13940dbd12620d810f8f0ca90cd6035b2365819bc06c22d3d0480090d219100dbc8d9e385b0491464fa15000a82157a0c902dfa0e3c32da175c8e1e07138179115f41816384c8f0638070d974295219b069bc1c241c2e0b670b730644350d1c270dd9051637c306d00df10f06382d06de4370a36780daa071e071d8470464d4455087bc327d0d088d0f466b019c01afe0d9b27c30b97064fa70400ca8910c490d8d96864fa35bd0d728cd6066d835fc0d984f86080089d74274a213810ec103226ee275e0c0c14330dffa50bc933c175937948c460310818b030009bf0464fa4ac0868c10050924846e046f024783a2c43445bf46f41179e13db466b03558174c5062175c86de4370236781b4e0e1e06ed81791137e13c209bc13c2175c8dd74d4323678190c5516180e1792175c86e246e3a1b951b3c06d2036a838d80e20072033fd05d645df218391ade8cd61aef0b9f094b1a9202eaa2e58172e05cc02de069b4285e10d10793a1464377a1fb2199c32da0a7c0fd603f501005175c86504dd0a1308130e077443be06a4109e2864106eba1bb11bb68d9e03680369c0e3c06f2071d032d92382054c064f219704ff412490bac86504dc0a2a1c0a8c0734075301f081e6e8f874ca80655434d69b8f42fb02ef90bcc69b208029b85442d82bec10b404f046eba36780e120e1731fb040148cd06d6120a0676e0802849245d72194136309b59456d02b6c15bc0e6f03ab03e7d082205e1058d21bf91bfe870146cf01b480daa06e203750385c0e3c0db606fd01bb825da0b6f48e0813c10c8806410272a32d90a980569428682a9cd40439ecdab413c5269a13fa0eb80c5702e90654032aa1b450cfe069ac0f5092ed0b4ea11a9137c05b2427821c210da4376a080285d6432826c7d3656840d04cf013c51bae8ddb46cf0369c0e3c0e3a08e08327927e08cd606bf818c10bcc0bbe42fb05b350c700641196d049142492327d0ca88d9b43380343c126e84a60252a10051174595a08029a8608f8813c509e0899e042d84168200a1759175c8f3a072d03a5c1e7696550d6d222b836001a860278a13c110b60416426904f6d19ac0d7f031821798177c85f63531063c0322032180f3499250200a12450bac8c9f4344035fc0c6085e605df219510bf005f906cba1b311b348d9b4a0b819b019b60cde0338019c80d2a0d37066d01a481a1e04f2049ba283c355a0798445d84168200a12450bac8c9f4cfe06a950f30863c0322032180f3493f0466b01a201afe063042f302ef90ca885f802fc8365d0d988d9b43360336c0ce00672069b8356819b40d0f0ced224dd168c0594025306ab4082c89be02782375d1b3c0dde04f3912a820021005081a082e0a7c2103111ec140c08591a8608f8813c509e0840145d7250bc33f8079844df826f8082c84d202f22387932c08d9e0334038d832742e5c174c600608028bae4261026180ef80f0e03c403c5913bc853e06eba64a46edc36d9326e86d204df93428252a4bb4114e233a080284924453812950dc48dc646e3a36780da006d206eb81bd00da2041644df0598c4ef430dc324418c2193e980142de052480922849242eb2327d0ce2068806bf818c10c3205e605df219510bec05f905f78365d0d988d9b43360336c0ce00b9602e602e981a6e0d5a066d0343c33f819da449ba1650164c04a60d1b03f780f9c0f5a4252a66d9133e04f146eba5add1b3c0afb04df012081b5e10c6080084924d0e01e981eae04a54976861fd090404240206268791b3c06de06eb8247c09e284f043b32131409c00472041f250303d241c2416ce56ca175c8650462b866d9133e04f146eba376d0ddc8d9e06d381b541bce0e2f038f038e80e0219b10d00a32bc0c5016aa457d826f81634851045f3125688e0832790c7065ba0bc891c132710c9f45cb02e5c28f4149202eb2327d1aac0d7f0c97a1798177c865442fc8365d1b34866c066f01a541ab406920ced213c8168c283e175c86d946db236780da40e1e038f01c702476179208a4105a2c7e63d60b624d0632aa486221a212671e5f040145d7241f40b1c8b1b42f222b9c0afc105a1b3c385e1876099f0278a4d344ff432182f242be82f24499d33460d6f435ca35d919ac0cdb0338019e40d0c0cdf33430cb648e0819003274116027da507a175c85e44b66a64e870f450aca01c12490ca0854402a303c790f9c99550c3fa26f809e093e80a1d060a06078bbe836807048933a48bc9b5464f8232c499c793c65d02eb417590ab212ad434221a151a1c8cd60336033781afe0695034905f7509e4475208028bae42f225b351c3c871046cf01b481bae06f1037f01c601c6c0ddf071f813c509e084f408e08133808600c9e458d22c6d1676059e063ba1530280435e81afe063042f3061c866b035e830e42eb90ca085d542de065800bc8899f0278a375d1bb68d9e06d381c781c7465620ca08e1e4388236780da40e36071f9958830e063088e0832d90c82193a1b6c99374b7da1b4809c44d0a175c86e246e3a63211b3c06d206eb81c4009e284f044cf90f8825d04fc51afe8cd6033501a1026d413ed08cd045529a906e24c6423678137c44e2190c193a175c86d946db236780da40e1e06ed063dc2f2417592d9006304597a1884179e2efa1b3c0da7038f038e88f5c33589f84100131f8175a172e5f120bac8530053f014f814ec0a7a076ba1e451eee87b149bb8275913ae84da02648bbe82eb24f890c64863146cb2365d188c0621066b019b0177c8d8e0363017a4191e8c9645338c7f842b84ea845f01295094c172616ce16e20c480a0f42d2a2fec10ae15e6133e13c618fe192227e418c631aa88bf0c66216c031b408d644bd0636d31ce18cf058da41f415ee5b36080286fe46ff236780da006ce06ef01bc8082c899e311d0c47054f85088c6b8492824921154114e0fc603e284a583f303e380fc287dc4976921882d888d68c6682dfc3ee42dfc1f6e87de07c384bb4873410050dc48dc746cf01b481bae06d12adf096f025c012e4200a8cd6067301a9410f616120c34620e193e85120330018950ca88d7e43360d97851b0a3e86bfa1b0919ac0cde034201ad8255a175619ac4dbe314a05d542e4189d82eb2359d0d6c8cd6066f035bc0d841891177d049142eb2327d26de8cd606bf86244177c86b9466d81a180d984dae0c14061a18bd05c826df04924328211800b6008d64563813f90a8c13d20fb884600f5114fc0dc5060a0c650abb0956a602c318c1005175c979a0b3705a75082c85bc03672367d0da28da646cf01b400da40da706eb81bf01c1e0718071b037dc1c1c070c06e3838181c7e0e160278a13c12cc4119a42670267c135c0c060270817d8180e06040c198614116ae0b5a0234211a908aa07c525db04924c1e86128304487c10c2387d2824923e681f9e91c109768233908aa08a704fd81640094a8569425a8b5682d083f5c18ae05d20c1121f0425da08ce423521154c11c124918ae05d2077b0470425da08ce423521154114e09fb02c8012950ad284b505ab02dfc2d941941303684550467215a025da968b0c990492432821640218c180a432a832b80a9806680976815a50aac8b67025a825985bbc33583404486c34245fd50b4217f7453f839980ea207c54bff02e5c292805d542e6147a862b8174812dc04b9023521da50b8416ca23820c770c990492432825f4c2fde8e660be78e77832823e3c2fa817e8432f032d92fc63e3a0bac97c40bef02ef92fc48b962de907aa43f0a14480c3418c22560327e0bac8abb0956a18c10c62868642f30336c0d722efa2f6a5f260924865043a881d69196c92ed0b7a223390ba008a7094b0c9f432a25efd1b369477255b0c9f4a490d7f83f0a3edd0b6016a6193e865446cba19b01afc179e45cb014482dbc17b10fc30650432f0311c0f4c32da09228c9f432a236591b2e8d9a466b019b019bc0d67034a835f80d2405d54bcf213c828f484b004af8506832821e980c4a865e196d0401424922eb90ca08b8602e281718171c065a039f03ae80f0a07c903eb03f6c094006560b90a375d0dd88dda46eda5add1b3c06d003690369c0c3206ce06dd037781bce06f903830385c1b5c06f2038c81c201c740416441701148133c0468446722d5c12dc056802b002b1c12f604fe476f213d12e6816d24b93217942de085f002f8816c00b78064c4423a1f7908e217420ba9230fc0b682d5a080085d64318231790ab80c0f05df235bd1aec8cd6033801a0019be0916424621098206410010bac8d7f4360a335819b6066a06b78353808188bbe421a8303c0af0161a175c8c3b059d85b35108e89bf0288218040c04064c463ba149016ee8a5b120f0c5702e905b490b648b7f2de1040145d7213c509e0966208cd22678135c04e1060301810180e0f57420b23df90a240a9a06cfa1b401b760e0e038602d580fcc85ac031205bf908aa0fc64b63018c11afe8cd6034801a50b414233912f6090716ef0401436ca36d91b3c06d2036703768ab7c2eb92da416de460304f08200a2eb9177e099f0828013c5082c8dda46eda5add08a406d206d3817c01b6c0e3a0467215a064f41005175c96cd4b69013c509e0899e03020105916ac8d9f43680e0e862b81bb12d6e86d007170c3e85d7246680bc884f1489b0e1e86bf81688318417590c32061a0b5b813c509e0966208cd226b809c20f5742fb03df90a240a9a2d15040146eba1bb11bb48d9e036801b480d9c06f206db0105908a4099e2aad0c9f4b53a33589f7c35dc1afe05a20318a50cc0c1c87de42fb1560864fa4f8031841005175c86504b37010590d9c8d9e06eb81c601c6c04f1427824669099c099f0603847c519368cae18ef0bbe495a81ae10d72866c066d81a540d2204f2141d0c9f434801a501b2c04f2032a2311c5074327d163e8b27035421aa919ac0cde06bf8366826e818c2163e8cd60d510492432821148133c04f143762597d0da00a8702a301bc827f427e8287413c509e089bf2335040146eba37691b3c06d2036701b881b6c56060ad0193a082c86ce4368a1b511b3c06d2036a838d81c7e07122c9110d142df035bd23fe1756175c865048f8a4704190c0641064f217910c7032da080084014248a12490bac8bae4328252500baa942c42de036591b2e86cc46cd2366d19ac066c066d833780ce00679034001a200d1406980350835580d5c0d7f06c3819e00d2a0d37066d0356c0d7206920687818c116cc10d10933824dd0c3205e6061b81298177c84f202fb017e417de14960a1f2109008040425022d010a00998155444c381518088c06180ae701e540f188f2f43a501e401e2e94e8028c0534c2bdc8d9e036c838d82bac576209248650462b81b881b9e06ea06f3838bc0e3c04a5497684704154e08ce425b236d9120c06d2027201c700a20922d0c9d06d90378955685d7227e8119c85680976a32791b8e8be7234d0401424925284299e15a2420a011b811bc047004a303a5d0ec48e9a4ad9236780dbc0dd7048f013c109e28745426f013381d3e874e46370510014cc4e5a175c8650470b838780e3c05b942f2247040c82099f065b213c50c700ddb464f2369c71d41005175c958d456d02b6c1f3e8faf079d22c690dfc8dff4380a36780da406d50371036d80ddc12ed0278a27e8467410052afc0fde07a321f81233410270278a375d1b3c06ce03710105925da0452119d04014ab701f781e76919a0278a41401bae8dda420b236780da404520371036d8a6a44af020b41005175c956004f3a37791bbe8d9e03690375c0da207100278a105909a417920802919a0278a4140204e06ec420b21b4008a406f2028122b1c46742eb90ca087f44a7aa30b81e4e94a10a6781fc50fec8fee47f7a55102a5c0e7b2a6d0e1e0bc9040145d72194118ae0ada056d82b781f3e8b1a437f236781c2e0e2f09168b6f862b8541c0eec062a43cc246681c5e913609e3040142492194118ae046e046f011c01d2e8fe643faa3ffc1ffc07fe07fd83fe80ff80ff707fb0544c0e8a897b024821b791b3c0e170717848b42dcc12450ae2059844a7012250fe4853503fc21d390ff284ce03fd0fe78200a2eb92a0084c204c301df01e1c53ee0ae205984447853e479fc367871b413c5226c44aa23344d3e0f420f370a4e87658a4e053441e3c079503c623cbd1cae074a03c803b981e2e85180a71a14c014fc0a7a03b22532478d41005295a0f1b42a881910143e91f106f3a1bd1082c8d9e0368011480db20dc6097688ce82b88223c2cc4528429908530053d814f814ee0f6f43b8a2398244c52f829860776074d01cb8a5dc501c295a0e9f03bc81cc4a5dc3d3d280e14ad1eed04014a5803d690f30919a0278a41400dd88416436801148a514501c295a14a80f3504914a20a253816fc8a660913119a0278a51050dd8888f036801bc895f41458145e1e6214f605391d9f097b23d30bae45e302f1c0e820ebf0a488796820021160a3f4327d1ace8cd627b5040042d2051d908b0045905cb82d1828f4142c46cb21b311b368cd6066d819c00cf20d56066d0343c081893ed02cc2106823341245193e85c826f706701a1f05190a39942c84df0416820021005092285d646cb2365d0d988d9a46cda33580cd80cdb066f019c00d1006a106ab035fc0cf00695066d01ae40d240d0f0318243440bcc0c3707efa2ef90f4484f2029f017e4286c05cc05a3024dd287c84240201011680f589441444785098082c899e092ba4d3495f415c42cc41568155c14b20800840c445b2226c141c85984557020ec4abc12450b90095f126f05d6460781828177c86b9466d81b3027dc327e0800845809f6810310870119a0d9c8d9f46cf01b400de206f4028022af850fc100108cc895744870106043fc33589edc1688597c36591b2e86cc466b019b019b60d7f06ad01ae40c60859427e504860487029980a588aae12af04de02a8813c127d0287a080085d6460781828177c8d6f46bb233580ce00679066f8119108ca882f0433840c8248a4df464fc4f9c2eb41690318c327d1b2c0b970ca904004248a116008b24cbe27c0327e226c379e0b4a863042fc017985df419e42324327d0c628c460ca9049142eaa12a02464287c3d64327d1b2c1952162e858e4577018180c6292701aff0492420b21b390da28d9e036901b781b8e121e123f0401424921bf90e008d9e06d381b380dc406e00887041683352336919be8cd6066d819c01afe06cc06bb12a18200219a81b2c040c4950a10949b94100515ce083f02c7212410e008da70dc112ae19b505d6464fa29b826108cd6068d834ec1afe09d744eb218c90c628bd605fb813e0177c855e435ca19849ad4239852341bf921a4105a0bac853802df032590bd2187215f6105a1ace86b6466b033781ade0d960361135b8200a1bf91bfe8d9e036901b380dc40db60856041682e602e5c126e86544687a19c06cdc4824200424dd20261ae6188e1952149e28da08c88d864338067c8248a327d0d080d96098c893782002219810de1032167e858e438221b406ff4443420b4381d22384bb60800886e0219040c84bb012f0252c4344950c336c0d9819520cc01952080286ce03848385c082c8b67047f82bec2dc427fd09e286f2436806ec86b3a33581ade1267265b0cdb0d050af605a7a2c6d24a41c1a1bb413c20b84097b085392c486b3a1ad919ac0cde06b7836580d844a8608ec12420964247e12bc245e080284f142782134009c0105a126e8448081905d6435aa1ad919b60cde068f01b0898fc175919ec867c466d819c01a3c0d8604eb2275d0c64863145fb82f585df42e6832a419f09864100109228d6f435ca35d919ac0cdb0338019e40d0c0cdf0232a11990892089624c3040042eb219a81ade0d960950a1b0519b60d1e04eba2759131c098f0206226d85df4499c950c24dd08e412320af816a6092284924457022fc0a1284a5454f0129849bc4b802494124925bc845e02be016a50e0c8e0e46cf01b400db20dc60819a25dc12f41296080284924967040cd12ee097a0928012950dc48dc746cf01b481c0e06d1059fa2b9c20b410050db286da46cf01b400d9c0704020b22b9c114c2cfe0802908d085e04168200a20fc08420501456309ff84cf04f18319218c5186c4ad619ac067908cd0460143f05d6464fa1888188e0bbe432a21ae519b61b320922896f025c0937834221a191a1e8cd6066d819c01afe06b906cd81759193e86324318a30d8177c86200ca90bbe43108b9b83192275d0d828cdb1a3d085720f705d6469da34fd25088cd6066f0263c1ade06c205df21888318c2a38098c12840abd095a094b0d3b469f2335819b60d6f068f0499c274c4970360c335869dc456c69dc12450d080690049ba2798112c04f942322349d0cd819ea19ac06a8035602c782d2c33580cd8069006938279827cc17590c1048a209e289df428b04e583360d57849ba22bc206447fc6b7c359d23fc1ada19b61b2219b61ad609d2884e13af0a970a01051909e30561193d0cd6034a050982c72367837f446f884ac1005205a124a0cd41032123e8431436f236786d7c1005175c90924235236781b6c8e1e0369017911b7e0dff05ef0247d10be2c5e0ca091c1064f219390c700642196d040042eb2136809b20bbe4206235d90ce0337e198e18a20da40e3f238304760477102b860b0bbe82492247d092088fb023a84a5836f091f8274a13e523541a3a08fc129614ac91310c950cd61aff048002e0091f82d88115446b416c008c011aa17be1792080084b902af234ed1a7c8cd6066d819a81a3c09d6421a010e4206430dc235641fe175c8c5702f2218511c3c8d9e0e290cd61acf0cd6066f035bc0d8444320cd81a560daa1b5209a204d002f22138820b434fd0c648cde0d8506ce4368a36780da40e36071f847043274449448fc1005175c91d502e1013c522a805e4426902f9c082c86ce4368a36780da40e36071f8470464f4105908a2129608a413fa0b8445560bf2283a086a043a081905d6469da1a7919ac066c06b7833b81a4e0bbe4228030d84fbc1b090abc8cde1a7f04a5445f112a8328219a0199e32da20501c42175c85e448be11b986cf06d9824922eb90bc8919a470fa1c41117606d00369023390de80dc70453827e8893c44cc4fbc19b0693c134009a2465a226e105a0bc886d20e210492436ca1b691b3c06d0037101bc8094a8a9709fd063e177d040145d722678133e041642f221b510daa1c4a08028492462b8174809dc8dd74376237691b3c06d0036901b381b5e06e206f3836b81b9c0db60384045c4082c88bb22f506d946cf0e1e8467211a922c488a7022a812950b6488fa02d304318200a124918ae05d2022904339119c88d6421101180117c05b24252a2ce8152e256a092488ce42882229c154e12961b6c235a177c8cd61adf066a466b0ce6827ca13e9186e1142223c452208028492470f21c410e248d9e036901b540db206de06e381b5089e4100509248dd746ed2376d1b3c06d206d381b380dc40db6037001059123e8490441f912b86eb84f08367236786ebc13e90c648d27433606c0869b233586c74129509e886e446d386f0823a90c8824921b881bce04a54553850e86cf06de8311018c5141c8d7f466b069486cf0de786eba41b51b3c1b8a092489be045d813c1119c90f74453838790e208d9e036901b781b8e091f447d04a5886b85d683108bbe8200a1b651b6c902746cf01b480d9c0e1e06df8376821ee091f4248213c10842085e082d0dd709dd061c18bd04e20bc90bae4613018402f2410010bac8b0e42c32439417ec040c42b80bbe82eb22ef90bf4064a4647a14d8637c2d7c819c17590cd48cdf466b019c00d4a0d7f06bb016190c62863245fb017a85df435fc318c18c50c648621030d0bbe84df04f086cf06ce82eb230380c122efa092484520423a233908ea08be094b04a5425908ce8248a2e1c64fc1245193e8ca6065389378248a3eec1f0c24de19ac1a96080290b10248236fd0dc086d206d3836d80e0008d64210058e8200a20fc084408d6484b858e82492235908d48454045d04a58200a4270123e8dbf437021b481b4e0db60380011a9085c2c6e0802885a042f811a916368db643690dff85d721844183c1792080286d9036f011a910b4247e0d9c86d146cf01b480db206de06e38247d09208492446b211a9095804b2094b0b5a061b863282d882b982c742d6c0c1a161608028bae482fa36780d9c06e2070f0105920da04f143090307c2f24100509248dda46eda1b481b4e0db603700247d0920885a047d0233909581296080286de06eb8247d09e284ee460f8217820a0105a11fc04e0048fa13b90dc08da71bb70bae436721b511b3c06d506eb81c4809e286120bc904014367037781bce041644f3827181176143a114c08ee024822eb90dbc8dbe46cf01b401c3c0dae02f2215d4423c10050924846a446b21178117e08a6022a01059094a86d143690dc785d721b651b6c8d9e0369038781bb404f1427721800184c1792175c8650430b0186013fc1e8a080284924222011144674336c34342eb90d9c8da6436a236781b4e06d506f7837b80e24051c02f2217b8527410010922866a0342010310faa24de

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18414 22509 == neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18414 22509 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 13 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 3 1 (by decide)), (sz.scIncC 4 2 (by decide))⟩, ⟨(sz.scIncC 5 3 (by decide)), ⟨(sz.scPropC 6 3 (by decide)), (sz.scIncC 7 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 4 (by decide)), ⟨(sz.scPropC 9 4 (by decide)), (sz.scPropC 10 4 (by decide))⟩⟩, ⟨(sz.scPropC 11 4 (by decide)), ⟨(sz.scPropC 12 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b47 : f 47 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b121 : f 121 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 95, 97, 106, 113, 124, 128, 136, 145, 193, 212, 215, 242] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| neg 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 95/2=47 by decide, show 95%2=1 by decide] at ek; simp [b47] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b47 : CertH5.Sinz.extAssign p w 47 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (47 : Nat) = CertH5.slot 46 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (46, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 46 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b47 b48 b53 b56 b62 b64 b68 b72 b96 b106 b107 b121
