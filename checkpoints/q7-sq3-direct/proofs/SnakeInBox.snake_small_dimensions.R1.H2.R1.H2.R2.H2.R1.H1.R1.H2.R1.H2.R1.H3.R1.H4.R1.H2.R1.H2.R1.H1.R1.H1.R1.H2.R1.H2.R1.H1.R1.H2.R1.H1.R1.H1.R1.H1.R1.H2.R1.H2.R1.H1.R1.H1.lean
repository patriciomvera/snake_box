import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))))) (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))))) (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40134925950981)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000834017453136196747268)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823)))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 113811198697607)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 9346855575561))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 1253401) (leaf 48929945329673)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10671579275) (leaf 12550660251))) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 33537051025421) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 31338833174537) (leaf 31338833158153))))) (.fork (.fork (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402121) (leaf 128104447385737))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964941) (.fork (leaf 33538124849165) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 59926403915789) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 105015105904807)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 31339638464533) (leaf 64325255864357))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322573461)))) (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))) (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135802505322647)))))) (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821735768226848834) (leaf 98531217821732469624815622)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 1646665))) (.fork (leaf 57730333745221) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128107668906181))))) (.fork (.fork (.fork (leaf 128106595131529) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 42336231399437)) (.fork (leaf 59928551710733) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082885) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 130306155323589) (leaf 114912724033677)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61029271330891)))))) (.fork (.fork (.fork (.fork (leaf 52232104534031) (leaf 61028197556239)) (.fork (leaf 61029271330887) (.fork (leaf 52232104501263) (leaf 61029271330831)))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 122609573945543) (leaf 114912858267791)) (.fork (leaf 122609573945487) (.fork (leaf 122609439694991) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140244250521373594172850320) (leaf 140244250521373594038632592)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 53332287332377)))) (.fork (.fork (leaf 53332287234073) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601378972))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297))))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147497805479605312215908520) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452463) (leaf 131407143362735)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 1974385))) (.fork (leaf 62129856946281) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 141303956300021) (leaf 136905775554793)) (.fork (leaf 136905775554777) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084797)))))) (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180221)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293))))) (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385)))))) (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4243795))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201))))) (.fork (.fork (.fork (leaf 4276585) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4243829) (leaf 4211063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4489649) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129))) (.fork (leaf 4489665) (.fork (leaf 4424133) (leaf 4440517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919)))))) (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4538839)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13691347020)))) (.fork (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 11274616867) (leaf 11275624488))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 13825761358))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 109962840309806) (.fork (leaf 14698266670) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13691805772))) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309141582) (leaf 1925211)) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 1925235) (.fork (leaf 38119047188) (leaf 38253281302))))) (.fork (.fork (.fork (leaf 38656098346) (leaf 38790381618)) (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 40133034092))) (.fork (leaf 5210681) (.fork (leaf 43491762747) (leaf 5390985)))))) (.fork (.fork (.fork (.fork (leaf 5472915) (leaf 5538369)) (.fork (leaf 5554845) (.fork (leaf 46176444995) (leaf 5636775)))) (.fork (.fork (leaf 5718705) (leaf 46981849669)) (.fork (leaf 47653020231) (.fork (leaf 47787254343) (leaf 5898951))))) (.fork (.fork (.fork (leaf 48458424905) (leaf 5915337)) (.fork (leaf 49129595467) (.fork (leaf 49263829579) (leaf 49935000141)))) (.fork (.fork (leaf 6021709) (.fork (leaf 6177513) (leaf 6259443))) (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6431319))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x12ec05c0024217cd10a800754076f03c3c0f1207c007c703e5ae6b57cbd1e3e0794028a825daee4c1005123cde6c420a01058112c089b022702278113e04a203a501d300eaa075803af03b181d8e040e049b824e80a2a097602e01654908705f130ba6de6d858d82aedb6840a7f05d797bb509cc21ce0c37b3f30a3ea5de1467f21a090d0a9a2a075ba1d710a700cff068301a181d3cde6e43a8a36dc1b8c06d4081722a6c0c80c9770737231581d3e8dd6028b01c3828041d39a702bdd32f6283adda2f0075c458717b889e445ed61d3d065e6f6b03a7918bc4f30465f82a5c9e4e50fc5249a171851d8f5da157685ec6da1028bcba0e0b3767a194db809e28aff471f238fd1bac06ec073703a1c0e82daba0b405e6e03ae36d08bce84a342f48179fc933a5ea36f5983a79745adeaa6c1f014701cdc8dd6b09d4a75653f24f38bd2c8db744538239c19fe12089d9305ec6da1121ac1d3c8e9f6c1f08ef1237c17b1b684091b423897a5890d60e9e5d16a3a7db07c051c125b9617a531d29d594fc86dc454b0229c0d032992b68405602b5c14fc194eaca7e49e7036dd0dbc88a7067f81a189bfa8d4703688347cb9e0279e1576db42056b93b85145c32c7253f3286c1d3e8ea6454b3541855db6d08734ece832c2da28bc74f56d0ac195749ee98579911d5e078a07bf81f400fa8051502e053cb85eba1979b6845e5642f902f980c820cc703b08145412ec05c02ca9210e2cfec1210bc9e874903b303b980ef2077ebbdb0abb42f6232f914fe5e0f4322819180cd40762077d03c9c0f940fa707e3817e40a2a0abb44bb01700b2a4d385421c017487ff65e234c37a8738bbc28cfe434121a1514dc0538067f834180d0c07be48a0236dc1b8c06d424bb83d690ab293f608028f3e6e98218987b8c874043a123a191bac0dde037801ba81bfc0e0e070b01bf81234be56048da12067abc1454bc16897602e05b5daef817810bbfa897602e01654908717376bbd6897602e016549088404382e9887cc82e001239bbe2892f04bb1654908705d312e9381d691d36dde6a4a70976bbc705d8075d83e7c0a2a0976bbc95b42075701dc41efc0f9ebbcb05d2ba2953d50f3505c02c66210e2e8ac1700a3ea53d62c662873830ded1ef067f21a010d048cff0340834180d140d1a06db836681a5c0c7f6ee612e267ee41239123e3d699fb9040142f62106012f404c00260813081d2e0e9a03b283b380f100f1603c801e54103e082605f782fd8bb5a0eff65afa48290da8868603428170030df654a09cc5d33458d936f81576dd8a03c0a28bc123cdb4202e016549a5fe843802e9013b90e108709470b237580dd80dde06ff03a1c0df40dfb03a10189821682d8d048dae37408f084aa0d7ba486855da1700b2a4d2ff421c01748baac8ad702b6028b81e0cdb420313013c148e287084384a38591c2e8dd60376037780de00def0394039ec1d0e0e3f06fd81d081c8e091a463d96d088f96b8dd032a02e68173608ff055381e1118f4059c6669a11985ad68aff45a702dec943685a0a56b5b42027721c210e128e16470ba37580dd80dde0378037f81d0e06fa071f837ec0e840e470313042d048f8ad8d048da246971ba0b9b03c2211e10b38ccd3425202bfd0b4005c1078db3a0e53f41e3116ff4f32b68547caba445d2a27ad83ad81f6c07d8a79d0f866e8e22dfe7ae41450ba48dd160eb55d206e8b077487cd22dfe9e5d747595c60f86ba355d1a47c322dfee6b41700a4000eb607db5d1585bfd3cfada15d08848f36d0809cc5cf7449f81d240ecc0ee603bc81700b9b485122cfed8cc82f636d080e408e464723a37581bbc06f0073703a1c0e840e17085a013c5a6dc24a919755cea42a001d501dbc0f0f03e003e3ae7641001118c4ec9441b046882e001212e6b56d08a48c5b42028a81700b2a4dcdd2da596d74b9be5b66b3fb075a45d35b56875d01e381f3d658e123cdb420250166803b44247915768cbe44a3015100a8a0546054701d580ee007c107cb81270199e0a7f2daf21748b936861c028a972700f32c64945d302aedb6840f864817261bd1cdc8e6f467f21a090d0a9a2a06eb01bb019fe0d06034301e850e1c0e26068d036dc1b8c06d40320231fd92ee0c56031a01ea10a2c0500450fa114008bc11a20c4d11d2091c8abb6da1170d10b40051529a6a2e981f0cdb822e1f01e85a7ac0799451793890b198dc7825303289890484e11162c1700dac660b0e03dc22cdd0a6c0574280fa17a50a94054923c54fb1a9c594c0117aedb422e01b58cc161c07b8459ba14d80ae8501f42a501524a18653ef02f4a17803112cf3e067f8343c0d825c5743009713c492687a843070b08544028708457dcef8832f22d1918fc8b3e433c01b010cca86841b8f048e45eba18044926860e2e2221688167c8468436021184940d6d08168ed1f802280221d9c10921aa3c00c5e2e1d14f583ccc13989e44865e6e01b3cc10a913cd20f88dc2f07c321454174d4d36b6840b1b2dd481e65089205152c6634d35b8025c0e6e103700d0a384e832bcd87c5820022aed17aedb4203d0a28bc9c48304c298081f1547e6845e2514233fc1aec51cc43080216c2c2d6d08b806851c2bcd81f1594fc07a1643593b849c4823c1af830abb6da1552b82472247cb7aa8cff067f01a540da206e12df116fc9114e13944d0b21b717b273f5e1576db4203d0a28bc9c4857d05d82015240f8abff04d84129780db8a027434081a6911541979b6843a3e428e01524af3607c5671b13a0c0bd285e10332a325a74fc343c1a34069906cd836dcb77e8bd76da10e8f90bd2851c023a015249c74579b04a7a1f15119e05e110e928ea1183c8b9e08008640462b16ee5114e0a96a2210abb6da101e85145e4e242be82ec1008e8054903e2a253d90d6045003d4214012efcb086091c8abb6da1013980a285b822dc0a247ca3ea58cc43e2a61bd439c5301467f21a010d0486854d1501c8519fe0681068301a180f4286ec068d036dc0d180dc6036a038780c80c977062b01ea193f0851602280500821c58cc855db6d08a3ea58cc43e2a61bd439c5301467f21a0934544fcb4390233fc1a0c07a1422f037580d140d1a06db834b80e240c7f6509818d02d061ea2b684056e03ac03b981e2c07c007d394f4adae414569a6c3a5a922d6d080eb00771077303e7c1f4f49ca17aedb422da3215b817ce0eae03ac01dc41dcc0f9f07d3d3d5875383b7c1efe07c6028acdf1820036d0d08133d66a48b3d660bd88cbe45fb817f017f40c4f0314018a40c540cd7033603afc0ec00ef6077b81e441f1e07d203f081f980bec05f80667019a00b80051504bb14f300fb28abb6d89b28d50c38589e50e7060d908700f3b5ec9233f90d008682453f033fc0d020d0629c5dafe855da29fc175e589e421c16c2d30dea1ceb3ff0f3b4313169797b24d38b07df36b6d0da286d246d3233fc0d020d06068d01b041b6e068c035501ba41a5c06a406bf83718167c5a5f424722aed17ae865e431f0317818b6062c03d3227980ccaa493451781844183e47b607aba792c1ef48555067b22f189fcc126a17aedac846cda1b391b3e8cff034081a101afc06c2068f036ec167c5a5f462f0316c0c5805f44308da6dad56a33f90d048cff06830343c1a3406c106db834b81afe0dc6059f01001091c8bd7432f347e00bd2cef30443a17d110ae3d7642342316c08a862160800891e455db46c90bd28b0e02f00a46c1ef4da842d48011a108a00836022a820690f4c8856051787f985b1a1574447f8251d153e4472524321c3909993be208008401422f0215c16f6881a4394b3421083406ec02408375c20cc100117ae8d1a468db69a519fe0681062d818b00d5c0d7e0c44a1a680d8405f4459f01150a3f00611060f820693e80842c3e7f048e468b93e796e9d3f9e1a348d1b468fa33fc0d02068606bf01b080dbc0b3e1ebb50bb855db67fcb40e5a0b6708898b09f884f2207df21e99145e5a100200217a5161c05e0148d83de9b466515442ba138fc99a6881a439021c851c8c8856042b837580dd80dde0ff3011a10dd417ec437881be81c3c0dfb022805a082a2810aa091c8bd7432f2316c0c5805f467d0968650dc286e246e3233fc0d020d0606af836dc1abc0d57063fb3eed0cf04d350613825780962571a9f63048e432f328750cca8db745e3033fc09348d179fcd065e4368a369919fe0d0690274a036d02b3b809dc270b2904847ef94074a0343ee33b8035c8cee10dec9cb4a51a1289a7db566c8b3e888d603bc167dcb3556672157684422cb20774855db66cd0884186f467f21a090d0a8cff068301a180d6a0db706e301b50b3b68edf077d81dd5175c53d628fa829fc6c0424cb5b538776acec21f90a4be1f6a123c8cbe4905031fd0c808634062b166ed176e05dc05dd02eec0f8c07d845d714f58a3ea0fb743ef21704161c0b7765f421ca115f40dd627f201c80205d4c06b36e87c25392a14d68f942aed175c13942cb249a0acd2599c8200a17b10ae20572057301dc81dce0f7fa7e9048e6cd222358092c077803be58a09f2aa1a150d0c06d4b33f499d499759395ff222c78c19d6658b3248efb03ea01f69a48c1e7a11ac077203ba34918767c10050bd8d98942b8815c815cc0ee707bf81f469dfc24791576d96e425003b7c0eea87685eea029f8175e24cb5c202cd20933ab793076da28bc145c076a476b21520154e0ac7435aa1ad91adecf7c9437596c43e358c0855db659d14fc51e503ec53f5855da3ce81e6e8a7fa3e5048e477781de40fa007e107e3812480928105546cda33fc19fc06951f2a861bc2062d1e50f39048e6c9ba3ae80ebc0eef03bc81e381e3e0f8e07cf01f400fc20fc607e3812480928105546cda33fc0d2a06d123d401e71b27258dc20632f2905d352ab820021239b2088409020502258125e0749074b81d501d5e0ebb075f81d840ec40806020312e151a348d1b43472347d19fe0681068301a180d3c0d760368834e80d420d7b036f164340eb48abb6c86017541d368a7e28f2b1e15eb3cbca482945c4c2414104c1a63a1d690a6a0538053751eb855da2f5d0cbcd8db42f902f980c82064206430321c0c880664076301df01df6079407cb01f500fc807e605ed82f7c0cc006621ff221870b1cc8c3f03ed229fe8fdc1e7915768a7e02421637516360bae23f30e885f48c1f690893479608008bd76c662103012f4097b025f01d300ec80766078781e281e3c07910793d236ac5aa15000eaa076e076f81e201efc0f7f03e303e3c0f9458bf27cb0798a3ce91ea10f8486d1467f81ad44e4a85350537014e28f6c1001b13c8817046b01d280eca0ede03b901de01dec0efa2c5022aed14fe58a342e902ebca4fa1dd2a79e077456c251f2855db4fd8767d5bb4add2174d0200a2479b03a8414020a810581136089e044f8128409440760076381038126e093a2b7e01d39ad90065e69e603ad9943039b429c0b61c96b7a56fe69c594f70a7e0d6b82b8493975197e50c329f7817a5a73e05e0148d8ea6855da3addb064075c6c34a28bc1d3cb5fe6741b9f482f63616c6bfc486b29f823a791d3e851c2c1f16139496e0dd60278a39b8841ce7d19d06051c074f360f8496e04f16c27237581cdc0e872c22242d2c1dc2aed0e1c073e03a01298d15b4056a065da140118cc327e0bd8872c072f01cd41cdc05c572ed099a03191283cb1dc17b11c8c8e4746ef01bc00e840e17065d34db91de432f9161c3b0442e081c810e428e4646eb01bb01bbc072c072f03a1c0e4c074202e292e8019b6c0024339033982d6560610ba452ff29e594d36b1741005123c85ec465f35fed17f605fe0322819180cd40cd603bf15bf01e7c848429c2affec174c0fb65cd4818980cb887404743237580de006ea06ff01bf99ab42479197cd79644a3015100a8a0546054701dc00f1207c103e401270199e56fc03cca2aeda798534d47c321898735e563303dc35f316b7a56fe698034e2c161c53dc03d0a28bc9c484cd342ba13d2dafa085362b8494e7da03e854aa7df0abb47af2e2e515b4e556157687c46bdc0d7f80f428a2f11e093890a60207c5643581ea15842a2014384216240cac0dd62669a2bea7ecc12391576b9ea428e15e6c0f8ace8303d0a28bc609823f3422f0f4911a348d1b43472347d19fe0681068301a180d2a0d8e034d01ae81b2c06da036f1399c24d42aed0bd88bcf1d8221706991c1005091c891e42f6232f9aec684c00260813081d9c079003c90207ca5fed6fc05d303bfd0f188626022491f2d09e087084384a385948e28dd60376037780ca80dfe07438ed000df40e1e06fd81d085b1a0cdb485a01e111236866e065da11e10ce404a40254858ec0934ca950f0353cb2b8595bf01576d751477b81da1a79807756af7a11246b7a56fe5265b4e2c933ad3dc0517876a855da17b1197cd70c4627818a00c52062a02fb033381e76d3cc29e721898ae28b5bd2b7f34e2ca7b807a6451781001091c865e424201124a364d719024d339750d2a86964697232fc19fe0681068314fbca1860d5f06af01a081aae046956c4017a5103485e0033d033b810bc042e148d83de90a58ce5e93e730ee6b8482a3c0f6a8997477f3d9203ee3280d6bfc1ae463f793b8408933ecea7994fdeadf853ccabc7045402a4811a91a348d1b467f81a041afc069a036102cf8fa053f109c232e7a8f50d3d62325347d40da286d24acf830f819fe068106cd81b641b6e0d9a275105e9824722568123e56db42b701d601dcc0f1603e003e7c0fa40fa729392174815768ba603e6229fe8fd41005123c8abb6b5221050082a0416044d81138113c089f0250812880ec00ec70207024dcad900a7fad8b05d2292982ebc75b54f30a8440eb6475bb5225ad7a861c23254a18ab568e6d0ad7039bb1aff3a2d855da14700a6c0ea65963a32bc4f568ada023c232e93ef01bea8f50c64a461d951350da286d246d32369dab8c1b520bd88cbe6b3522fec0bfc06450323019a819ac077e2b4c05d36b4ac1748a4a60baf1f6d04016b3d03cf9a3ea479d23d434f588c9487e047db21b452b3e0fbb430e0f2540b820cff0345034687b8c846a43a021d0908b28dd606ef0106a5bb41005123cd3cc07db218987b8ccae503a023a191bac06f00375037f80dfc09475ffdca7d848f232f9abc453cb2b18225180a8a054603b801f201576d34d42e9029fcac7c079963ce91ea1a7ac464a461d81b450da48da646d3a1b510c380cff0340834180d080686068d01b281b360db706bb834b80d480d7f035601b240d0a5608aad704e605d302aed1f0c86262a11155cd0892563303dc214daa95c2aed89f48ada89e1562c42e91494c0bab4abaac50853529e61508aab9d4f30a84455f32b03a1f881e74c7a86325230ec0da286d246d32369d0da8861c067f81a041a0c06840343034680d940d9b06db835dc1a5c06a406bf81ab00d9206852a8b214e1e4441005123cd5f02afc211b811bc08df03b421dd58f50c64a4acf818700ed4b6fcaa2d542b69fbb1ea18c948c3bab9904e62af1957bd1def509a0802891e6af2211b811bc08df023802078082407756a4c8776a7a653e783bd53f28200a17b1098004c1026103b380f12079003c914bfd0ba40abb45d3150880f188a7f078d356d58f50c64a461d956490da286d246d32369d0da8861c029c033fc0d020d06034201a181a3406ca06cd836dc1aee0d2e0352035fc0d5806c90342bc88848f232f91dfe86260224813c10e108709470b2385d48e28dd60376037780de0065406ff03a1c76800e1e06fd81d081c8e0947466da42d00f088cbb5d8206bdc0ce40f1b4b1d912659d061e061576c7a84ba611929187c06d146d331e552b3e0cff068302a3c0f02868a068d01b641b6e4a284697011a99c3e0c5f022f0118408a00c7e4783218d00a2c0a1e5bf984fe82f6232f9a796556b46278335c0cd80ef7a847091e455da32f9aa2c894602a282a380ee00f8643e234d350ba40a7f2a9cb47d48f50974c2325230f80f8a86d146d331e552b3e061c067f834180f42868a068d01b641b6e4a2846971387c18be045e0230831f90f508634028b0287d0e248e2646eb01bb00e400dd70b1d5301855da1e650c4c04492a8c0f4911a348d1e467f81a100d2a069c06b79549c1ebcb8b9456d02b5dcaad54700f50ad69275f01ee1a602055403e2a2b1d0bc4054a3feb048e42ab12d9512bd126e08c40461a6630bae048f22aed197cd4ef45dd81de80fb08fb7453f94fc9a3ea47a84ba611929187c07de4368a36990da8c7954acf818700b820cff068301a180d140d1a036c836dc94508d2e034282c389c3e3c78062f8117aa27c10010802848e448f22aeda856846e046f0237c08e0081e020901dd50eec8a7f2a4cb47d48f50974c2325230ec187c0eee4368a1b491b4c8da7436a31e552b3e05c1067f81a041a0c0684034301fb10d140d1a036c928a11aee0d2e06bf81b240d0a0b0e270f8317c12b608be24f0816140b3c05c4040d23f3d1f9c8fd647ed338fc0fdc87fc07ef23fd81fbe87f903f823fb80fe48fe743fa21fd40fec87ea47f7a1fe00ff48fd747fba2d3c1ff48fdb47fda3ffc1ffc1ffa157687685eea0e6c8719ca4cb46fdafa9d1bbc05690517839186e90876a67418ec1077741005123c8abb420a810581136044e044f0227c094204a203b003b1c1d6c8eb76a26829fc175e4a1803a722aed0bd8b9b4185b94fa8158e8a8f2a2dae9c10a94054829f783a7908d2c42d451788f0408c20b0e02e085dd976088e9f4390231dc1bac7dea1576c4991aff01d711d3cbb04451788f040e42a2f6437603199ff8c5dd90c6831fa1576865e465f347d48f50974c03ae21b451b4cc7954acf82c380b820cff068302a3c1d3cbc424345034681a5c0dc6039421ca59c3e4a130332a37580dd80e9f433a81c380e8805166ac50abb6a13149c90ba40a7fa82f05ec465f2313c0bed5072a7ac35bd186834fbd9f88d38ba7c907d96501b1265a3ea061c744504004200b4fdda3ea47a8632521b452b3e061c067f81a281a340d3f2514211a908bc0459420d0107809d284d429fc11f981f5c9f98020ca1630090211224437b3f196c6cae328f9547ea9f3c29f89e993e560fa207d4a77f07d85cdb52a99cda3a2d868d2347919fe06840c44b0d182472257c0963126a15768f37453f53ce862d8f5d861a0a493468d2346d19fe06819e4d0bd74acf8317808aa3d76102ecf48827351f7a9e90170012ed49ca174c07cc4224d24685d3527d83ec93e5479bc2e9a929c10050bd8856e02b8815c815cc075903b903b9c0f8207d104bb14e290ba453a3427314e941f34d1f707cdb47d40f9c85c129d3218702414a1ce02cd21b450e408cff06eb034681b3607280234a1179e2154e9232551e95087133f61e6c8ba607cd2112667ec10010cbc846a4234ab62061a036f0434b234b90d020d0606af036680d040bc7440d2155419dc042e042f052ca79aa62ca6c7b49f8a4a6535442248f9a82f6232f90c8a0646a54d0401448f210581136044e044f812880ec00ec7049b83ad9943051ce05d794dc0934c4d909b0f51b229b60eb7855da28bcffb432f9179e39bb4fed138dc0eb885c11d8222c382eec87204390a39190c680dd603760377818fc8726073301d0818ac40025b0f05aca92981d381e7c0f36079d81da01e7549a2123c8cbe44a301d580ee007c103e403e5c09380ccf29a0949943ccc2aed09cc0a7e292983e190c4c044928e702ebca65c1fda24d301f11940ecec70a6b81f157608cebe0f510abb42f622f3ca36407c45d27a14709c6e07c542e094c050e428e464723a1bb01bbc06f0037d01c981ccc0e7a073f01d081c2e0bbf2987a2b6815ae0cbb42792183064fc1005157685ec463d92df908f08afa0cc10213c16b684f242b6028bc9fca32ee0b8347a2a39a1f1608028abb42f621060098004c1026103a681d9c078903c801e480f2a081f05f794acca56884e6292981e31a39c053e031302ebc09e0a471438421c251c2c8e1746eb01bb01bbc06f006ff03a1c0df40e1e071f839f81bf6074207238b6342168091a448da32eda58a39bc05cd8327d0b38ccd34337134c815fe85c11e37091e465f2e6f017360784464fa11e10b38ccd34339012a4a3640aff4b1d817040f02ce831e3752651dff043829581495477fd494c08921e320eea07d907db52aa858dcda883ec527283f10f680a3ba3cea15768a7f293d949f81e7cd25307db22ebc0c4c065c5ffd81d011d0c8dd6037801ba81bfc06fe27de8f9581edc87be693fa7f6817ac8d9b43672367d19fe06810342033f80d2a06d1034d03478a3644e2b27594e59a9318bd682735265858d830fe6d4410e0a4e684e623d2919251f6c861c05d7bc95a929b9a9a92a149a9a49207cc692fa2aed14fe0baf5b035253028a94978a4be0f3768fc9498607ac5cc49049281ea3ee1a2b940f174da3e50438292a83cdda4b247d38885061c055da2ebc14feae32a3f319260a2b494a16373d6615768a7e2925a1898a48cad9042ea9f98a7caa1f31a48e34c48f67061c95910b1ba3cb040045eba103012f4097b025f01d300ec80766078781e281e3c0791079381454a45085d2291503bf9a45c84382324b110a3f342aed14fe0ba628f90f17a91282e9a905d48281dfcd223455da29f9f7542aed14fc0515290922b5c0ad80a2f051701e010f048bae19b08b368713632c70783b2ab43c2c2eb89ec24a1445d70cd849ebeacda8d0d51e51e2f051402e0147fd0a6a0a6e029c01e151e0eca10078ba110a3ced47cd2e9a0c3f078ba2ebc888547ca3f1e482aa3be10029f98cfd524152338251a4b669ff704ea85d78d3a095a62aee3454186f88390f6f650807ae85d781d49807c1d421674859c42be4f56855da139814fc062628eecf4c862f3d16841b015e85a3c2479197c85d805db8177017740bbb075d81de01e3c07c607cf81f90093c05d5a38d05159c510515a387048e434a835f80d8a049a42cf35608242025d80a2b470a9e6a9342157685c028d8a2b5c145e0a2e03d2a3d59a36a4a1b1c5cb2a2895161ef27172ca8a27c087bc82d04fffa8bd83edda33807de42e08100576088b0e03902391d1bac06f00375037bc0e500e6e25362385c0b78881b16d9046682d7146149d8eca34252f146211b6e86dc436f233fc0d020686034a81b440d340d1f16383420c44541895404f0c7f653a818e5eb5ce9359d0607a563d108fcd47c6045e07ab283c80c7287c20b404fff68bb298b19e6ab1620fbc8b0e289293f109e444e11251312090973c87a542f4b3890166e8574282c1455118b65161684194169157d4546091c849a4c44a12c4178c0cff28a881ac4a0b4cfb1054d21ef10a3917fe0c808db7669d06dc8200217b1a280845402343290910ae062c040d3291d0834060e27f2129b117fe8dd6060bace08200212390cbc9889424d233fc178c095e02580357c1b6e06654234231fd0c8086e246e3222980c5806810683020699a6a142a06af0355c10b5431a1576d02f282c142e8a0b48abe287e1443919fe0d0f068d01a64a22650ef2844215a87172ca8a94110400422a0c3b908d088573d8f048e468b81a541afc0b3e287f2247c08a8115e43612361d0d02068403440346c1a6f3ce2091cd0ef09350c5b275ba33fc1afc0b3e05a321b091b0e86810342036bc0db80dcf9d690400424722f5d0cbcd0c302f4a2f183112895e02580199519fe06e246e32371d1a340d5f036081a041a0c068402342c3410d540d5e03410355c0d4a06c0022a82298167c09e6040d33bcc168c885a1249a18f8142c0c1f07ab327cd5ad328221b3686ce467f81a041afc4f9e036102cf89de6924e151e055e28329420ca110d0ac02f4b3d2d1b368cff067f13e78608488cf3f610400424722f5d0cbc8bc60c44a257809600665467f81b891b8c8dc7468d01ac40d820681068301a1008d0b0d046af01a080d800455045302cf81534881a67798147010b4249362ff8307c3e7e1ef20cbc9168272ea17a50cf1420215768549054b50628200212393112849a467f834b91a5e86c106db834180d080c7e434101b0018ac0c5e031602cf80f4aa49345a3a183808a008a6040d221582159364e15768a9702a501e950f68b87c44cb82b6809e487085d3d0e16a81c14120563c12390d6a86b6435c3402d19fe068103430247c1afc06c2036802cf80bd28b46462d9889a821245a1a004055603de2b5a47ab419790bd2ca85033d019959cba8bc7462d81b319a1e93fa0cbc86e14371233fc0d0206b506cd836687a3e2b1e17ae85ec42ba03018166ea49343902391d0c1c0dd60378039b894d88e1705ffa2678279540080bd2d0144370a1b8919fe0681035a83668158e855569c5065e68041402c158e85550332b397518b60c969e49048e435aa459435b419790aa80bc60563a199518b71f2a0da0916843432df082472197917ac9fda24d32366d0d9c8d9f6778833fc0d020684068b835f80dc206c2068f019959dc64f35059f13bcc4926cf9e448f811524fc43058633c10051cde8739437601bc01cbe0ddf17958b9e84bb01700699817a60e5805c5884708e7022b4a828368a36990da88cff068301a181a340d2e0342b583a5134bb4a324a61bd19fc9a2a067fca2886ffa1bb06f3434691a3e8cff034301b440dc206de943b0abb453d3895832f217a57ad2867811fa0d9a82f6232f9189f340237b21c2c396904004247219790ccacbb34370a1b8908580cff0340820691a340692041b023e912b611a218dc04da251b0c7f8247219790d2a06e10374062240934ce680ccb0f7f9be33eea04bb017009eb4077427b8218707ce80abb45d713afd3f3032c719b092a991eec8a2e051781ea91e8e8aa716b5a1ad50d6c8d6f467f81a040d0806d1037081ba00d3406e606dd938e89c70188970250abb45d7126dd94364f6119b08b3683f3032c7275fb2a991eecad6b451702a9c3d54b6357dbee88666c22cda0fcc4aa682ea4f5985bf82e989b50cda95e534a96083305ec45878162017fecf5008a10e6e8200a17b115f4057c215106269def05e946cfac7948b4411a91a348d1b467f81a06794c17b10e108e16525ba305e3f2c36dd0db88cff0340862250d353bda93f08468445f9ec79217a450865f832589e4e28ec8d11065e422a845e80bd2cf0b0332b3c7e781435f80d8442f29e422f5e1afc06c29e23054c0f2da4fea703b5fe86038180a78841979197e0638063f236dd0db88cff0340835f83112869a036102cf88f492a0a167d3bce08aa0a9704fd31f893cb2353e0dc286e2467f81a041a340db706cd011a16f9431fa0cbc867805e3031f91b6e86de467f81a181a2e0d1f93f10dd62f8f0bae9d8b0549022a011d04a7c2f5d0c02758a17ae8c5b0fed02f597aec4b7106cda1b3919fe068106bf01b440d840b3e3ac747e1431c47a9a4359f77820021239279c4a755aff236dd0db886de467f81a040d0c0d470368835381a3e4ec942290107008d088c602310279c7050126a342c9bf8401b4a074fed4a75822482aed7442479959b0815b2570ce885c5cc1c811c8e8dd6037801ba81cdc0e175b650dae06db81b9418fcbd7637f9048e46cda367d0da08cff034201a181a2e0695068f01ae05ad68554055381269114f27e20cbc8bc75eb4bcaa824722f5d19fc069506c70126908e84e8f10ea218f8183c06715249a37399c588d061b2f0400423006fe01034894f434d234d90d020d06068d8365c9c7e803a9c6c054802f4a12390bc405e12737232589c70862e0372a373951d80cff06830f5d80d2a0d8e06cb8924d9c58126a0cbcce1c4332b38e90dc28cff0d330aaf70710549023a138b09cc2894f464b4e5b8364036989c58e05a0a6c14b2091cb0de0935200e42288af782002123917ac8d9b43672367d19fe06810342033f80d2a0d8e068b01a680d740d96036d01b981a3c4e3c024d327d1117c081a64f0843590800883a041f046aa7160e001c0b411d0114f2a0a192d1f8a17ac8d9b43672367d19fe06810342033f80d2a069a068f4e2b823a4e27a70d28c2137f0ad02174f1f0a17ae8c060301200e83902391d1bac06f003754a2e854b81530971217a6091c996b0cbd048e46cda367d19fe0684034a834780934846246110695469721a6119fe0d060343036dc1b4c06e4943b085621590400562c040ad18bc04552521236dd10740cff03689a168200337d919fe0d1a0353011a19a1c45c60da206e10d0b24e51212f343a091c865e42a0015040a840a8703aa81db81e1c078807bf03e3c0f9207ca02e0136f89bb8861c031301f09174d36a29ba207c245d3136a15e5286d1436a233fc0d0c0d1a0342cdb2855db370515ae0a2e051783d3d0f40897626de82b1d8cac0f6f42ea87e6066902d908fe305d50fcc0b6423ccc29f855dc1ad50d6c8d6f467f81a040d0806d106a7036ec970eb836217709761f2a91980175c3cfb0fcc12e0474423361954d09763f1f048e66c2a15840ac44d9d4497812609a028d9f43420347a5c2c12398ffa88d6024b024b80e940765076f01dc80ef1364a941e140a175c49b74b988bd68200a17b10ae20bfe077383dfc104e05fa9a61075503af4a078247219799adc85d9075d03bbc0bd08d9b46cf2367d19fe0d060342033f80da20d7b06dd8145417ae8c7f5f2a816497fda417a091c8bd7432f334ed0a80054102a103a9c0eaa076e076f81e201efe07c607c781f28124e0cc626a4a289c12ec0ac7435aa35bd0d708cff034201a180da20dbb03680190118fe85ea462d017d10c6cc266157687a0428a829fc9a8647890f310abb45178c1305b1a4a1644bb010e09a162b1e0a2b34ce19fe068106bf01b08167c2d1a17aecd110cbd4d1d9a4b47ef12999fd48200a17b10ae40ae6057381d640fa20fa603ea8104017dd33ae12ec0bd665ce8367d2e620684068f12e16503c123911ac049503a501d941dbc077203bc1344c175d26de2e62097617ad0676030934ae867f86c1820021070106c13ea0d6a8d6e5b308d6f839421ca51bac06ec06fb837fc5b1a246a972817aa0bd88bf702fb4a038200a17b10adc057102b902b9815ce0bfe075781dc80f140fa603ea81040104e0bee02fd0145415768a7f05d7132f112de2d8d46ff237fd0b800dd6037601c801cac072926649330c1f36ca26162c12090976a87ce666903e690c4c2cde18f60bcf058d8d764170e0c7f431a017a50bc02dde0c380b3707cd2f3515e5291097cab4cc123ff0f9a859ba18986a7a4bb5651a07ce82e002f5d9884861c196381ee912ec4c8d03e7332990b402f315316218040c7c0d9b4fba233fc0bc20555036881ba1c20c3e6d98fc891e465f22cdd0e40872147233293d1bac06ec06ef03a1c76800726073f037ec0e8410b4048da6bdc19768956064fa19c85ad4247998fe0f9b654603e69166e85c10390b293d32fe86ec0254825580e4c2d5a98fa4a8c1f35048e448f232f9166e87204390a1c891c8c8e476527a37580dd80ddb06ef01bc009480e0e0386039781d0e3b400382838780e3c0dfb03a10385c974010b403d82246d35ee0cdb465da14d80954066e0339131381e8c89a7254a8152023fe049a479b28739885c2aed989009a60281258ed0a2c13d215768a2f0278a140115b68a1709cb4bde07cda25d8123ccc2946cda367d2e6247ef067f81a10940e87ce467f036ec174c064047cd231580b824be865dab29b912ac062632ff0cbe6602219b817ac85e945d3017801f34cc1803e721704166c872046eb039781d0e24840b9d4a3402f11304158e084a4252782cdd0c4d2ed618feca7525ce32e6416ce0cff25daa1a280c4c49f4459ba1292527c197997d806654370a371919fe0d06068d036dc1b4c0c7f431a02f590bd28ba602f003e6997de07ce653a82d9d013c170416ee9732166d065e65f3233fc1b6ed08e166c98500b5512c007cd32f883af61f3a0b824a6e4252062242f4c24791576c82425b81289858b007ce654092a0c0bd28f4647cd2178094d04bb5451781898166e872043912391d949e8dd606ed81bc0126c0a9f071d01ca01cbc0e87038f0385c0b9c90b4056da13c50ca80aba450d014305bdc3cd930df192617ae865e4332acfb00dc286e2467f81a041b6e0d5e06cd0190118fe862c02fa2309c0c24052c5a7105e982f2019502e74dbc023542e9a4d341b300da206e193610d1a467f81b300da21b087ad3048e449312e151a348d1f467f81a180d9806d1036f06c21eeac1239942e126a0c80c65418ff040042472225c089811a2091c865e4543cb728200a246d32fe8df746fda2be81bac0dde037503918083285880b3947830f3105ae5aa913d6434aa34b90d308cff068301a181b6e0da603724b4b8c37c64a824722b1d0a92054a024d26224259410050bd884c0026081308130c076503c403c581e3e079425a4a1748175e078c45bf92bf90ac413d664d28d2e85bf12b90fe8c2aed14fe0abb659a225bc0ad40ad702e01192930dead8d467f268a81bfc8cff03c0a37581b6e070e0320231584ff52bf4961c4b11055da25d80b80464a4c37a33f90d0486854d15033fc1a0c068603c0a36dc1b8c06d4063fa19010c680c56226c1267c1e0c8f1a428b014390e248dd6037c837dc0e1c4a061237043804bb01702324c2a980cbc897602e00d3308c92986f467f21a0919fe0d0606db8371868240c7f5a11066585bfc7f382b1029b80f0c8abb42e011925087004420c37a1e3119fc86824342a33fc1a0c068606db837180da80c7f43203136089e085591e0d04387943499f0c810b7f044347a582f6232f98fe2c44046fba1bf95714858906eb01bc017fe8e8707430326905f52b2915b42d8d46ff21c091bac06f003a001d1a524417b1716632fa15768b1b061f81e6914fc0976255e01454957607a24517882ba50ac145655452aa0175c1f98055da2e9874ec3a2107afacd84658e07b96553228b80f528aa716b5a1ae10d0c06d017ad043805d747e68200a17b17d444807448da24691bfc8dff5253a12041bac06ec02fa810650e100e0f042791ff832f21a550d308cff034301ad40dc82d6b42aa866585d33d158553ad6b86578120812348b9f51e60df78247212c42f4c2e9a3fb42a584a7c123994f8891f947f2c7094eb441e12372c58062f040ad934c8db7436e3295c2f4c190118b40640463fa18b818de0636695d0b0e25278b368200a1ba81cbc17c1083310d84241037dd47982e7a0d34253e0df20df7023c091b83e22b1603e2c343d0d128cff068301b440dc20dba36050cff0340862251afc06c2037302a5c167c9656123c87204723237581bbc0dfe06fd9a599f7a0cbe85eba19790be8b4ae5ff306d183202d6353f5a36de091c93ce0815a317809348db7422c033fc8330d63a881c36de174f286619fc86824342a33fc1a0c068693fb0e6e070b810050bd884f15ee884f283450346a4fa433f90d048685467f834180d0c0db706e301b500c80c99f18ff06b54b978d6fa4d349a39ee98eb6825849f498264a1496c682eba403c12390934846193e90baf807d070e470f237580dd80e6e03848b368279414d83de51ffa4f9427f92c768a9b8ff105ec465f218a00c52062a066749fa86db837180da86c0a0fb8b4b91f7d04004234211a910ae119293c610020a329d7293e049e4939149e405eb27f681b3686ce4320233fc0d0206e106cb127746f60d3ba7b822f5a08d0c79608d30400440d220dc107611aa0800865e45eb27f681b3686ce46cf2190118fe8cff03408341818ae0cde036881ae81b2c0d7b1beea1721106e2bde0cbcc9c045eb27f680d9c864043408337979547f6817ae864045eb21b3969e08681030281812001d26811dec0efa03ba21da5174c0976935f1b027ad349ab0767a2f590884d99215768a2f029f120290870d99690482f5a1a0c06828f3718331ebc860d9be3425da4cdc2f5d6b20197a1beec7987d4f0abb64c6a10e08c94366603ec83ed81e6e853e12b62377d0de00739166d39aca4c591ff87a3c2aed8ffc07d907db120341e6ec649453f925d96994986f467f21a090d0a8cff068301a181b6e0dc6036a11fc0320412391576c82503eb3241515b40ace025e0b63512ee0dfe46ffa1c0130de843a06eb01bb01bb60cfe434021a091a0e8685437c837dc0e4a073c039f01d001c4c0e36072f837681cb60738067f81a041a0c06840343017141a340d3f06db81a301abc0dc6035601b500c808c7f4d811136018ac063407d721ea99240048c64940d5456a98845023fc2163008ca0468428e115f40ba0851042322257c0a320f7643280135012b6296a080285ec44278106508f0858c026808ef02e8410050bd88cbe4240812086a98c42b47bb2261c133e04d10213010a414dc04ea45ffa929d09a80656061701441196e85ce42dd02dd8193e8ce616ad0401455da17b1197cb3612449b230d11fe048119a5123751bfc87004380a1c091bac0ddb06ef01bc00df2070e071d81cf80e800dda070d81d188ff00419485a0213c91be8550066da195019748cb743048c9f855db232065f41005123c8abb465f3200d128e8a9f022e011d8083286ea46ed237581bb607040387038ec1c34074523fa842d009fc8502456da13d118cc819a123c8abb448d237dd0df88dfa46eb01bb01bb60dfe074381c141c3c071e085a1225815b68aa6244f0251d08b80476047701ec50a70186f467f21a0919fe0d06036c836dc68240640462fa31580c00d156123c8abb425b02adc5dfc87aa433711f48c37c24791576c876197d091e455da32f912368df7437e237e91bac06ec06ed81ba81bfc0715039203a1c1c0c0e1e038c01c981ccc0e7e038f042d090a40fae459f91fbc90ca487242b201540153e3a5f62b1091e455da2b6d90d40947455b81ea9118c827a08b804ac42ef017a50bc0bbfa0802891e455da17b111fe048102410251d08328a37054f811700958b4d61a6d8177817fe8c9f032b2542848f22aed197c986f467f21a090d0a8cff068301a181b6e0dc6036a0190118fec4d803d5320e511fe0947454f8117009588adb42ef2066848f22aed90660adb641722adcf0b4247915768564054f8d5798ac4247915768cbe456da2adc0ab809475a2a2177866dd2064c37c2f5d0cbc8d9b46cfa33fc0d0806d10370836ec0c80b59018ff065e467f21a0919fe0d0606cd836dc1b8c05e94320231fd18b660b21576853e0517920216098b63660983edc1f538246912368401448f223fc09021f9866a50ba605eb2366d6cc88cff067f3e55822e022dc23c47f69ae6410058fd017b2174c18338f3d1f98714b44d818ff0d9b46cfa33fc0d0806d10370836ecd8141828109e269a0c38f57a1bac0dde03a14002854bb83385eba19791b368d9f467f81a100da206e11ba7236ec0cca8611031c0f5882fa4174a3264197919fc8682467f834181b6e0dc68f8707897b1d06b646b7a1a040d0806e606dd87f7e344d1ed4332cf47417ac8d9b46cf2367d19fe0d060342033f81a4e0d1e0c1b47af85570a0f8513018e063fc100117ae8ade056f8b1f8200212397a383d2442352f46424d4317863f413980a28120a8c9305148f39048e425285a58380282b91bb6073820f934dc05bf830fe325430fc69b8fcfa7442fa961bac0e6e59b5083608b3048e4368a369919fe0d06068d01ad41a5c3d244563a257c24d42f1824d425d84e4ac6495a6006b5883e242996c851a188d0e07c245bf91bb109a804e00270813781e9e8a2623ba0b63412ec46f88ee1040142f623a1d3f041d16157685ec465f242d08dfec74523ae013c90e10870a46eb0376c1cdc071e05ffa2b6d156c0a5e066da3269ec142aed0bd890ac23a8a26788e288bff4297039b915b68dd61c770401455da17b1083286ea46eb01c101c76074004d3a2b6d0c18dd2608028abb42b211cd8083286ea4811a37582158070404d3a18008cd88cff06cdc6fe848f22aed0bd8c7204298023f8128e85512393a267817fe8e6e46eb01cf80e807f2e0bd884f2438431bf57b048dd6060b9f7a865f31c5009e4870846eb01c540e340a3605332deb50cb40ce78e1d040142f622678109e0bff484709168200a17b109e487084384a38591bac06ec06ef039b81cec0dfb05ffa306d0850245a220b199e0ba42f5a123c85300245023f88de0e0ca0bd8bdba233321c211bac0e6e074391bbc5ffc255c4a3c42d00c9c0caf196d0abb42f6232f909e287084384a1c291c2c8dd603760376c1bbc06ea038a81c681cdc0e87070301c601d1c071e06fd8b63412ec46cc485a11a450caa0cae066da2ffd86371a56146c3e564200a247915768cbe485a11ac45b268a675ec121590156c055a02450120019b68947420ca339809588450022d022d80f408f87462f2c66848f22aed0bd88cbe432a832b80cb40cdb45ffb1a690ac80a5f02ad02459128e8956033a231580c62063003d023e1d08aab19a123c8abb456da14c50aa2e09a153c04ce05272296c56dc2aed197cbd82464d8336d156c0adb4291053283202f5d9249cb63633e410050bd88dfe4380237581bb6070806ed01ce07b7c13ca0bd8c6684375237691bbe8dd606ed81bc00e10074003a281ce409e284e105ffa2ebc88f42f5d0da210bb084605f485d78cd21f2b417b109e484f14b6d2133809c2429e08008abb4517028bc1e9e87a042352f49108a408bf103505361d2087ae855da2f5d145c0a2f07a7a1e8118dc0c5a0be937ee42eac0e48273012390cbcc0f542e9118c90932054003aa83b7c1e1c078807bf81f181f1e07ca03308331880628535029c01eb97fee0ba60f850abb6094118810bb0075e03bc83c7c1f1c07d003f083f1c20aa974c453f814e01ecebff705d30faf848f22aed197cc35722eb2177017740cda075f01de80f2007d103f282e9c14fe048e62f681ed10a7043ea0ba610fa00934c46405d301f618bfe07bc42aa10f107b588bc622343507855da1208195e0b9f472f2397d0e628dd6037601bc01bee0dd7038b038dc2c740a361ff9a2b3848d414708bae848e453705d30883843e8024d2155088c843c4020022f5d600c04ec44eba1360135e34f643030132083341902174d06de881a446d429a815800a700a6e2278ab1608a0e45c51a61a3de80f7c0edb075301ee87fef13b60802891e62c6a1050082c089b0227022780ec00ec703a8a1d718b400abb4241032bc174c33cb075b2245d896e35fe1ade83a7918fe8640454d8315818b6062c0a1503a7d0ab205161ff9a1401148f04f615768ace02b502b5c6bfc35bd074f231fd0c808634062b0316c0c5805004a1501c391d3e8dd603890a1fa2b00dbf488e644ee455db15d115b40ace16c6a37f91bfe8dd6037601cf00e800e3602f6231ec09040caf029a2ffed19748c2f03270c4ea2b922e987db41208195e446e45d301f6467960917448d2d2f811dc41bb60a0a193819360a4706eb1062c0de905820802891e62a8220bc08dc08de046f811c01dee077e040f01048863e091746fbad38d9a4410050bd8c5156290114c10ae40ae707d301f54123c8abb4241032bc8a1a8e5e472fa1cc51bac06ec0378037dc0e800dff03a2038dc122e90b40477032dd128e8a4702ad3ff38657914908986c4ce42e2a1cb10e5c8dd606ef037dc0ddc163a21b105ec465f23238899c1f8215768ada05670b6351bfc8dff46eb01bb00e800e36072fc51283d803db80f6b130a080285ec6286215c815ce048222d3048206578ffcd81de8a47196f091e455da32f90a8a054603ab01dc00f8207c807cb81ee1174c40781f0d0caf1ff9a1c691c6c8dd6037601d001cde102e197535fe89d93ff34ffb90d885d307b185d30f7682473131009348695434b234b90d308cff0340834180d0c068a068d034fc1b6e068c06d301b9018fe9b0289ad0bd74c7a065e82002f49108d4845942010107808c8850613ad04820587017411cbc8e5f46eb01bb01bee0dd70b1d3937a24ac4ba87df0ffdc1ecc8f5b465782c38888404822163c440a25901901596c36ee0e348e3646eb01bb00e810bce08008bd7432f217a51b3686ce46cfa33fc0d02068406c7034581b2c0dbe068f0171008d48459441f020ec172e8cde0302064c82308b2dde92411887a488d1a484e1b088247212c07a48840045eba19791a348d1b43472347d19fe0681068301a181b1c06d10c44a34e81b2c06e6035081b780b880c7f432027f7c207c8cde02fa2309c13acb09d041f8b9785d30f8685d30f9a82f6232f9189e062a229d0ba61f5d048e4ba60d31c87d030b009350dba6226a3418131ed00e17ae865e53161117867fe8cbf885304005a9e233fc19fc0d7e059f017a53112c102462d834186b1c86a102762275d083c04d910350bd746dba36e969268cff0683018d40dd006a1067b218504ebc2aed14feb6060bd8b361081707e60714a8df746fda1bf957148dd606ef01bc01d0e0e460743042d0166e8cba460ba3bc83ae21189e92410052034247a155e0bc61a44817d1692e13330da30401437503978083284810ba1091a423b2f2b832f3065c2b2084ec467f813181b6e353c063fa19012056062e1a57219e5a01433fdba7410050bd8841802600130409840986074d03b380f12079203ca85d34091cc3e003c2214e02e9834c721f501e0587d0049a61fa2375a1b741c481576b5591e92231fd08bc0461031a03c190a2c287a0988419709d90695434c233fc0d0c0db70372031fd826019020a38048421ee02e983c650ec9090408ff03c3229b82e9834c7048f22aed197cc3b904a3a37f90e048dd60378038bc0e8c43c41ed6219d419b68c9b054f0a4e82472d4dd09b0353c42f4a275d19fe06a1434a834188204126a1576854e0477014990e328ddb070fc36d855db0e7d159c056a056b8b6351bfc8dff46eb01bb06bfc070e071b01e057fe604fe43c32114014dcd35e1576c39a42a7023b85e7a149a86fc848e448f232f90ca00caf032a01e1914dc34c721b7237581bfc0e8704a3a336d12b4066e024d2f6b10d2c8d2e42aa81a041a0c069206af0355da70c2aed86cc078645370d31c86dc8dd603960397882c485c502e82326c153c2542219a3d7b83870d7f86ab2046a43c0a190108a00c562c773dd24533a37581c6c8e3746fb81d000dd806f0048d239680e88073102e290b4dcde41005091c85ec448f812908272853502b0014e014dc0ba620db90ccd083004c104c303a681d9c078903c901e540f08878643c62f74909040caf06eb0299d1bee0740071b238dd0dd806f081170b2e12350401448f30c55105e046e046f0237c08e0093e049f83bdc0efc081e020901db10eeac31f048ba37dd69c6e36215768ace02b50d875ba4417b1197c8e6e074382ffd193c336e0802891e455da17b185e08572057381d640f820fa603ea81ec10f7484820657817411cbc8e5f4398a37580dd806f006fb81d001bfe0744071b8251d5b1a10b402ad0245d196e8a4714cd0e6f03a2040b9cde42479157685ec465f30b490c8a064606470323c19ac0ec707b721ef91f6cbdb65ffd8120885ac86ec06eb837fc2c7409475c4aa15687fea37de0df80e5f1c9ba2cb82e850af869868f5e03da81d440f62ad81065781208858e3f73658f0abb45670b6351bfe870043760376c1c6c0e2e63d5091e455da32f9854e854502a301d580f9007b847c32ffcd0904071a471b237580dd80df703a00375c1cde163a08171066c48d42aed0bd8c22843270326c84da876002fc03de90fb28caf024110a51159c2d8d46ffb03bd0dd80a4784dd091e455dad7f80f4c8a9b213d237581bfc0e0e038d01cb01cbc41795ec42251d0b8a06fc42ad017410dd80a6642c503878148c09c7428b1011855da37dc0e1c416d448d2291c0a4a163a4808a375d0acc06ec071b0a66a12f0ffdc1eecc18b06578120882c48dd6037a037dc0e78418f455da17b118f706420802891e455da2f3c1136089e044f83a991d6c8caf0241108b91bac0df7038701c940e64074005df908f515b40ace02b502b5c1974902e5aff039bd1d3c86ec027f238d8148c299a15768917448d211c40a4805251aff0f65c1d3c8eb7427f215b01974859802cc8b5682f621cb01cbc0e6e02e288eec2e841005123c85ec465f22f3c83fa889b044f81d8012740ea6475b232bc09043fff43a021d051bac06ec0396039780e6a0e6e12f9a1c981ccc05c502e8217800b120b0e02f4a2ffd0eb88bce4ac0845600ccc0e9e475ba2efc0c64057c16b505ec465f22f3c83768c4f0314817d80bf00cce07bd21f65195e04821ffd90768122ec186437e21bf91bac06ec037801cb01cbc0726073303a180b8a05d045df8197122ba0b2702cb016a83ee41005157688ef1aff01e99153641cb46eb01ba80e580e5e1ee9210650b8a086e0ba10abb45e781bd81bee070e039281cc80e80393745df832dd0cb8859802cc815b00b54d6621576bff707bb232be0c0c247915768cbe42ee02ee81d7c077a03c801f440fc407e503da21ef10fb08caf024102e7d1cbc8e5f46eb01bb01bee074006eb839bc2c74385b481702b69c8342069618e36de1afc2cfa1a7e86a1467f834180da206e106dd1394856d4168848d2245d697c0a4782c1091e455da32f90ab40ab65de10c7b06fb81cf00e80416d69833ffb12a1105e51bac0740065ba2b580905054e0802891e455da1ba81bfc071a1f2b2251d0ab408fe029a2d2fa09f42479122e891b447f04064b1d4b63572788dff462721bb0185e922a123cbfbb197d05ec5ff9a38d91c6e86ec0378039681cde073102252171417fe8b1a0ba10401455da95087ff6091a5a5f105051bac0740065ba2b3c0ad810b45ba501d150a688ddb021930ae8200a1ba87ba484320833070e470f237580dd8d2762e9834c7032f217a56ab20c7f4320219e07b90f73e0cbc8d3f1a9e013b182548678692f065e5a8f0665820022f5d12f4097b025f025fc0e980766078781e280f1c0f1e03c883c9c13ac8d3f435021a8519fe0681068301a540dc20d5b06cf036e818fe848e455da29fc81fe049a45d303c5d7fee0f07429c017a5091c98894258b412832f22e981e2e85e95ffb819e01e0e8665429c011d131b4100117aec0e844bd812f87fdc275a1bfc870046eb0376c1bee0dda0b1d048ca073214d5ba7d01a8175d038a20aab6641f5f374f429c029b881b687d1205c0d9983ec410050bd88c7b2060a10600982098603c481e480f2a0bef05fb01e110f0cc0b806578120814ce871a471b237580dd8073c03a001d10189ce6f28178406743e0902e06ccc3e1a0bd88bfb205c0d9947db4247915768cbe60532177017740ebe03c801f880fca374f453701ef1195e048205cfa397980e6397e814687ca07e3b7ee8200a17b1810684c104c303a680f1207921ba7a14e014dc078443c3232bc09040a67438d238d91c6e8dd6037601bc01bee074006ff839680e88073116c68e6f112348b2e6749091e455da32f980c8854502a301d580f90374f453701ee1195e04821ff9a1c691c6c8dd60376037dc0e800dd70737858e8205c1f9f12350edf03bc8dea5ba7d01911efe07d06fdd404c43af01f8420aa8d9b46cf2367d2e988cff068301a100a700a6e036881a841af60dbb07b3a3ddd18fec03e07d7a2c998096164a8088dfba08008bd7483ca3098086005f4460789d68247219790eaa0f8f04938331a012500cc2c743a764817239b90e708dd606ed837dc0e002d8d7cad0ddf56bf39f685eba9c950d6a8d6e46b7a33fc1a0c068403688d0340d420dbb1a9c85f485ebadd3d0a7007ae5ffb81f096cc805ea6007a36dd1b748cff068301b300da20d7b05e3a2c990b248581057705f4863fb00150d788d7b467f834180d98068e05e3a2d9de924c8007b84418a1b2c2e5a1cdc0e87081710be855da32dd0cb8867e5e5f0abb456d0b6353fa632de5b0234e874ed0dd6038d032bc0904299a1c3c14020da206e13605182e0d430bd746cf2367d1a0c068406bd836edbccc33fc0cf0418e17ae865e42f902f980c82064206430321c0c880cc7033203b180ef80efb03ca03e580fa807e403f302f6c17be066003310fbbd09cc3f725fbe02eb87f66174d02472fee009348695434b233fc0d020d9b06cd0fdf47ad817aa1bfc0e871d2fa5f39fdb0fdf45eb4367d63223e5e69e1048e448f8fdfc2e9a3f8e429c029b80f6c8f7b4657812087f30048e5f9d017a90bc004b002f10f4911f7e8d1a59e58fddc19fe3937448bacf783ed4b6351bfe87005f9d01bb01bb605ea472f8396c0bc097c67e583f3f468301a087e7c07da481721ce10e728ddb037801c001bbe2d8d0b1d33c1855da29fc7de0fde208703f2d42e905d3469d0d2be205c8b0e0737a7e682e8ccd848174fc207e808535029c029b80f6c8f7b5fb4210e0175cfbfa7ebe048e45eb2366d1b3eb191067f81a102fb2d3c2091c8bae1f7f2e7d86690163a03ed2fce80bd485e00258017887a4884820657834690d1c8d1f467f834180d0c0d7b036f0164918fe8580031a0f48967bc0c9b1c1289179f96bf369f39848e8350835ec09d8bf2e13af0d9f4ba001a1063c8d3c230640cfe0c16a34180d4204ec44ebaf479a50cd3802004d300c18c1001091cbdd81f85a33fc19fc0db61f89a34181acc0d6e06cf036e8158e85ea463fa178812bc063a4487a1a510d0806a202762c4044ebc10011a4e06a102442243d09d889d7441faf5c8247234981b365b720ba4174d1f7802aed197cbefc02f6232f9174c38b30fb505381d3b07b6856d0b6351bfc870246eb01bc00e800746065da32e90ca81f86494f2d81695f0abb43cf2f9500a7c3ee452b62377d0de00739166d02eb8fcc4fb250ba43edb5f6e2b6350e008ddb039c2cda99b0acda855da17b1197cba2105d301f6966c23ea54fcc0e2950ad80df7437f2ae291bac06f0074383a19c544f9c47d24be74055da2eb874ec07b65f55228b8145e07ac47a721520669a3e930c198f9540fb4b2c70fcc0e2951ef68dfb429b02a9c1bbc0a3e429523858130e04d409e118331f2a8fa943ed437dd2146fa8a66c21f981c52a17b11bee8dfb437f2ae291bac0dde037803a1c1c2c0e86085a013c909e2b644197518320d5d3e747d193a7619e0a1ed90a6c32c71ef70abb45d70e9d8678287b642b0014d8669a0f7b59a4024691236847102902261c7cec8dd6038401d0009e484f042b610d98375037f9f3242eb9d10c1a381b3ccc020c4c2cda43ed239b90e70873946eb0376c0de00df703800377c5b1af982712a3e5619e0af95c3db4f975175ce256114ec45e0f6c98331f2a82eb86782be56029b0f7b9a4d84019ae784009ef9214d4157c0a6f029c83ded0f6c8ba71f12210e07c86048e56d5012691a5c8d0603411836824722aed195e04410c1b210e40fb48cfe4340218980baa0cff03408e7d848e20d1a06cd836dc1a7c06aa1d2f295b80bd4864044dd028bc0f5884b0050723d3909ec11a27bfc8caf1f0eaf87c7c0a1f6a0c4c05d574c10abb5f0281f690c4c05d51cfb091c47b763a5e52b7015b0145e07ac5c8323d390e80b5f008158375818fe8fba431c8ec090b823efe5b763e0102f525d01a784123909603d1e7a49048e5efbab6a809348695467f8c1fd986c17a91b368cff034a8b6a881acb6a8174e183702472f78c093486954697233fc1a0c0d1a069301a0808d4bd667a49048e5eed817a969588d9f44ad81a101a3cf492091c895e02583d618247212c4095cd2b27ad231fe0c4c1da20c4c1d3a7b70247a133404cc2197065e5eb4a19e00d98bdac5a8f233fda9e418d86a3cf6b20bd88cbe43228191832e442c1eb4c366d0b888cff1b1d04f1427081380fbe4920c55dc1d0170341d0a1bfc071a5f01091e455da17b1197c864503230323c1d8e077e1ecf07be832f219950dc28dc6467f834181b6e0da609050d4f00c80b4b5695d07d843130f3a832e21d011bac0dfe038d0251d0ab47f3a08a8046a44a7a346d0d021a6a0bd885fc05fd01d81ebbc10050bd884c0026081e194aea13c2123c8abb46ff01c68128e855a0a690708470b237581bbc0e8703a1042d065b429394ad219722af28ba77ae70ef774450bd7463f230783204366d1b3e8cff0342033f81a3c18367a39307f178f07a551f18f56832f219e05e3c7e616c841001121e8488421736ed83008c7e9e922243d2e901a3a157689761e8a230ec187e07da03ad01f080f9807d907d783c5c0ee8120a4368a1b491b4c8da7436a233fc0d020d06034201a181a3406b503650366c1b6e0d7706cd034b80d480d7f035601b240d0a0a7f1e99a14e00f6285c01ac1bc3c9e978f2a1091c85c06161048e448f8f4ad129cf4aa7a522b1e0b8011aa0cbcbd23433d0170046702f1e0b8011a60b8017a60cb885d151e607409aa005e98cb78d1e8c1906958234a11a95e1edf4212b608be1b76848682d72f318fc7af299e8503cdd0f3c079803ce03a6c1d9e0efe03cd02dfde6a42aed7a08879407cb01f980a7cb1a60800848e42e00f3ed0812040a044b81d696ad2bca61576853e1e7aa1d941dbc0ef658d33cf144bd03c3c0f22b1a679b63cd742a001e201efc0f8f03e1295b15e528dda4368a376c73ec10c6467f81d140f5c86b5085a09c950a6c260e1edf0f9e07d7a415522d4bca679a68f1603c621879e64c95b10dd48dd603a00f3340fb2e6aa0c3c3cc943e001f48fcf412393b3caf294368a1b491b4c86d44acf833fc0d020d060343034681b3606d906db836681a5c0685023528304796284b005d305ea8247219790934845402f4adf28178e8c7e465f8c5f861f030ec187e07da03ad03c5c0ee8d59a0bd88cbe45fd817f80c820645032301df81e4e0fa70ba68f23578f60fb6461f83cf90cb8874046eb01ba92b6425d80b8005151e3d8d9987db417b1197cbb52421c0f1e078c28bfb02ff019140c8c0ec703bf03ed90cb8963a482b8740848f232f90bb80bbb075d83af80ef0077a03c801f441f6e87d849eb058e91bae86ec15a2a8ce00e52045e03ef21704161c16f278b207b143a883d780f0807b003b601ed56c0c1005123cbc40444b01138113e04a103a501d801d6c8eb749eb08ce00eb885c105870f1090e50872946eb01bb00e800744737905bc42f005e982f6232f9787885fc75d3040142f62f0b50ae20572075781dc80f820f9a47cda4f58467007ce42e08e7082cd4ee40123c8abb465f2f0090a880a8e03aa03b780ee007c447c324f582c7486ea46eba377d1bac06ec03780ad154670046a4acf81c380e400740039481ce408bc07c5422801e85720c85c10587015b00b348500462b02d3c18fc863416f50401448f22aed197cb9f61df02235808dc08de046f811c00e92077549eb08ce02b3e38d8077721da9122e8b0e054d82b6872e6874043a0a37580dd80e5e074381c60173c8a4f42f238d98b1d01dd008028abb42f62b6043f302d8703eb24f584670159f07d723d1d77808dd60717838f80e7407401cde2e5cd0e888745433f01bb01bb6211f072f838b81cb605c57765040142f621c540e580e5e073703a1c0b8a39bc43a0a1bb00e300e3f073b0eeb10b180b17020ca2ffd0afcee7a08028abb42f622a6c77363b9e05ffa19580ba0848102410122408328a3769b7064e0268018c860dc10050bd88424020ca2bf908620c1a060b81741149c8caf146f0401455da17b1098004c204c303a5c0eca0ece03c483c690f18859e09eb014640fd285c4119c011a92b3e0584078da114013cc078142e082c380fd08a9b03f623f590fe28fe643fa21fd976b48dd6039603a1c0b8a39bc47ed21d050e8487fc0376037781fec0e1e072301fe00a02859a45a78fd7871781c80149c852642cd2192008e20574172f091e5d9a23a681d9c078903c801e480f2a07845da0237581bee07401cde21d190de0070216c6bb37848f237f81d0e2d8d085a0e3751d0c86f0037f02469123688ff224905ec465f2ec8117f606450323019a819ac0ec703bf03db90cb887404743237580de006ea06ff01bf85b1ae25675ee38ce1d8a2ec5c762c8cbe433603afc0ec0eb9e1d7cebb67626874a74e9075175db091e5d76a225809420eb6475ba4f58760e8dd61d812170446701d720e40233803ae21704161c16720bd88e6e0743842d0720c874246ef039181674859c42be23bb8200a17b10ae2057203e083e690fa20fa603d82e70859bce33875ca8cbe466b819b01d7e0ef61abd87dc82f6232f9759e0ed703a801ec50f680f5e03d924f583f303ad71c52acd85c584b6351bfca4a7519c037580af80f66439034bb848f232f9757c85dc05dd83aec0ef00fb743ec24f58568aa338022f01f790b820b0e0b9985bc848f232f974e83a7643aa024ec0cd207c447c324f58750605ec5d50237580dd4072c072f01cd41cdc385b42e2837ed1bbc0e461d4482ffd0af80b3a519c017043e2c17b11bee072003a00246970b68dd743772377d0dd80dde03780397c0e6c072e039c8171475120bff42be01938166e8b9b0cb90bcf032b016240b9c859c42e08bce855da2b68467007c542e082c380b3887204723237581bbc0e6e03a13906855dae8442f642aed1dbc3a06456d393c855dae93d11ac074a03b283b780ee40778077b03be81d9e8774476baa9f014fc0baf747f39f65b21248e19b70401455da17b174a63973485a219f81d0ea11f06eb01c21c25c10050bd887405c2f8742855da29fc747c889603a483a5c0ea80eaf075d83afc0ec4075a474da1d41175e04491d10ba068200a17b173e884c0026081e240f20079203ca83bfd0f18878445d78112409e087085ce00e168200a24791576889b044f01d390ea28e9e45178265c1536921a12ece582157685ec456d02b5c5b1a8dfe4380237581bb6070803a001ce009e484f1465d2d91065dce81915b42d8d46ff21c010e048dd606ed81bc00e80073870fb38a4085a0e210713205ec46fb81d00712a8cbb438021c090c9c0c9b06ed81bc00e70c41a1bb4910771090bae1cf7ae7ad1f3484491e6d05ec5cf622fedcf5ce7a012ece6ee7172896f73770401448f217b10ae2057203ac83b9c0f820f9a43e883e98104e05fa079b21ec1175e0b374390239191c8e8dd606ef01bc01bfc0e0e0743837ec0e840e1716c6842d01234891b465da23b80a4a0947447f11ff8390239191bac0dde074381d082168e376734eb9a91cd90e6d0736087d842248f3a875b211243a741da108921dd672c039ac079ba1e656c0c11244ad88f863f310f3e42248fb6855da17b1197cb933456d02b5c12ee04bc1ccba19140cd40cd6076381df819769fd35b1b040142f62e338731c8ebe03f103ce90f68b86f72a1091e42f62e5c509420760075b23add0e9c87515cb9a1d010e848dd606ef01cb01cbc07350737038581c8c05c50279213c5099c0bff5c7a01384753432ed6ccee41a72c0395503d8a3d781e5cad8d4fcc037f9494eb24a06eb01be41bee07080246213c9133c11e20bd88cbe4627818a00c52062a0336017d8199c07dc5c5f8f3b8200a17b170de393c43ccae5251bac06ea07370e4190e848dde70b90401438401d0009e48cbb5c832266c0a4a0739424621bc009020ddf08332d8d5253a37f90c9c0dd6490f091a448da23fc0902cd2a0bd88cbe5c92219140c8c0ec703bf03db90cb887404743237580de006ea037f385b8200a24791576b8ce1c6a21284094407600208824e81d6c8eb743a721d45658e0ea65c6c0246d720a8dd6038401d007214a11f433f0326c65dc2aed0bd8b90642b638509c3405ec82f6238380e580e5e039a839b81d0e05c5085a0e3750e848dde070b0391871e885f5026711ff85eba17b1197c8bcf05ffa18380cac05891249a16710b9c860102e081d71179c867c132021350137e0e9f4463018e421e29222197c8cba465da19501936336e1beeb86f46eb03a1c85a4e32c1e6e8799079d03cec70923cba123c893f0250384082f6232f971728c4f0314018a40c540cd70336017d8199c07dc43eca6b910b820fbe4f1521178f97c17b1197cb87c1c3d81ec51ebc33610fcc0e2951bee86fe55c5237580de00e870743042d019748654032b1f87999804018743a1d150e8c8dd606ed81bc01bee0dda038138959c420e23d1bac0dfe07370e1180802891e448d2246d11de08ee3073040146fb81c200e80091a448da32ed11de0525020ca10d4278417b10dd48ddf46eb01bc00e8007391bca8cbb83da22aed0bd8b86542b60e1bc70b686ea46efa37580de00740039cb86882f6237dd0dfc8dd60378039b81d0c0cba465da1959937c10050bd8b85a1c2da37dd1bf68dd606ef039b81c2ce12e5e5c10060bd886ea46efa37580de00df7038401d000e72091b4279213380a4a0bff432b065c827924334278ccd843f303844437f21bc1bcbc2469123688ee649538380be90ef703b62932d1bee86fe46eb01bc01cdcde5e17ae8c1e3c9b0bd743008301c4fb418b8338c10050e10870946eb01bb00dd42d9343788138008541066152c08a709f508fe128f0abb465f22b68159c2d8d46ffa1c090dd806f003a401d19244c37581bbc06ea070b16da85eba17d118be0c1e18fd0bd7432f2e02418fc862e0300819950be88aae3c9b0bd7432f218f8183c063802fa219950c040a970ce30bd7432f215303fbe05f45bfc2307819bc31fa0800848e5bf92129411ce45ce69741c4a080085cc44a7a20f857bc2f593fb40d9b4367236790c808c7f467f81a041a0c0d8e036881b840d740d9606bd8171008008bd7432f241886f6005f4431a8199518b60cde02e42172908402bde0800848e4228812941034842e090d048e432f219e009602f1e0800848e5aff02f591b3686ce46cf2367d19fe0681068301a100d2a0d160693834780934846a4234a256c08b2883b090d0bd74302818102e4432f90e340e87088c8a668200a2479105c082f02370237811be0470049f024fc09400ef703bf020780824379217ad0b264302864082f62ae291936064e620d05366e770400455da2f5d1b3686ce46cf2367d2e620cff0340834180d08076a434f01b440dc20d3a0350835ec1a3c0dbb0320231fd6ed68c5702fa231b8184e35d3076b21dd50a2c0bae02352dd550c4c076844eb2107881f42aed17ae865e4332a18e00c6a0ed65ae1a14580c0c0605059301dd5175c04004234add550c4c076844eb229b810bc26ee1576b7485b8182a6c0ed085380ed9174c17ad065e437087edd155c19963fdc2aee14bc32da6bfc076a5b762dd09175e36660eeb0abb5b9d22b5c145e091743b4229b866903b6e08008abb45ebadbf86ccc0bd643baa366d0d9c8d9e46cfa33fc0d020d06034201a781a7406a1068f036ec08d2846a4320231fd08a00c561b8181da10a700a6e076dacd20122e8ace1b87a37580e1c050244c382759184e085e028309bb8200217b10e340e6e0533214c5195c04d405ffa27590c00041e132d04491265ad739669009976bb736fc05d30775855dadafc0ed08a6e076dacd20195e0917456d02b381974ad5614cd048e422a0c34024d420ec40d4d9980eea8baf055dada89174e36ab1b5f81da16b4834c71aac811a90c808c7f4228031586da88516076b231b80c7035371a5ab4f6855dadb3c122e8ada0567368782f6237dd0df886fe55c5237580dd806f0073703a1c1c3c0e86085a014091974860c47790abb42f6228bc089224cb5ae7237dd0dfcab8a4306037580de024b7073703a1c1d0c04f145ffa42d00c3432ea1576b4cc03b4228bdada43bb90b820dfb458703779950c2aed0bd8b68803b4228bc17ac8d9f4342034781b76046a43202114018ac04491265ad7391bee86fc55c5218301bac06ec126181c301c3ccf8a69982f5a6cb684381aff01da96ccc0775422481da1699834c71aac811a508d48640463fa114018ac367246eb039786aba17a60bd88704038701d000a048cba465da18300cac09a645ffa326d08fc2e9817ac8d9b46cf2367d19fe0d06034201b441af60dbb20c905ec5265a37dd0df88dfb437f2cd2057148dd60376037780de0070c0389039b81c3c0e16072303a181974b6435ae7213c50c1892a60bd887685b172110830de8775467f21a090d0a8cff068301a181b6e0dc6036a06c081ddc8b0e032b02cdd182e2ffe0bd8b5fe1a6381da96ab2046942352190118fe845e0228031580c680500427a2d5f0288433985dfcd7a00ed08538053701db11db6b60a1265ad8300894902e4737239bd1bac06ec0717838d9b0241bd16c101bd61bee86fc46eb01bb00e340718053321964527c10e0088424cb580387758200212392b3e35f009ca21b851b8c86e4467f834180d0c0d1a034101a60aca41001091c8db7436f233fc0d0c0cfe034a95ab966d239b91cde8dd60376037dc1c5e0e361265a276813b60531029303b6d0a6c1db208008db75adea33fc087c087622470bd7463fa30986988164a087c76424996902509e5065e4320231fd3fb80c5b1ae1a18d40ccab40030630bd7432f217d1695c86d1433c1fcc8200212391b6e86de467f81a1819fc0695068fb58582f62112449968df746fda37581bbc0e5e07370385809e484f144cd02ffd0c340c360ba1065e5a660d62d698e0cff1aac8d4f00c808c7f43160316c6844d2ba080285ec465f2313c0c54101142802109845dc18b018b64e3a58b419020c80a9a50b4904004247233f80d2a186f1a63811a96afc11a60800848e50e70ad1508d4ad88022a1170830d34b882f6232f917f40c4f0314018a40c540ef707c781f480fc205f6066701f6535c885c104bb08ce07df411a90da28cff1a350bd743e6040c5326017d219b68c660a0105e2023105b582f2894782f002d9c173c8b0e1ddd0db746dd233fc1a0c0cfe0350813b16942275e1576856a056b8b635699a140a08028abb42b502b5c5b1a8dfe4380237581bb6070e06ed353f85538ac7833d34e2820ca22dc2814170459b42f5d1a7e0db704eba309c63fc1979197e06611a8f019011b6e86dc46dd233fc0d020d06067f01a541ace0d8e036881a400d340d96035084f5809d889d75a1021579a5542f5d0cbc8c570338017d10da286d246d321b5119fe0681068301a180d320d3f035a81ad01a5c068502762275d27ac34aa158f0bd7432f2190118feb4fe45ed0d2d5198c067968e3065e57bf8d3d918bea725031a81b656800199617ae85f45a4981b450c808cff698b06ce57be8d9f85eb27f680d9c8640434081b6862fc40b90e70b36146ed81c016c6c428c8174d260247414657c8c2c990b2484300210881a98568400855da2a6c14f4099f0a4d34c708d504d1055da2f3c116e063202bf0140916b48550414134ba1bfd0d9b5a60174c855da1ea90a2c3d1e1a34909c2ba706d918bf182e1af7053805370f5b8627065c867f833f8c37c100512348846122f05c116750dd60e1d05c135c90e0e03890139028842f5d0c0c0c5702762d03519fe34fe174c1f6a17ae94260cbd090f578705ea8200212390bd284b1024d2b1a01034883f020f094f8200211a908d2841e62010e8703a0a53c848d243980900106609622f1e08008bd744bd85d302f4c100117ae8db746dd233fc1a0c06d10350817d112f613b2091c8bd74316019011b6e86dc46dd236ed19fe0681068301a101afc06b2036101a841ade0b3e027622b1d181e098f02d22253854d4123917aeb43c1a2622f782e98342446dba1b711b748dbb467f81a041a0c068406c7056400d640d960350835bc09d88ac746078263c181c0a9a4253200e84d30502848f2245d1bee86fc46eb01bb01bfc0e06252b040045ebad00912f604ec435021a850d020d06036d01a381adc0dba0563a19016842317e0800848e45eba10140bdc33e11a1221b711b748dbb436f21a041a0c06840343034580d420d6f068f813b1158e846a44a7027b822cc197918fe86780bd304f908d50bd742fa2315c09900c0f04c7830380c808dbb4342035bc158e854c023aa00e832f235b81b740ac74338064085eba19790da206e10332a9c955b9c8d6e4303034180d4213b217ae909d67410cff0dc30bd74ba60415467d805f44316019011b6e86dc46dd233fc0d020d0606bf01b080d420b3e02762303c5a3419790da28da6467f834180d6a0db706e309c943aa8190209e814020d9c8d9f57b42f7d8200a11c4108c33d7442b033f81aeccf4a080284194375237580de8112a08008586040d2164915de0d7a56d28b9682f6237dd6690a54246eb018240e580e5e07370ce945ffc12390bd8b1f007dd2cd3d0c38336108170b3680fb4879e45d30cdfd123e339807dface8c1ef684820657824694a848df743048375817fe872c072f02c5c0b8a17420aa832fe467f834fc0d6a06d906db813b1158e864044f78c5f82f1017a91b3686ce46cf2367d0da08cff0340834180d080686067f01a781afc06c5035901b680d420dbb035c01678658a064057b40c5f99a8acdd8206a8695467f81af01b360db7190005ea820027f6817ac8c7f46cda1b391b3caf78431c833fc0d020d06067f0359c1b2c06a102ac2172913ae88e704d7881a8200a24791cdc8738439ca37581bb606f006fb81c001bbe091b448d223fc0902332c128f0bd65905310599778ccf07dfc356d0d0206ce17ad0401487f891e82f6237dd0dfc8dd60378039b81d0e0e86085a032e9223c0cae17ff04014fcc0cb1c1ef6b32b03ed21704161c059c4723237781bf6091b448d21204649484760833048e45d30cc18661a10354fed0c82817acb11e46cda1b39154e0cff03408351c1b6c0d3a06a7036580db409e7031d0172918fe8c7e423a0239c094a0c3f08578c5f834aa1a5919fe068106cd83668178e17aa091c8554197f233fc1a340d9b02f5212c0234c1001091c8cfe0357035d814ac895e023e017a91034858606cf22bbc1a0c0d7b0b21040042472ca81123e05e2195c01f69174c05ea46cda1b391b3c86d0467f81a041a0c0686067f01a780d5c0d7e036281ac80d420d7b035c01678658a32c707bda29590a54895b023e02db910348639057781371187e2c9a09040caf223104004247215580aa8095f03d623ded0b6aad6902c101e7910348c3f5ae70b1b19590cad10aa8bcc2158e927f655d055e1957233fc1a3498520800848e4357035d81afc06c502cf043bc1ef6852a452b2217c12b681521c8c1672646a32444553017b13f30328903ed22e9817ac8d9b4367233fc0d02069506cb040d50b948471023a0246d0f6c86fe58f92b8a9937217b16420103542520229c6494046a448d2346d1bee86fe55c521a041bac06f0034d039b81d0e0e8604a7a42d019748474032b01ed90c9c2ffe15768f4e592f214580f5888c60553811a51ef68d1b53d5ac7d80d02047103db2356c51fcc9710948c876123c8abb465f2c9281234b15846fba37e91bac0ddb06ff03a1c0e3c0947485a0179815b6855019b70401448f223fc0902094758af0419820022b1d0d6a86b8467f81a180d2206ae0368017a517ac85e005d301f695236c7ea0802848e45478157864148ba603ed27e6064240f4e487783ded643a854904a701ed908d4b1c9068d2106519fe0856034881ab9799c40d558e00695467f834681b3606d90234a17a518be0b6718fd0a96081aa1a551a5c8cff0683034680d04c7fa091c8bd646cda1b3919fe0681034a83658206a84a60b950c7f42d905928200211a908d284602b7b0f7b452b214a910be23ea0bd88caf086c2c7152a1419381936c70e0b4030f342d70bcc518bc31e91e9d0a3614cd31e342f1017a51b3e8684068f30d098d40c2450c3831c145478c6440bd28bd642f002e980fb4a73e14c723ded639207b642a4840d50d2a8696467f81a041b5c069206af0be44310417b111de2aca448da19381936b5ee423e06f0620d04004563a1ad50d6c8d6e435c233fc0d020d060343033f80d220695035701a681a740d96035081b600da0103545eb2bcec174c313710350aa602af0c5ec632205e945eb2178060fe8ba6067f81f69631ea73e067f01a540c4c0f7b481aa1e795ff6b12e468dab6957ecc366d5eb6367e08028abb42f4a2f590bc0307f54c7233fc1036041a148d81a541ef6903545538c4b8094807ac43cf21459577c24791576861c18a6817a517ac85e005d301f695236298e47bda2a9c0f58851618ac223fc62bc09474252040d50d2a8d2e467f834181a340dae03410bfec310437f90e04a4a746eb01bc015f6ab161576891a46fba37e91bac0ddb07438bbf90e3c10b402a80adb82002366d0d9c8d9e467f81a041a0c0cfe034a81a681a740d960350835ec0db0103557ec82069626e8ba602ba816082c849cac0c40894f4238811d04f56099607bda26bc274c100119fc0695040d240d5135e09d7435021a850d020d06034d01b081b74272b12a20c7f82472c44961bc103544a70c4551b3e8684068f046a82f4a2f1d29701b32158e86b5435c233fc0d0c06cc036830d882472c341616e0d1e58698ac796c58bff83682c3fc0d0c06b8158f04d65f03085e10350d9b46cf2367d19fe0d060342036d80d420dbb04eba31fd0a0a18ea61ae30ac42af0c378206a84540235234691a368d1e467f81a040d080d7e034d01b081b3e0b3e04a7a2f59171c2d1e0d2a8696467f81a041b360d9a05e385e99868212391a3cb0c64342012c41b3e17a60800848e56c4011a5096008be02f4a20691b368cff19fd048e468d2347919fe068403570367c17ac85e945d30178012bc07da452b09cf87bdc12391ade86b8434201a181a3c06d00234a12c02f4c376820cc10f1274c1239613605e946cda367d0da08cff034201a180d2a0d1e035c040d5158e894e08d5040042108996984c233fc0d982f1e1a34046a422a040d50d2c868106cd0bc7855da16b85e628c5e07a72c0d00f3c8a2f18260b6346066304d182a017a560ea307c434aa33fc1a340db718348469881aac0a008a80ac74235235bd0d08347a08703068467f81a54206ab028022a02b1d1ade8684068f036ed7e5c2d9c63fc10011a3406b506db82b1d18feb028431c82d9c0d2c87ac423421a045ad2083606af03ded1034852a442f8a5686cda1b4119fe0686034a81ae060502b1e0bc4c11a0e008ddb06ed01ce04ad82cda415d3033181c211880bd2840046cda367d19fe0684034e03478096484684216190982f4a367d0d080d1e4c293020467f21a0919fe0d06068d01ad41b360db7069702b1d604c31fe206a84a45faf048e42f4a178816ce103544a704688200212396000891f02f1061bc5ff68462068d2346d0d1c8d1e467f81a041a0c0684034e01ac80d420d6f0259213b113ae8ac7442faf818847102e835021a850d020d060359035b96aacbfdc206a8695467f834680800986f15a2ab6209004bfd530debd56091c8ac7435b235b91ade86b84340834180d080686034d034e81ab606c206cb01a841b7606d0063fa2f590bd28b5f17ed81ed9147e84a53e81051c17d0a239c0af42e5e091c8a8f02a481298129c07b657e4a33fc1a340d9b06db817a518fe8b6708d10abb467f01a440d5c2f9e02f4a1b391b3c8d9f4340834180d080d3a06cb01a841b760c7f431c81eb10a2c2fa803cf2bec50ba4172a08008b9742ba815e80fb4881a42248189810acabbe0800afa157d1813b110742e5e08008421172f0400440d2265979941780175c2f8e03cf2be441ef684820657897cd1bac0df7048d210e17aac14a914ac89af11f50abb45178265c5f0e07da45d30b69c5eb411240c4c04f254c7292dd0c9cab2a5ada206a5b6c251e0d6c8d6f434081a100db40dbb062f864086cda1b391b3e86d0467f81a040d080686034a81b681b7606b8081aa1901158e8a9618bf0d9e46cfa1b411a0c0684034301a841b7606b802762190113de2b1e10be206a19fe0684034a83478206a845408d50400424721524129c046a468da1a391a3c8d1f4340834180d080686069d01b080d420d9f036f013b10bd28c7f44cb22d7c08422d1e0e3097a7122f04004201015e8172e8471047d09eac14ac3dee11f4295a2296100212ecbca221de3dee59b240ba1236891a44778120420cc36582e5487c85ebc1001091cad5456e38bc35102c0817046b811b0092c092e1788a1580174e0bd745eb21b395204ad7c48ac21a040c0406e60ce30ba7048722f592298349e0800848e57772124009220492177da10304c5886ce56be21a040a98069a0239291c865f23a1c490897ce5dd80bd753162b1705204ad7c48ac230180c040c3e02a628b684a3a91f866dcb8d85dd6ade42af3048e45eba19795dbc8bb603c70415522b086ce548121a04180c06c2168d0400424722f5d5d82897b025f03a581e1c0bde02f8898b11b368d9e46cfa33fc1a0c0684034a81a840db00d1e06dd812690c80aec303102110530a414e8088013a6091c865e5724215000a820542054302a1c1d4e0755076f81e201efe07c607c781f28198c2eab03cc214e85b9c909c5b9704e6174c229bc158eadcb46b7a33fc0d08069e0357036fc1b760c7e431c818d80ca20a564295223dc26e43dbd5d262e914368a33fcadbc187022b055e65d1c0f4f431cae86855da1564145c04de173c01f090ba82e84063f256e86ddc2f5d0c6c05f4430f07f710aec115806dd217a91a0c05b206bd8b1f8200a247915768bd742f6255e50d9c8d9f43682a40922b08681034201a180c000c0706a7036ec0d7009f6063f29c950f408634029c81eb9132e0a9b04ef21c210e148dd606ed81ba80e24071a073703a1c0e3c2d90028822ffd21680adb46570259c0a68886740a7065e571f0b1704c58a90248ac2b5f1187c0cbf12179f74820021239112e089a0abca2f5d52048bda3f570400455da14d45c56840902050b8b814fc3a6e4cc886c2531aa7ee855dab80c5c0a2dcb467f81a540d38069e035701b441b7e2e1a170c23c381edeadce053b8798855da14f07bbc12391576849a42f1098b11b3e868406dd8190118fc86390637818d85c12853c0f0b0abb49050194814fc92761576853c0f730400424722aed14fc0a7b16f7a10301e1c078e0783ab72d4c588cff03682b5f10d2a068602a5012690d70ae2e5bc2840047bf0101408102de41394a17a50d8285e2067f9005836721a040d849ca617aeadcb467f833f80da22dd003ce01e601e5ca62c562e0b5f15204915842a501928180ca2da32ca2dcc5392a4828864c5d316e441ad41b362725082aa62c85eba19790be40be603210321c0ec2077c05ed82f7c5b6e85d40abca15d40d9cada50b912daa5b490abb465781568120e14d208028abb42f6228b809e484f144df826f8fbe42e9c08e4157942e521b390d02365a2af28d9b46cf2367d19fe0d060342033f80d2a0d27036c036ec206a86404310214e832ca5e160e2a071a051b05328200a1120088c1066123c983015770cbe474301d1917542298235422580e922d810eb508d603a501dd12c748ddf4fcc21bc00e7240ba5ab8197a1bee86fe508f837580de00bff474383a191fec93b513aead6d0563a15500aac26ee098a098e1535053602a40ac7855da1208195e0559026f014d10e348e3646eb01bb00e100e6f166d256e86cda367d19fe06840370836ed451c7f9c3a042a68563cb0112e9a2d4f43e003e7d6a6c2f5d5a94b44617aead4842f902f980ec2b3de091c8abb45eba19795a22856e05f383ab80eb00771077303c581efc0f9e03e903e9c4e5286c143612361d0d888cff034081a100d0c069506a381b840d9c06dc06e781aa00bd28bd64320231f90bc205e202e9030fc163c06390332a12690f34ad0f04f381ea50cdc054c1578828b80ce287a243242cec967ea3a5962bc100117ae856e056f02b7c0eb00ee6078b09ca50d84868106bd016412052059142e901e690c38b1a60800848e567ba225c4cc8ac604fdd2c6656680b3bc17ae86404fee0b1d1187442761b76868406cf92c082f6232f959b22cda1670237581d0e10b4066da195048e220fb410705ec438401d0009e4865c44cd23bc881385ec865f239b90e708dd606ed81d000e8a10b416308cdb832f21904198e0664076301df01df6079407cb01f500fc807e61659a10e0596a845416380b1d119fe0cfe034a86fe0206a846942f103479229a17a60c80845458e12caf03cf230fc59461902091cac9142f102eb8594888ae1638012690c808695467fac74965122e98fed4100115768640463f2187058e88639067f81eb119fc0695051702069206a8856025201161631410010bd28d9b46cfa33fc0d080cfe034a81a701a3c0dbb0320231f90c38063903d6222981034a72a563c215501ef68caf12b722eb9238c1001118e04b24216046983608366c4c06858e17ad048e46dba36ed19fe0684034a8367c92f47e612b6426bc09ac1562174c057505eb27e642d34abbc7a74195065bc7f710aec06dc48cf85a6962c8a4093164a6942d2c187822b098b208008abb45eba197912f4097b025f025f812fe074c03b201d981e1c0f0f03c501e381e3c0791079303c9c101e05f113162366d0d9c8d9f467f81a040d080691034a81a700d5c0dbf0370835380d8406e6068f036ec0c808c7e430e030fc0c720c6f077f21e090cca8a2e0e9481e01584005750b4d10583f45048e448f22aed08a8049a44ad017884c288462021c082b8128e84bc160522af80ac004b24338a11e40c900bae15c5091a85d70aeb1192c06480783aae28b8a4100117ae865e55d52103012f4097b025f025fc1d2c074c03b201d981e1c0f0f03c501e381e3c0791079303c9c101e0bde02f883c5d4c588d9b4367236791b3e86d0467f81a041a0c0684034301a440d2a069c0357036fc0dc206c2037301a840db00d1e06dd81ae00c808c7e430e018e418de07824332a5d340c408baf15e2213a008d4848e530a245182472197909d2843815a121150119e049a42f10aeb119be0c960563a3c1d154c055403c2aa4e1195e048202c5027184c269fe70a69067142af29fe93d52187053f6174d05eba197955ce85f2032081908190c0c8703220331c0cc80761076301df01df6079407cb01f500fc807e605ed82f7c0fb4ab0145d78ae113f3058ea0aa82b1e1bee86fe46eb01bc01d0e0e86217d040042472ad5d0d8286c246c32361d0d888cff0340834180d080686067f01a541a8e06ae035001b380db80d3b069b81aa00bd28c7e42f001788531c8639024d2106813ce291b1578820694e560f7b44d7814a914ae855e02160253d09d28474132d0400559fa366d0d9c8d9f467f81a040d080cfe034a836581a3c0dbb063f2ad101034ab434463861bc234c9bb020049cac0b4a85b108d1047432db04004247217a517ac85e002f10a6390834291b07bdaac3856380c7e46dba1b711b748cff03408341819fc06950357034e81ab606a1040d21269135e052a452ba1578085804e944cb211d051fc2d7c16ce05a542472ac5519fe069548a30d1a022a040d51a5c8469468301a08c37cac20206a8695467f87ef008aa1696152c045802d2a169916be0b8e0a900c7e8310236b91b5e86d8467f81a041a0c06950361036781b7405e9463f2178816be272b0b4b0a96022c04fc848f22aed415c1fa244a3a385912ee08ff49750400432f2a8dc20aa05e945eb217800bc205e202e90aa59187c0c3b155fa3ab80ee20f7e0202810204e5286c146c3a33fc0d0806e10802a34dc1b9e25360ccb08ef04cf814a1123697a70e31072003a001d18166e90b405cd8cba8200212390cbc920a53f7044440da286d246d32999019fe0681068301ad41b6e06e50370037184e4a260343288a9ed49d0866542e30235808d808da03a501d941dbc077203bc03bd81df406714fcc015782c740a56148d8eda85ebaaa205502a725435b235bd0d0206840361036ec18fca603431b03019249c2f5d0bdc05f01394a18810d8486811b5f2a7b553caa9f04c5884491d3704491d9f075a03ba24e882002123917aeaa57446b0235c08d808da046d812540ee40778077d0a46c1db4aa63431b0307c0c220c7e452ba423c6dbc2f5d49268c0603010a32d172e855e0365233fc0d5c0dbf03288a56820022f5d0cbca62c43a483abc1d7607620203099910d8286c246c3a9fb919fe0681034202f68180c291b034881ab81b7e06e1036e0373c0ca20752447d019954c641f3f3fbf0bd7432f2366d0d9c8d9e46cfa1b4119fe0681068301a100d0c0691034a81a700d3c0d560357036fc0dc206c2037301a241a3c0dbb035c099904e520c7e53928a4090c720c6f031b030f8180c0b46459d816c416be06654fefa15780a98054a150281001485e84694407088782002123908040807026e012690a3204b24328814a847dc1001091c8bd7432f214d4157c056014c321008100c0807020281068534829c9430002bd8187c060206038a2d90f308540054381d541dbe078807bf81f181f1e07ca03e121124175e0401455da7e60496e0419538521b050d888cff034301aa40d5010861254013c5145e1e82091c8bd7432f2a4084fdc105502f4a2f5949d0a6e442f0017880ba40540054301d541dbe078807bf81f181f1e07ca03e127ef13f300cff0b1d01a440d5c06d1047d017d1183e0611052d0a46c7b7c467c36e4100117ae865e432081908190e0ec6077d81e501f2c07d403f201f980fb48baf02bd0a6380bd286ce434081b081b2c9b9a080285e00fcc05f1d2c74041946eb01629309c2f5d5112296a42b701d601dcc0f1603e003e7c0fa40fa702f7017c00f98a729436121a040d9c0daf02f4a2f590bc005d2031027e6014dc163a148d87b9824722f5d0cbca958424c01d844cc886c143612361d4fdc8cff034081a100c0406e1036e0373d4524a46908008bd7432083b180ef80efb03ca03e580fa807e403f302f6c17be07da549a2366d1b3c8cff0683033f80db0081a442b017580c409f98029c029b82c7407b647bda10053f3027ab4477841982f4a2f590bc005e202e907e602c74291b07bda29b80c408dae46d7a1b6119fe0681068301a540d3406c206dd040d54c068b8e022a094f92fd0abb820021239514485d2146589fb85204105513162235811ae046c046d0236c0e940765076f01dc80ef00ef6077d01dd13f30163a51f70bd746cda367d19fe06840368836ed3f3c17a50bc005e11472215d00b8c25ce5476031f90c6c2493429c029b81daea81b1db5065e46dba1b7119fe0681037081b980ce2199617ae865e42d322d194c069e680fde216c00db88dba467f879600d020d06035701b440cca8d960358048280be88b97460f81844192c9d720800848e45eba30f8180c0602145b2235c11b6092e05cba1b291b2c8d97467f81a041a0c06e1036701b701b0c982251600b46436121a040d9c105549a1065e459d87ef149d08cff03672367d0dc20681034201b981b76067112770c7e824722f5d0cbc8bd646cda1b391b3e8cff034081a100da206e106cb01b981b76120a063f231bc0c6c24934603018083fbe05c842ed06658200212390cbc8540054302a1c1d4e075503b703b7c0f100f7e07bf81f181f1e07c903e501244124e07c2541b82069175e0abb45ebaa1850d88a7ee434301800187c0c06060381aa00f3089f6022481e81145e24b24fcb285702d322d193f788cff0368848280f3084490fcc283285eba3018508c85a105ebaa068492685f4427401b4519fe0d1a06cd836dc0bd28c7e45b3846985eba16953f788cff0368817d10c6c0c7e46dda1b790d08068606cf8347c4c7617a619fc8685467f81a180d82a09a08008bd7540a230180b4227ee14120206919fc8685467f81a181b6e06d440c50401442b0106550342493429c029b80f5c8f6f4477a7ab831b02c1c18fc846006dba69982db4100117aea7e513f702d193f788cff067f01ab80da2081a4905017d10f308636060f8184418fc86dc46dda1b790d0206840343034e81b3e0d1f02f4a16c04fea84550993040053e5a91c508d28caf0216029687b7c2f5d0d8286c2467f81a040da206dc02fa218d863f4100117ae8600061f0301c496e079853e5a1b050d8486c4467f81a040d0c0cfe034a81b700d50081a463f227d810ac0639080423d3d3eee7e8a08008401455da2d193f788cff067f01a540d52081a442b010654f7086ce43408353813ec100845179509855da17a53cd0260342d801b710a12068107a7a3538145c09f60fd11008824125cf82002123917ae865e4320236dd0db88dba46dda1b7919fe0681068301a100d0c0cfe034a81a780d5206ae06b381b141b1c06d1036b036fc0dc20690034d034e81a9c0d5b0361036580daa0dbe037301a240d4206b006b78367c1a3e105502f4a2f590bc205e202e9099904e122723139489ce5157c056013ada2a180edc07c90248820690be885c402bc81944168c85b013b102e5d0c108a3a08eb0400464b811a510b4186f02160296853b42f5d4ea605a642bc82e380be8894f03be103582002123917ae865e53a089d2111ae08db03be02e5d4a001996091c8bd7432f2959d093486420643a2f785eba15e44e5617d2090410d84657837dd1bac97ce4e4a263b42002123917ae865e5395819954c5885f4446b8236c0af20649172f077c022a1035820022f5d15bc0570168d048e538e065e8200212390cbc8807020289c584e34854102a10ac7824721269115c057a0b4d04004247215804e1c049a44570253d0840169a17ae87c902fa22bd8114c169a0800848e45eba197917be05f0030702f680c6c26e142010201c4ace85c402a081508150e06610563a9b9116bc05b0028489bac0c2ca6ed04dba14e137449ba4200415e937341001194c853602bd019300b4c883b172f040045a3220f82d2c1001091c8abb432f29ad849f6854002a081508150e075503b703b7c0f100f7f03e303e3c0f9407c24563a20690a6a08560583842841e9ea6b9030b21940194c85360537013280f3089f60224828b80c4c07a052389fa282002216810bc11a60800848e45eba19790cc2066e12b3a235c11b408db03b283b780ee40778077b03be8101c0774533fa13500c2a269942b0019c50b8c0b4642d80947d139c11a6157685ec465f299e81dae8a7a134189a281d9e844903130847c17fe84ce109284f0832f298e009d88ac7466f898ed4c742e5e09948996531c02a5c563c99bd4cf0267a04cb2115531dc32580a9428fe0ac00671451d813290b8c0a6e05a32329816bc185a4cca85600338a1718168c8b5e02d801859194c8a6e4a3f04ea4cc1040042472225c113416960800848e455da17b111ae0765076f01dc80ef00ef6077d020380ee88ecf531b0221c14fc044903130847c1dae8bff4267098ed08d2845505b3023180c2c9f770328091c4279417b11cdc0e7705ffa162461bc94d023441684119e16da09b009ae0ab1054a0a3d0c3e034081b70320431f94c0686390360a137119fe1a7a08008bd745eb217484ace861c1274225e8097c097e04bf81d300ecc0f0f03c503c780f220f27040782f780be21579055da29fd306c1188234c31ec179e0720072b017082ce432b8882c7e604b1c8c3f078ba58e9301419790bd285e10332a316c3cd031fa157685e942f0017840bc425f0453701e1509040caf12f9a37581bee07400fcf90d88396039780b8a2e7e091c865e52e6819950dc286e24372233fc0d020686068d01a640d82069206af01b800d3008fa03288126914ae045403c2a11a1090405b005a3a7d010ae805490783a973911de10ee091925ac08030401424722aed0cdc0c5b108f8966c4b46854c02a502a5c09348f0743c021a550d2c8cff034081b043f7806aa12ac82d190b4a907f03c2a15d008a007824241015644b4e88ef020ca5f1d0b140dd603900b378246237dd1bac23ba2f8f0ac7435b235bd0d020684036101b981b7695e20abc2593467f81b040dca1fbc0338a17185a341aa40dc22574431c87d54284412390cbc8ba602f4a18810bc205e206d7236bd0db08cff0340834180d2a06e1036101b981b74049a4332a316c0a980c7e4338a1718f34432bd238c1a440d5c0d6706df823e823a6156215768a2e4971040144470111020cc1d050dd81c6208008bd7528f094ec4aba251244bd812f80808080f4a73056012a1a17a50bc295520d240d5e0370023e80ca2296a0cbca549467f81b840cca8c5b032021b710d02069a03732535834c81b041b6e0c7f422a02d7cfa044978247437dd0dfc8dd6037803a1c1d0c10b4196f0695528a25338247213a84a1e94b20a9825010ce305b00b4b065e434aa1a6119fe068606db81b91277c75ec0cbc86654370a33fc1a1e0d1a06db831fd0bd28b6705d3055e4110e11a60cbc8d3f4350a33fc1a0c06e106dd031fd0c808c6f3aa90cff062d90ae8247275ec49f68c5b0320217a51b6e86dc42f1033fc0d020695036101b980934854c127f8671822a2005832485f482e3011502d34271809007fe60cbca4f60332a420121c01b860cbc86d146d3233fc1a0c0db706e3031fd18de1996080084ec42752216810fe206a091c865e4f9e8934124148c3b0368a369919fe0d06036081b941b8c23fb4637818f817ac866542f4a7ef03cd09d6b42d2a2538fa0c2f5d491a8c6f031b018f9263c1005123c846e046f048c9249a30180c041e6a47f905ec46fba37ed1bac0dde07370385817fe89bf09e30dde06fd891a826f04f182f621c2148e28dd6032b1f7a82f621ba91bbe90c646eb01bc00e1007390278a18685ffc22bc4fbc17b11bfc87004381237581bb606f003a001ce00e8c8ffa08008abb429a814f01e5e8554047b014b10964885e09b90bd742fa218810da28cff1b5d05e6128f05e942f088fed232c38d829a433e866dc2a9c28541d0065dc13c92efc13fa0ca8336e1cdca11f46eb019f80e8032ea0e8c86f00e050401455da17b1098004c103c481e400f24079504efa29f80e10a04f1c2d0abb42f622b68159c0cba43a0237580e240e6e08418a1b9231a33fd22c419791b6e0c7e462d819950dc485e9434081b1847ea85b040b9048e434a81b840bd29f5502f10791908a8126a0800848e45eba366d0d9c8d9f4fba233fc0d02068402f0833f80d2a06c5036881b840dd0069a068f036ec18fc86010f19217d108c004620dfc0307c1034849a4235233d9106e79320800848e45eba197918de0636031f0902d1b3686ce46cfa33fc0d020684067f01a540d3806d1037081b080dcc0d1e06dd817d10cca9d7a445306fe008a81fdf440d211a509349d6b02af010b025942f5d480405f446030180847f88cff0360836dd03141b4519fe1bbf102e05e985ffa42d104fc7998f4141b451b4c8cff0683036dc1b8c7cc23f0a7fa23fb619960b4021f95067825d8123c8cbe51e588ef5176e05dc05dd02eec0fb0a338079d217540802a3d21100a18c80af8099a02792408c0e128e17437601bc00e4c0e4705ad22cdd116e65b2137e065602c4813c50b9c870846eb0e5e848f232f90a880545054708ce00f32a3c11100a26fd0fdc18c8133404f24bbf09fe916a23ac832b0bff82c48bff82f6232f91d0e0e8f066da42d00ca80cfa465d231d80e828bff43760134482b48cb446700f3751d3a1d7912621d28200212390cbc8462023008e351b3686ce46cfa33fc0d020684067f01a540da206e1034d01b681a3c0dbb040d2126937f0046a463f27a8500141001091c891e51baa33fc19fc06950370820690934841a02520251d175e0abb432f225dc0bd285e111bc219b8332c178011fe10bf434b04004200a2f5d0bd8865e4687834680d3206b9036501b641b6e0c7e43008317d0ce0066e02f4a2f590ba4224c02fa21838423e0bff42be08d0d1a5c8d060341020690834234f46eb01c800e800b374fcf196c8200a32f90dd40e87020ca336d2168058a032a02cdd19749f841c8d048e424d288a93d8e86824683a11441a0c0684057b83718f6444829439c06d146d321b5119fe0d060343034681a5c0685437d0c6f031b018f84644920a50e701b4519fe0d1a06cd86efc234c2f5d0cbca2e702fa230180c0423180332a1b8519fe8bb2091ca2ec467f81a541b1c06e11183a1b391b3e8681034201b981a3c230842310801824d477a423441239377e204b02f4a17880b88049a42a607f7d0dcc8dce4340834181a360d970234212945cbc17b1197c87204723237581bbc0e6e074381d0845d42ffe1b361bbf43a50cdb485a0329c65d419790da28da6467f834180d140d1a06cd836b80dca0dc60332a6efc0800848e4234a11a1106c1d1f08b304e602472247915768bd742f6219794450224c112d233fc19fc069506bf01b140dc2059e1153819950bc21f5945b7218000c0204621100a31f9093489bf0252013c5128e8708470b22adc1bac0dde0fed21c481d0e074202e9014412168061819750bd742f621979197c8cbf033708a6117b40600110da88050c320c760278a87f466dc10010802848e448f22aed17ae85ec465f231ec179e05f44f44a183808c404601100a12691034863204cd01290083404f248118251d083287084384a1c291c2c8ab704df037580dd80ddb06ef081b9212a86f20392039ec1d0e0726073301c781cae0742031e233dc167e10b4065d232d9182e0bbf02d522d69170c89fb02ca82b6d12cc21be17ae8cbe46cd81b641b6e0c7e43008317d0be8866e05eb218380ba421274403048e45eba19790da286d246d321b5119fe0681068301a181a1e0d1a034c8366c1b5c06d906db81b181a5c0d7f0342831f90b3c0601062fa19c00c4085e945eb218400bc405b6424d2118037f07b1e0cbc86340637818d8443686d146d3233fc1a0c0dae06e30188140e61996091c891e455da2f5d0cbc85f4430008805137e04f1503721c210cdc0dd60332a1c480dc286e44288233fc0d0c0ab710e921a60128e84622aed05ec45ffa7f05414439ba0e108dd61d0f04f14dcc8a1b90f0887450f50863910cd887b8241487c20c3c0c3a0be908c60ecf21d68369236990d020d060355035dc0d8c06a406bf827980b3c08c60ecf200487ab218e4433621da079d230fc4176482a09cc08c60ecf083c843a48cff03708812cefac36dd0454833c4180a1954399120a4884986f90de81e59241486d146d321b5119fe0d060343034681a5c068509eb061bc414611a60c72219b10da233fc1a8e06a906bb035f80d8a82ca08008d1a035c81b281b360db70463011a508d088360e8f21b5141e486860342986f8200a32f90dd40e5e07438106519b6858a0483019502e8c2f5d157e13d6434aa1a59432634be09cc218b42610cff034081a101b6e06aa035287f2913cc42da0800840142472247908c0046202ea8859d19fe0cfe034a820690934841a02520251d42e2215544cd015f009e49023070ba10650de0058a42ad0401455da195841f690c6056d0106509c40b16023f11228200a36b80db20db7109c031f90c6c06204300085550cac20fb4863042d11d0e8dd6038420f587238b378200a2aed0bd88bff4fe0a39b90e708dd606ed81c200e1c0720039f01d001c3407450279213c509e810b404cb821b819768b3742ce216a00b520c9f42a8050085eba17b1197c860103102317d0c1c066e425320f2108f236dd19fe0695037084f59025c847c17fe899a027921c211c2c8dd606ef03a1c0e8482fe421832fa17ae865e44bb0822919fe06e10efaa31bc0c6c066542fa219b80c0005ec465f21754420c0bff473721ce11bac0ddb03a001d1505fc195841f690b44743a37580e10073e03a0013c90cb88997193f0401465d243180e848dde070b013c909e284cc219504004247219790da286d246d321b5119fe0681068301a180d140d1a06cd836b80dca06c60697035fc1b8c068509eb0167808d28468441b011651034894e042d817a50b6c85e1031b06ff0332c2f5d0c3c0c3a02fa21b451b4c86d4467f834180d0c0d1a069701a1427ac1f1e3b3d20bc0f5510b4066da195065d482bd0da48da64340834180d540d77036301a901afe09e602cf0231900242319049c17b11bfc87004ff3237581bb60708039c013c909e2899a20fb1bf808d50dd604df109b854f8bbf832b0cba831c831fd1b6e8cff06a381aa41aec0d7e0362827980b3c80121576861c090503cdd14fc09761032881f919fe068a068d01a980d7206ca06cd81b9504147fd85ffc100117ae84694ea1046885eba19790dc21df5431a018e418de063603d5219950be8866e0300081b9137c09bf3f830abb465f213c50e108dd6038903a1c0a20855c19b70db7467f81b85025c2f5d3f780c7e45a3218d8180c17d21a3406c106cd811a108a81d61431b018f8eb5c16142dac7e89119c870846eb0def86eb037781d0e0742218104004247219791b6e86dc46dd236ed0dbc8cff0340834180d080686067f01a541afc06c5068b01b980d1206d806cf8347c0b3c04694234260d8106c04594443a247c10b605e942db217840c6c79ce0800848e45eba25d808d28468441b0802c401a1b024320231fd0dc28dc6431b033fc1a0c05f4434501b280d900604030281165094a05c4172f0db7467f9c7982472420122b004540eb78db782a6067185c7894f820027ff85ebc2f5d36048c7e43008c5f831c814210b6c861502180585848d214d13fce37de133413ca0cbc8d7e036281b840b3c066546378b6e838d238d91bac06ec071d81d1085ac72d863fc375838d410051bfc870046eb0376c0e100dda3f070bd7462b87ee0320418b0fe941a04371436dd1b768cff034201a541b3e13d617ad1f791bfd061e0c810ac609eb27f3463fc241c5334438034ac434c2f54327c65b42f5d158c13d6463f231fd1a5c86010683036982fa417b121580bff4279242687374366c1b6e05e945af8c7e83010671832f2351c0d5206e104f3019950c70283e0bd29fab46cda2cf919fe35fa17ae8d9b4367233fc0d0206d10361017d10c58169609e484f144df90ac856d0cba86ed2377d1bb606f03f2306ec1cbf119f0d9d06ea46ed2377d1bac0ddb037801d000e8a07393f1d18320da305ec465f2431921680656032a032ed17fe8c9a19b71f743edb0dde0e85150908330dd606ed81c201bb40738027921065133c2ffe1cdc2ffe1bac1d020dd81d0615768a2e05178f3f832f2366d1b3e8cff034201b841b76755608009bbf0230017a50b601f554370a37190dc88cff068301a181a3406c1034101a6010349bf805a3a20e823542f5d0d8a06d10e5a85b48247219790bd28bd642f0817880b600665462d831f91b6e86dc467f81a040d2a06c2037301269168c854c02e3067188928b4782b00157829642f5d1874061e02fa21b451b4c8cff06830366c1b6e0dc60f98218f8f39475f832f42f5d0fb89e9f0f6107c651874061e02fa21b451b4c86d4467f834180d0c0d1a069701a14080084600dfc02069087c11aa157687d94d722175808c008c6023103d5d145c04004200a123915768bd7453f07a3439408cff0687834680d3206a6035c81b281b6e1e8c063f218043dd08dc646e3a1b911a0c0684034301a080d4a0698040d2279c09349bf8020d011a90832841c0f6d81e99152c13ea0cbc9d7c4200a19790c5c067002f4a2f590f4c9edb020ca10683da4405a157686ea46eba37580dd8070e0713014010ac8287e08009ec7422882bdc103486824683a34180d080d2e03649d118200211a9129e8485041b888782002123917ae865e46cda1b391b3e8cff034081a1019fc069506bf01b140da206e1034d034781b76059e063f218040be8861002da217840bc404600dfc019950934881a4235219c0106e253e15768bd7431c818d816ce0f574517017a51b368cff0368817d10c3c0a7e03eca118008c41ca042231b9f822806f65087011aa17ae8d7e036281b440b3c05f4430805b6832f217a50bc40b5f02d2a1b050d848d87467f81a040d0806950370836bc1b9e1cb90ccb0bd7430f017d10da28cff036082f590b1c79a219fe06c102f4a2d7c5a3412390cbc86950370819950bd285e205af81269168c894e06c3a19c50d08373e0dc286e246e3233fc0d020d0606db81b181b4c0c7e42d11cb6860f8cf682af094f855da13780ab204f14dcc850e8247219790d2a06c5036881b843c640c7e436e21a040d3406c20ebd819950bd28bd642d3217880934854c224b0bd7432f2180418b605f44332a18400bc22dbe0cbc9d9e03eca785408d08d1a468da34791a3e8cff034081a100d0c06d1037081b081b3e06de0ebf877b8efac11704a3c12391576865e4ee1877a43bdc1df1063f277d519fe0d1a0234a10e03b1e9d4f4517028bc0da48da647aba1e990d020d0603170229c09ec06aa0697037180cca849a4557850986bf01b140da2059e396d0db7467f81b44ea7c2aed0c720f57451701124ec7c1001091c8bd7432f2366d0d9c8d9e46cfa33fc0d020d060342033f80d2a0d7e036281b440dc206e6036c034781b76059e0234a72d9106c06360637818f8103486204332a216c0c0405b542f101269129c19c60800848e45eba19793aea88a6022a0366d0d9c8d9e46cfa33fc0d020d060342033f80d2a069c036281b840dcc06d8068f020690934846942160216c0bc404b242daa2dbd0abc067902d1018d837f4199608008bd7461d018780be886d1436a233fc0d0c0d1a0342811a108d28836043b081a832f22c6c3aa607dc4eba811a11a348d1b468fa33fc0d020686036881b840d8406de0ebd031f918b6066542f085e985eba18d80c7c05f4460305a68247211503ac28636031f075b519fe069524bd06c102f4a123917ae85e205af812691a5c8d0606d3017d1180c2d1a091c865e42f4a17840bc4049a434aa1a6119fe068606db81b9018fc8c5b0ccb0abb42d00753d0a7c70b208008bd74e68a73d919fe068a068d01a980d7206ca06db81b9408d288360e8f218e40c6c0c6f031f017d1180c06020603817a50bc41d28024721979093484594697a1a610d080686035281b9013ce0665454b89f6824721979094a094e05cba19c40b8886654a1186c884a71bfc85eba31f90c0205f4457b8184039f81d0c436321a040d2c06e202f4a12390cbc85e102f101710e80412390cbc85b645b7a16790bc205e20360217100d080d2f06e3812690cca84a5066f0b9786c7a1b210d020d060363035fc9244100117ae869506bb035f80d8a0d8e03708167839ca05b64e5b218400b0a885b036f2627c234c123917ae865e431b031bc0c7c05f44332a30180c0405e942f1017100934854c0252819c51b9c8d0606cb8b97832f211a11a348d1b43472347d19fe0681068301a180d2a0d7e036281b840dcc06d8036f01678396c8636063781995397285e20bd3048e424d21530dfe46cc45ebc18402fa4100136101ca9442b072a808d08469441b02069372271e60c4c6e7e392a046842300231808c40f574e50233fc1b6e6f020800840142472247915768cfe034a820690934841a02521be18e47a6f011b6e8cff067f01a54dfc4100108028bd74234a20d838bc04194e3ca33fc1b6e0c7f4320218d80be88c5a03d32133013fe8e1e437601c240c4c13ca0800848e45eba197919fc069506bf01b140dc2081a42cf06c0910b605b5436e216d90bc205e20340818d80cca849a4373017d10a980c5703248671820021239123c8abb4375237691bac0ddb06fb81c200e0006260279213c5130e1c42467f833f80d2a0d7e0362820690b3c085b02daa1788093484a435f3048e45eba1a281ab40db7063fa19010c72063607aba17d109bc0c5a030203de90f4c845944cb81294129c07b5429b05218200212390cbc86d14369236991b4e86d4467f81a041a0c06840343034680d7206ca06d7036dc0dca06c60697035fc1b8c06c903428167837e89bf80234a61bc106c081a442d816d90b6a86360637817880cca85c4024d21530094a1bfc03202337818ae0af7172f0bd7431f019c50c0418820800848e423001188b30c1005091c891e455da482108d48468420d021ec118c0462079da3d5d093484a40ddf831fd0c381b9f020ca375d1bb486ec06ed838980e0010a235cf0401455da11400b521b530d96a215810361bbe4368a1b5119fe0686068d036dc0d0a046a4234261bc118c0f3b47aba14f83754861c063fa2d9c2f4c2aed17ae9b98430e048281e768a7e0dcf811a11a348cff06bb035f80d8a059e0dd503d5d0c7205b6430805858200a26f809e28708470ba37580de0071207238287908682cde08bc08c607aba26f8143c84f1484d07128d84011a908d0845e04630118837183d5e0d048cff0683036dc1b8c6c0a15769b7b42b2815a00a7c0a7a0d73a3ced0e24887b06eb040590dec070403870129035c022ea091c891e4db8236dd19fe0cfe034a861bc09348f3b42521b61848f22f5d18fe9b024320218d81b8c85f44683031680d0407a64c37811701e7689be084aa28791bac0e264713a1c200dd80ddb0278a37fc1bce059608520947855da6d3436841b0802352671823442aed0da286d4467f81a181a3406850235211a130de08c633d10abb45eba48281e768a2e07aba23180c720468468d2347d19fe068606bf01b140dbc059e02db231f90c2006010be904014ba686c41083408b70213048200f4c95790d8ca187024140f3b427921c211c2c8dd606ef037f81bf66bf208009af30d84011a908d09a16442b833fc1a1e221e080284194375237691bac0ddb06fb81c00d7e434691a3e8cff034301b840dbc0bd7432f231fd0c808636063798f2848f22aed35ee094744bb90ce848f22aed097804a91237041a045b848200f4c95b64c37a68590d048cff0683036dc1b8c4e5208bc08c6050f8f578b2f8659108a0174d35bf09a613fd197104bb0100135328d9b46cfa33fc0d080cfe034a81b440dc20d1e06dd86b3d083445ce0802891e455da6af0083286ea46ed237581bb60df7038006b0509500977128f091e45d782469123684a921c30400442b02069354a0baf024726aa90948045c024d21e992728846842310187008bc0fbe42c417768d2b016280b38846a443d97ed848f22aed09500ace056b825dc128e846846ffa1bb01c4c07292cef04004200a2479157685d60d2c01e99116e045c0d32a2b380ad40ad704bb8251d1bfc8dff4380237580dd80ddb037c837dc0e1c0720071301ca41bb41011420ca261c10ac04810246211c40b140b3642ba011e1132e0f3b4b3b811a11a348d1b467f81a0419fc0d0e0c378108840d433fc362c6989090219a012350401448f210650dd48dda46eb0376c1bee07000870891a827a86930cd941005123c87204723237581bbc06ea06ff037ec21041066123c8abb4d218684109500977045d2251d210e1bda0802891e455da106815f40425045b068d112ee197b44a3a18701bfc8dd603901a2e8cc12246d0c380dfb46ef03918166c9a21079da61bd19fc86824342a33fc1a0c068606db837180da84e52080084e6058703ef924101a16467f8343c1a340887442b84688200233f80dc2081a49ca2215cc50c100533e88dd60375037f80e240728020ca215833f619ef430e067f033bc0468468d2347d19fe06860368947c8c8417ed848f21c851c8c86ec06ef037b81bf667c6123c86f606fb822e909526242080286ea06ff01c480e500419442b19e687aba28b879dc673833bc04684b8983ced175e059c4bdf999f848f22aed08bc157807df21188118c0f57450fa2879156e09be04a3a3ced0948087b202d0abb4ce1233fc1a340468422f055e01f7c88c607aba28b832103cee091c8abb467f01a5430de0f3b451703d5d325286fc4376037b8117484a4024d22ebcb9cc11a92b3e15b6068d2347d1e768cff034301b840dbc1394430e02ebc32f619820cca81671333e98001bef0401448f2246912368436025481065117486ea46eb06f68200a1c810e428e464723a37580dd80dde037801ba81bfc0e7e06fd81d081c2e04194b6702469086a13c608028afa021282ce912368e4646ef0dfb848f22aed0950097704a3a37f91bac06f603900551045d412e8307056f20d080d9f17ad0549129f058a083305e202f0812690cca8698434306e4886a8400855da25d83056974d0c7822b5c08028abb4c8403ced145c0a2f07aba1e99327a8d9b46cfa33fc0d080cfe068f036ec29ae861c05d78614915f419474ca08df7848d2246d0802984002d621c951bac06ea0394064bc20cc1005310887254393237580dd806ea06ff01bf00e421929467f836dcc92c40246d34100110ac081a441b011a108bc59d208028cfe034a8647829ae861c05d7824690b388b3a421b1575824721b710dbc8681034301a681a3e1910024d22a58114e0bd644a7a1748b79c10010802989402308106508d08856041b081a8c37a2aed17ae865e467f21a090d0a8cff068301a181b6e0dc6036a0482827280640463fa1e990a2c0f574637018e00be88c570ccb091e455da60e030f418bd079da10e810f6186f467f21a091a0e8685467f834180d080686069f835680d6a0d9b06db837180d5806d40c42248280e4a8e4f49ca037580de007a646ff01c442c76914e02802261c128e8a8f054d825680f6a9016423a014e0158e851e4275214a428d41001091c84e60c40862110e4a87264c32037580dd807a646ff01bf030cc841a0c4a0627919fe0cfe034a81b440dc2081a424d2615810ae08a709ca211a10dbc86861a3f040042472343c1a340db70443a623c10ae049a44538468848f22568128e847602eb091b869721a611a0c068606d301b90c36412390cbc86950370856e024d42d5d0b588afa30070d9b46cfa33fc0d0806d10370836ecc364247915768bcf04bb812f0128e8dfe46eb01c940e640bbf0b590400421d021ec40d46158272807a64c3202d5d15f4062605d7984e8392a1c991c9c8e4f46eb01bb01bb606f00375037f80df80df6038885a08b1dc1870175e184e457d02d5d16748726437607218200a5efc1234891b4c20016b10e4a872646eb01bb00dd40721020ca10d82ce41005123c97ea44ab037580dd40dfe0840841985d3860cc0800887a021c881a867f233fc1b362f5a12ee04bc128f0d0606cf0bd6833c0665824722f3c2e540b5742d622be82f201808429a8600d1b368cff034a8126909480bbf4399239991cce873446eb01bb01bb60dde0375037f80e240728037e01c240e42074106fb039fc0e205c3215768a7f0bf905f992ffe0bd642e905fa91bac5fb2091c8abb46cda367d2e980cff034203ced0d2a0d1e0517812692fac1e9a165e17ea46eb05fb12e9806261e7705e942f017c7848f22aed179e0df72f9717e10bda03ced0f4c959f2b6d048e4bda01e992faa8d9b46cfa33fc0d080695068f01269114e11aa123c8abb45e782f590bd285d202f005efc2f8e8dd6039902efd0978095612370401437501cb01cbc041942e2812040b142e7a08028df746fda37581bbc06ea070b03918083284f14437059c848f22aed179e17a605eb217482f3c0bbf4ae3212f012ac0e1e448da1bb037e41239179e0d9b467f81a54093484a405dfa1cc91ccc8e67439a237580dd80ddb06ef01ba81bfc0712037e037d80e205ab612b4174703d325d342ec28d9f4342034782eca17740bbf8f3b820022e9c0910890f4473011e840d41898bbe438790dd81c26175e0469422f011881f7c8b0e02ce25cc85bd424791576974c429c01ed5153605004387238791bac06ec06ff01bf0128e84bc2e2f0abb428b03d5d08c211a608028bd642f4a17480bc005e20b9ca3ef9164e0b774394a1ca90dd80ddb06eb839680e60041942e2812045cf429fc55dc366d19fe06d1090515da86830d278acf856d81e76974005eb217480c4c5ce608008d9b46cfa33fc0d080cfe068f15c082f4a17800bc40fbe458702ddd0b3891410e510d9b46cfa33fc0d0806d10370836ec9ca41c950e4c8e4e4727a37580dd80ddb037801ba81bfc0712039401bf00e12072103a0837d81cfe07112e19053803daa2ebc11dc246e1a348d1f467f81a180da206e1036f157a824722479157696ad03d32567c2b6c0f3b4b7585bc91a348d1b467f81a040d2a069a024d21290114e0a9604a3a29f8129e8baf04bb811c448dc11a508d4845e02290229c202c84602d9f16e80234a1178b684100515768d1a468fa33fc0d0c06e1036f04e510c380a7e0b6716d58487a25782f54100509e484f144cd8138020cc13c5175e059c459d221b8abac11882aee3efa15768ad702b6028b81eae96b10b61011a508d488bf02308114880b41239123c8d1a468fa33fc0d0c0695036f0126929ae895a030e0251d175e091b465da23b864fc24790948094745d790ce8200a2aed2c7689870b4103ced2d348535029c029b80f6a8f7a44cf82a6c175e041942802120015ae246a091c8abb4b390482809d895d3069fa1a8508d2846a467f8341808bc15e1034a835b80934894e022882b1d296c0aa607aba145850fc1005123c8abb45178265c0998053e0280245380832856a2141045e050f83d5d118c15781f7d0400424721b451b4c86d4467f834180d0c0d1a069f834b80d0a04694235213a52bc2085e024d2114440d410051576843804bb0570c0f4c9624467f8346808d2846a422f011402c6e872547272393d1bac0ddb037801ba80e5007060388858ed108e0419422302198134c8b7a054d83ef90a0088c6028b0f578a880abb8200a223c088a106608028abb45aba2be80b280445020ca1ba91bae8dd6037601c380e6407290ae322de80a2c0fbe44630f578200a1239123c8abb434a8351c0d5206d104f3011241e76920a044781114083286ea46eba37691bac06ec06ed837dc0e1c0725039901be00e5207000afa2114008b8046a44a3a346d2ba6895a04bb81a040a6a05600537012690d340f7a447f02ebc122e8471129f048e448f22aed179e0b5742d6257190b28051605dfa3d5d126c04a402330126916f4046102ab041647df424791576895a02308251d1eae8516229d0bd746cf2367d1a0c06840350836ecae642f5d0d1c8d1f468301a180d4206de04eba13b10c808c7f4613818182fa42f3c0b58914e177f159f0adb0112479dc11a508d488be0229081a8235234790d080d9f2af30bc60ccb0d9b2af304004247248282b548cff067f01a540dc21394436f21a181a3e565217ae8d1a069f836dc08d48640463fa316809f005f4461389d68200212390da28da6436a233fc1a0c0686068d034b80d0a0469423521148114e45c208008bd7467f01b440dc2139446dd234180d4204ec44eba1314098c081a426c85f486cda367d19fe0684036881b841b76120a27290ba717ad058816f50b0e16f504a409350afa08330401448d237dd0df88dfa46fda1bf91bac06ec06ed837780de006ea06f7837f81c0e0e0e038901c540e340e3a0396039780e6a06f1070301c141c3c0718038e01c981ccc0e7e038a01c781cae0e16072303a180832841a0a870550d0b7c0b7e05bf81f710fb28afa16750401448f22aed179e15164238823bc084a04760427810a02a2807b544a3a2efc193e0b5a03d3225680fb88548062f054800c809527090503ced251013ca091c86d146d3233fc1a0c0699069715198247236dd0db88cff034081a540d3413d6024d211604a7c4ac82a101f6608028abb42128213c0a02856913ff05120513814500f4c8f3b426604f2855da52a90ad8056602b4853300f4c94f80a73a158829f40f3b45370439c7bd4100129c42aee08008abb45eba30fc1874061e079da17d1145c06d1436a23d5d19fe068604bb034680d0a536612ec0400455da534c1e768a2e07aba535d1b6e86de467f81a1819fc0d1f040d222fc9ffc190118fe8c5a0317142a89a421318261c8cff06db8190109f04c5208008abb428b028bc1eae89c7079da25d808840c3f0a56852d813ae84ec426b0261c10348501467f2114019fe0d1a08d50400469fa1a8519fe0d06067f01a38103488bf08d30a6e07bd232bc29a44ff90ac40abe02b0052680f4c94a042660267c29363cee157684f20808a3ced153605380f6b14220a36a261c09e40f3b453701318139e0f7a4a3d252250da28cff068d036dc0c8084f808d50abb45eba17d118dc0f5742ac8287d08bc0469468d2347d19fe0686037081b789ca4100117ae8c7f46dba36e919fe0d06067f01b441af6081a42fa22c1881b4100128888db7436e236e919fe06810683033f80d5206d1037081b980d42081a4a2603ced09e284f24a180135013360f5743daa500d17ae865e4637018e00be88665462d01928338c2aed14dc043c07bd2275909a804d6085e8f57855da190118fe8c5a0317050a81eae9430079da29b81ef48559028721350088409d6469fa33fc0da206e1272904f142792137813360f7a429b07b585eba197918dc063802fa219951b4c8d061b8d040045eba30fc1874061e079da17d109e284f24368a1b490da884d404c38266c19fe0681034301ed51a3406a606db81aa80d0a0536040d23de909bc0f574a01218f8117e142a13ec8c7e4282021d8234c100517ae933144c38109826ee0f3b44cd8133009e287b5451b01e9909a8054809e9a30e80c3c05f44368a369919fe0d06035301ad41b360db7069701a901b8c13d60563a4f6813ec8c7e450389e7832f218b80cca867a0bd3048e425c012e424d41239278a84b8025c812690d2a8d2e434c233fc1a0c068606db836980dc84e5208008bd7432f24e3119fe0cfe034a8351c1aac06d1036b01b8410349394436e236ed0d02068406a70356c1ade0ac7455304e74274c8c5a0317017d10cca8b06033c861682472426513f489e74553815580a34049a4252851e832f2194019de0a660332a3de90c5c0aa704f3909985eba19790c808c7f462d018b80be886350ccb048e45eba19790d6a0d9b06db82b1d0c808c7f433c831680c5c06654371237190d020d0602f4a36681b4c04b12695091e455da30fc2674134803d321401229c0a8f02b20251d12b41360467f834fc0d6a0db7027522b1d18fe84d40282814387abc100117ae865e467f01b300da206e1040d210f009d886a14683035b81b3c0dba0563a190118fe86790332a315c0bd285f4431b0bc7820024cf119fe0cfe09872206918b4043c0320213b11b748d060d43040049758bd78247212e00972049a480b21a5508780cff069f84ec827903ced187e12f54228025d81576931403d324045153607b54221011a91a348d1b43472347d19fe0681068301a180da20d3a035081b7809d88c7f44c7903e8980a1318261c8cff068d011082354100117ae8cfe0368820690be8843c026c82c1813ae8d46434301af881b4100125ee8cff067f02069087804ec4350a34180d1c11aa1a7e044209d9040045eba10a913fe057403d324afc25a212e2467f834fc1b6e04ec42752190118fe843c061383168885c100117ae8cfe036882069087804ec4350a35191a0c068606dd01af80c808c7f4814a316882f4100117ae84c60960a33fc19fc06d1040d217d1087804d905830275d20528d46434306be86cd82e985eb41001091c84b8025c81269202c8695421e033fc1a7e06bc04eba10c0814c1005123c8abb48cf028dc1ef491fb03daa14d8250e8429042704520193e11ff079da13900a28128904ff81e990a9004c4094a03d5d143c850e42b2012d00958251e154e04d50948025d8563c1ad51adc8cff068301b440d42120a09d50abb42b60cbb859ba2ce90b0005be0587049f87df412690d0834be19fe1ad6091c891e455da31ec179e05c244bb014540b40122f021522d6924b88aa602b2015980a0007a642692152009e28ac74272a1ad50d708ab7067f81a18128e86950368012900bd285e20935091e455da2f3c248e84cc03d32152024a00f5745170287d22ac233a154e0639046302b1d0d6a8cff06bf01b140b3c16da15768f3b42720134909ea1233428b03d5d154e04d5031c823182438850a42a481aa519fe068a068d01164234414010a1c0a8f090e0f578200a2479157684500213022d8116e094743d3215480a9011ff079da13900988121c07aba2adc2432143a154e04d5031c91de855da31ec0ad8051848df2281808bc0468468d2346d19fe068106a38353813ce13ea17ae8c3b21e504004368a1b5119fe0686068d01a1408d0846010350abb4279213c1145c13960802891e455da4769109c0426059ba2ce90a4c8a8f02b48159012ae0a9b02790251d0f4c8f3b427204540144e0a6e028703ef91eae8aa7026a818e412ec08c60563a142921101ad623740b37459d210a91336099f027211d283288a57863d82f3c161c05c245ad2247915768bcf02e282efd126c054e05e702338149e8b9f432c046f90acc0a1e15750abb463d82b6d0a22146208028abb42ba02be8085207dc429322df8151e056902b202a6c09e407a6479da1390144e0c5e0537014381eae8aa704bb01154158e85a6435b21a04361445ad161c1199051b032bc8b74100515768bcf08c6832bc19748acf08a32171408520b9f48c08bce8200a247915768c7b05e782138084c0b3a42e1222d8128e855a048f22aed195e0cba429a215b009e445561b3686ce467f81a041afc06c2059f05a58234211a910ae206a093488be10350abb453322b3c65d417148b4c434c368c32bc2e8412391b3686ce467f81a040d2a0d7e036101269167c0454168f0b0e07df245600bd285e022a30d9b48690d9f849b0bbf84e3a1714143e84b5173f0caf173f05b902dc096e88a48abb83420d9f86830d9e82752216827642a7c28042f3c15f42efa08548caf05332291832e42ce91bac1c820802891e42f6232f90c8a0646064783db90f7c9134048d2440048dc100515768df7437e21bf91bac06ec037801ba80e300e86020ca32dd11de0ad6149f0b8e129f08ee128f0cfe1035091a4437a37dd1bac1bca197c90b4065da32e91934065519b7091a46fba1bf91bac06f0074383a1886042f5d1abc90df4340830ec0da417d20be8881a436a21a18342c376c0e8a42d20bd88ddf487e81bc00e722ffe11fc08ee0477901a865f21ba91bb490c646eb0376c0caa074003a28336d193432ee187c17d20d5290e018fd10d846fba1bf91bac06f0074383a1821680caf1975091e448d2246d11fc0476128f08ff128f0cff1b6f06ae46af233fc0d020db70369108082980cba82410175848d417102e4c21dc10fc206a19fe366e19fe06840368836ec840423fc48d4133813360bff4271041986b7a19010d0836ee0dd48dda46eb0376c0e800745085a0cba8846891a885a0cbb82ac850e859f05a485eba1aa40da205f4460f01844507c2b6d15768cbe433f033ec66dc42b46cd4132827d436dc32041a04369410050bd884cc04cd0106517fe8ddf43780739823f086f86eb0e6e855b894784db108c84a3a11f808f0245a0be88cff0da3070809e30dd60e1109f64320235390d021b72123c8abb46ff01c48128e8ab714370cff0d5d0e6e46eb0df78637031fd141e8db7467f86a986eb0dfe826a026f820fe3d3e137e2ffe1234847e128f105d17af0a26031c8a0f82710bff82f621894188c2ffe08008bd745932164920e20c26040d215e02fa42f5d19fc8685467f81a180d780db7036a0164918fe86404613018142fa4418863fc36dc63fc2f5d164c85924577030982fa431fd0c808636031605f4831c850984df04f186eb06ea8378842a8247219790bb217a617ae8c7f4320241350c0a40e2174c2c9a17ae8514063fa1901207c8bda030281818205284ec44eb229b80b0c863913770bd742fa2309c13ac89d7429c099682fa23098174c164a091c865e46638199024d412391f5e07c2093505ec4623818845ffc2df818bc190216fe0c3f0b23062403110bff86fda377870b417b10dd48ddf46eb01bc00e1007390279218905ffc1065128e8dda46ed87008200212391f1e07d203f0900c82f6232f9189e062a04ff07a6840d212690d048d061a5d048e43d001e9024d41001091c8cfe034a820691f3c126a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20289 24384 == neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 76 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 76 ||| pos 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20289 24384 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 39, 33] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 8 (by decide))⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 18 (by decide))⟩⟩, ⟨(sz.scStep1C 3 (by decide)), ⟨(sz.scIncC 4 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 1 (by decide)), (sz.scStep1C 7 (by decide))⟩, ⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scIncC 8 1 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩, ⟨(sz.scIncC 10 2 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scPropC 11 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 11 3 (by decide))⟩, ⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scIncC 13 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 13 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 76 ||| pos 106 ||| neg 107 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b76 : f 76 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 85, 86, 92, 97, 106, 113, 120, 128, 144, 153, 212, 215, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 76 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b46 b48 b53 b56 b60 b64 b72 b76 b106 b107 b124
