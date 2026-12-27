import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 44531361898505))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 119309428007063) (.fork (leaf 101715094446217) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 51129505521691))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677910161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 55528088969221) (leaf 88253503491431971867082756))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875298439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 103915460059277)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 61026049777679)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 103915996995749))))) (.fork (.fork (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 103915996881045))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 100617327796375)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 55531042021381) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425))) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128107132035269)))))) (.fork (.fork (.fork (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 59929625501773) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 114912724033677)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 121509793800333))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 140244250453817950360633488) (leaf 102158438020455122562727954))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 46734814781461) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 65427317907527))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 141302345490649) (.fork (leaf 123710025179297) (leaf 141302345490641)))) (.fork (.fork (leaf 141302345474265) (.fork (leaf 123709890961569) (leaf 141302345474257))) (.fork (leaf 141302345441489) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)))))) (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 140203773452463))) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (leaf 62129856946225) (.fork (leaf 62129722499121) (leaf 111225898279995991999184976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528440393785) (leaf 66528440295513)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951))))) (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))) (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227361))) (.fork (leaf 4292897) (.fork (leaf 4243749) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4358455))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221))) (.fork (leaf 4407687) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4505997) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4456921)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4506093))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1335435)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))))) (.fork (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))))) (.fork (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1e4c0400449723ffccb68840a046b012700e700ec6076903b581dce0eea477703bccc6b289fe04ff814041d9487526d3f826181db4e0aa458782d7816b594561f0e64af45a503c9c1d1c077007ff9966d1f5607d603fc23fcc1fec635944ff027fc0a020f4b475da26180f608a3b31be22c3c110d94ae174e8fff32b0215281536054e03a101f001f5e8fb303ed01f701f74040e020802efc0bc4635944ff027fc0a020a7e0537814f01e868eb344c316e7116c40b6305ad02c3c110c0f0247d521eb11476052804cb06f540f6c8c7232b60272d13a489a205ff9d6486eb2375d0dd88d9603660366c1bd40def06d9082d5141c1cf40a150fff07ed99529188e06240625018981f3605d807fd38d6513fc09ff02800140414fc0a6f029e01ea10ec0898625210c8e8bbe23e8cca74875031aca27f813fe0501039e21cd9130c5a7f03a225dec110c21a6ca57652943e718d6513fc09ff028081e810eb089862d3f83e0d862a0b0f3295a28ec7ab58804bfa28406c9605a7f31aca27f813fe05000280814f814fc0a6f029e01f7916bc0b5a3288970fc0f100efa4753a2c3c110c39a52a099297b265d93801d568eba43ae23b081d7c4dac3282a2178bc1c38825190463daf27943e8bc968d9b06e3037781bc606fe3277a180846408d66435a219d00cec07564699034bcaeba0a0b075722409c7cc24b98eb2a0fa06c1233980d2c0698050581d59a1eed75d025203ab912768c72b8670986058782218174e8c97726aa313818a40f5264fe9169f04d48664c9a2079e70d1e0b69cd288d24468e541308071297ae2ec2e9dc97ac9fd04cb81330c134c5f9020a217991b360acb07018382c157e15ca174ec9fd304d2366c0dd80e0707058273909b809b702f32105115748cc216c76efac8b60fdb07ff992891d2c0774079703eac0fac07f847fb18d650a038df61e4e077007ff992441fee0ffa07d703ebcc9240f0b720f01d79c7ea0fff3052a11087e14123321f59214c91a8eb24280e359b1aca14040ec00eb33243369fcc33a1d6ac8a63a9e08c00986323da208c1d0c0ea2323e369fcc67e3a2ac8a639ce174e8a0a31b5990fcc8e28f7f07db98d6513fe64411e85646f6d3f8f83b22fa1460151c0a830543828f8147e646131aca27fcc8ba642f0781a301ecb04311cc85e1e22c6b289ffc8b95a7f1f8d5a7fc6c50e7603a101d281d366359428081cd9c87f70761ffe643e42a503a181dae0f1f07bf83eac1f5c8fb207db98d6113fc09ff028083d091d64898610cc969cae1542b4b05558fc50a300a8b02a302a3815060a870793990bd104c0943077781de0c6e0641e1d4d0e8e320e990a90c14641e1d7f6421721321ff8c83c3b0ac6b085010759982b9b4ff90721ffe0ff703af214071abc118320d58d6513ff79ae1ffe641543eb01fe11fe78dfa174e8fff3206a2a6c0a9c07c007d7a1f6b1b458ddd0f880ba7464bb8fd10c140c1a060d830780cdc5a7f03f122218161e10686b790366c1b3463f807a7a27ff1a9427e9116e1e0808290ad2b85d5a7f305503f1e54358d6913fc09ff028083c9c174e8c9747ff98e11178e060a060d0306c183c0caf032c03a780ef005de05e101ff11d7e8f4f5e33a26181b360d9a037601c88a882912f05ff98eec0fc48b0f11a4884051b5e86d846cb01b301b860de606f118f01150c0a8a04fba271c4ef58eac469e89fa42950418c8d1430dc15a44a234609a2d3c19c607f671d598e4dc73a0d9611a481749469e8dc302e33ee085410299c9404638a46cb036bc0de05fd404ef2251d138e06e25251a1b306f3d8e4d1b2c0dc306f3027e913ee88cb022e0271c7dc169f61b5e06f006fd02a4dc71809df6fea89cb84cb813b1e344370c1bcc09475251a228c138f69f61ffe637b474b01dd00fac07f847fb17ab8b4fe1f821ffe637307d781d79b4fe0fff3052a22187e158db9104c0ea66d3f982a876dc3a38174ee365454d815380f800fba2f6822b4adce569fcc6c20f830641e35fb04c3829af36c3f1c0f44875a44c3169cae1343c9f1ac41fb81fb40e8e079303b7c0e8c066ec68b635007936346820023ffc101e0742074ba3a6cb4fe633b2e0eb8cfc73943b7c1f465a7f07ed81f790ee0633bc67b0b6302216098b0fc987fcbbe41230146c0fd707ed03c982ef889c203a303f78c32e8b4a313c2359d19d60d12095498c74c6268a9202a302a3c130c0b9e05cd02e580eb060ae4759982b5ad5389961694619a713c35bb40d648d6a50cb8339819de620c464362de03e917d051694619a713c22ffcbe1a06b246b3a35a919cc0ceb067781a101a240cee0954886ac140e62fc03ab38b7c7ad428ecc5e660ae45af02d68c546875c475d2217af0758b7c1edce2e8442f18ba91b360d9a0376038fa866c1cc0201d5e5a0800c5ca424836f981f7ea1974471811c837b8e1c6110d8a8e192e8a470292029280f800f83705021d6116bc0b5a05a50221814140b0f07c5a3e39c334e27845ff818000d648d6646b3a1ad119cc06740675819d81b040690069901a701b160d2f050583d59147662b107b53722818e45daf6b16170cca5e6329aa92cc9ec06cd836c808d4a2cf46eb2375d1b2c06cc06f986bd5137449a01455628307d198669c4f086b246b3a35a919cc0ceb0677819f80d080d12067704aa4c5088b5a2f8698a1c1d5cd49643ab2366cbf7c61a306ef0378c0dfd5d76b5b656ed2b825c9087ffe21cb13d03d5cc3348bff0bbe22d68161e5f0d31030f53afdf1837713bc8c830cd410011ffe626d454b82a681f5c8b5a058798998c1618826c3348bff0bbe22d68b91a61a30587e0b6b0d1e0db864ba3ffc12ec6253432b01d401de60f9a07db83fed0f10e09844c302d7816940ec247f3b7f8b0cd43ffcc480874a077383e3c1f5607f8478537d21130c0b6205af02d680cdc0a36075da1fc10fe8d6edad910fff304c22d28c4608a4203a003b481efe0f92477fa261816bc0a3630cd21d61adda3e2e1ffe622c4775386703b343ffcc45087c870ce07aa87ff97d841d2e0fae0785b886c1eec8a3207b123ffcbf7c4a04310a075e87ff952591b360dc6250201d79146c619a6b7688c81a22e86b246b52339819de067e0342033bab8243d090fa8e1aa1ed754966bba0366c1b640dc6b8dd0daf6f232373878322d8c0fa461c1304c23eaf0d5c2218ad94427b30cc186f8c38461f130f8619e8443878083e918664be90e1a105b1815c0ac42dc36033703a9d7dc48a070365236691b2c0d9b06eb037e80e60100e30eb95a51c3aaa32049251a6f828c028cf0ded5a2146408d66435a219d00cec0d3206978282c1df68a3b04cb014a0c37a84e64549a31c81344052c0a2108871e1d09460739a2d8f04c4221c3c458684b86c5f4845b181df91df6dc3c450381b291b348d9606cd81bc01bf40dc606ef01cc0201d5d761fed8686a7fa8d5b4357219d019de0d2e0699dc8382a41837480743ffc0ee860a80ff10fffb8690887c1310a8f2fdf10b5851b619683e960a98443876283e95f488641819b8b4fe4b4c23aa05df1b77c8ba7464bb852517940c4e0627818a018a40cae30bc36b6c247e04be2b7095a501fa6cd7926db918251fce8f7b6308b4651f9843b09110c0986058782828c1308b5a05af03fbd1fced70d2b5d0db8c8eb2d6bf46c12360d19cc0674069301a580d6406c4068f171201ef6851c30aa83d498c2286fa46fb21b301b360d97c1350f6770a92e50436c4234d08ac60fa0875983ec0c408ca646118af487e9c1f48be828b5a05af184a8ad280eba43ac01d71ae1a56ba23acb5afd1b048ce6034b171201d5c851c0503952593040549646cd837181bbc0de3037f01cc0201c575d0ead0c97423002828110c09860587983b90a480a4a0525824fc19540f8e47c5b5c34ad7436e323acb5afd1b048d834673019d01a4c0696035901b101a3c5c4807b521470a92c8d9b06d901bd01c9e08d3422b183cc0f40e0fa087581881c1f60ca646118af487c34193117441750c1ee89d3263504004653218408df6e24a136c09f7445b9444c37bc6f9a0cdc0a3625a611d500fd4d6ba095495afd10bc0a0a307022a38201ce0dd0f5d60d9451d982c305b41cc1bf78398aa92c9178c1790f5f449731d651b048ce6034601a58b890219907a9b52591b360db206e301bf80e2c0e370469a11a9b8c2845604ad82568094860ad4549a24ed0b84052ca7e9549646cd836c80dfc07160719574c829402658420e8d9b304e2773cebdd504c94bd7236b4fe1d6a1b8c0e37085a8ba38443609885b15f48878522d8efa44221876143ffc0ff80ffb03fc1825c7e143ffc1f248f9703e75fe786d9037191c9436c81b8c82561fbc5fe107c383ffcc1008bb702ee03a7c1d440ef203bd03e6c1ff4e0842ffb2366c0e60100e2fd4b70aefd4427f80a025e14253b876087ed019b81ffe0a073001a27fc0a02053c303601d301dd60f9203af21e99bfec8d9b06d903718940849fd608760273025a1120112408930251039e91cdc8468687d026181b5e86d846d9236cd1b2c06cc06cd836781bcc0e3b0393037881c1636fd438e1297815ce8574454182a1cc08cdffc0ba560363023a26181d4d78520ee18102174e89f744e30137013bc8bdf0bcd603d301e329dc3aa529dc759529dc0e6c07522981a28f8bcd9588e192e8ed3049f024fc0ca80caa03ac21e81bfec898606cd977191b644a5e5fe3210182bb1808d1d040ed3adf3601c44c301cd81d640754073703a9af0c5804cb5908ecb47532af491b648d9b1b7ea28ec7674112011240893073d239b957a48daf436c236c91b2c06cc06cd837981c760de20376499a874701d182ef887702ff397a5c1e4d7fde174e8c97461b819a817f4186a1f477fd61b357f920800892e6f862235c08d83f482e1521460b8b25f506b11a28f8097c50f0ae2b0ed2078d03dfefa44382c1c7d7d1e146d5bb60b04077007ff97d58bf8489fe04ff814040a785fb52fe297f3c3f6426ddcd0414a811463e1178d10d9f6b87d3618587839b80ea80eb2039b01d480eb00ebe2fe097914753c3ffc0f908b0f1d5f0f87bf8104c2bf495fb22fdb977c86e32371d1b360d9e071f0841d94bce17e161e0e6ebea10fff07fd22c3c3b043ffcbf4a8bb702ee03a7c1d440ef207cd83fe9bf4e5f0e1e1f04c20503dfa487935fa3851f5fa0874701d181f477e42b78e900e472f2397d0e608e6346cb01b301b3606d0036f037581ba60d9a071f01b92807c3ffcbeda877607cb03fddb4ce0b0b033703f3dbd2c0a0703c321308147c5bc74807342b0ac500e5e472fa1cc11cc6b4ab06cb01b301b3606d02850a1b781bac0dd306cd038f80dc80bffa01d0fff2faba3b481dd48b0b03370281cbeb60ec3425f0869cbebc90b546e3342d86e3d4ff117fe5e6ab67504c2051f16f1dbe2321debe905df21d1c07c40bbe2338c147e0a07be950754075901cd80ea40760075f5f48ae15370c885ac3f5efa0d2978b8aa857445459312d1574e3be0f88066e2f86216080fbcdf1d428c17c90146c0a33050397ccc0efcd63db3e304c22e13240391cbc87304731a36581b3606d0036f036680dc838a31f910bbd87a9c338cbe4284c2b86f5f09051f970dd151f7132be3484c22f8b0f06af8a17c581e0c8a3eb86f048c2f675e6c854701520201c8e5e43983593073141232f84c2ffeed257c21091807de6f675e6daf822151809845e8c1e075ef12f4503eed1e06bf2a1feb2366c0dd80e3e106b8320cb3e68a3e2f6c37bc90a90100e6502dbbd8503dbc384e10320cbda459f34781a28f817fe232043592359d1ad48ce60675833bc0cfc0d12067717b61160e1a6f1f6b22178b6e80a072f3507a283ad3710511060a0a2b7006c0a11f5588cbd1d339e1d66898695055e892f5317ab8bd8007c42f63a2a3eb2857b14140f6b427dc48d9a46cd81cc0201d70de0a300a8b02a301f10b8b20ebe2f0f221787dc489ca0365236691b2c0d9b06fd01c680e603ed0bbd70c9745b3816d01d7689860587976b5bc8e1742097c5e9d47f917a85160f6ef20fcc8b0b2b7cb5b62ee5419b80f885e946f4b03f3d16175b3e0a8d7a32160e5e5639375adb2dde21608bd1e8546bd155e8cbd15100e6e1d3f47854793396ee3d00d83f2432881f3607fa05d5832689b760a072da7212f80cdc564f085a970a9806c100e47e921cc11cc48b07051b15d811b360d9e05ff836681c7c3ee229f9a107851b01f480fdd79a2b854be9d941107c42f0817921182c0c1707f903d39140c5e11075f21404097c066e2f27936801f9e8b070621a35d91af68ce60677819c81a1e0d02a7b50546085aa37191b360d9a071f1297a503c3f5ef22c1c695725297abc30066e2f18a1518151e10b546e1a37191b2c0d9b06eb036681c7c5e3627cc3ee69f733297816164a082d6d8f46af13b3680a7f88bff2d6d976901e8c8f6f450301472d68ce450bc3c53fe2e1523aad201cd3fc439822ffe504c14700cdc53fc6e2c82ffcbb483aba13fc05012f0a1716475bc1518216ad696b69f0986b8b3085e04435e0ca2e52238ce52578210a900a8b288cdc389f7121b291b348d9f46cb0366c0da00dfa038d037180e600e3f252f177ad0b040b0b181a83f68ae220fd70807170a90a38066e2ef603ad91ededda49e1d5adb1d6f5dc72ee506075432411725f950403896644cdf6e16028ec0a385dd44280814f814fc0ebe075723ae90eb8b86c0eaaa7309190577391d7c8feb47f1a3f3d097d70e60cdc386c26db376907a9c325d16ce05b4adb50a9284095db843652365da6c28d96036602a381c54071a038c01749174c85c86edb0b839080a4626e2ac2e9d0d948d9f46cb01b400e080e3f7e310a225c9d0510844302c3c141456da438d238dd1b2c0d9b03655c55ae94a2d280c0823204300016a016a60644064381ac91acc8d67435a235a919cc06740675819d819de067e0342034e81b1e0cfb0348034c81a240d8b0697833b825525d4705039755cbace88ff0e8c175a09b0e0fdb2eba83b081d66075a475b22c2cad595be6130c0fde2eb836e71ad994f46b8b207a247df23d691f768a3b0587169b652cc14d8eafd752c9b0e0a0b15c2226c910844d7d07ed83add130c0fde2e4b22218087c0f9f1c830fbf8497248fcba9439076ea58150114b6093b4505812985708d3f608c5053643810400447f811fa784c2968125c8fff1190218080b500c870359235991ace86b44673019d019d60676069d034c81ac60d9306890362c1a5e05404505844fd08fc093b4527032992cae86620800892e6e71a25d80a8c0a8f04c3042d51b8c8d9b06cd173e114b423204301172280d648d6646b3a1ad11ad48ce6033a033ac0cec0cef068181a101a740d57035f036081a640d1206c5834bc1aac0cee02a02282c0b145c7f2e41229381276847e024822479082c23aeb9d2a3204359235991ace8d6a4673019d019d60cef033f01a1019f60d1206775ce2875f83b081d56875a47598fb8a503c281ee6ece195247e08ff023f12fd65dfc1001125ca320430101ac91acc8d67435a235a919cc06740675819d819de0684068b034e81aae06be06c10363c1a640d1206c5834bc1aac0cee0954972b111fe0902023f0205d0b14093b447111729105e5cb202a02293812a60b1eb905053602970143843488ca6465b0c8e8200224b970ca0490448f22178082c081744230733d0a6c0a5b049da238c14162b844639019089b0e4d7d07ed83f78b928da7e1d675c9050cb81f917f8a1f7a46420fbf601b0fcb858782218b4db718e46408d66435a219d00cec0d3206978282ee38432990c580c6e191d0400449736991b8e88422048d011f8102e893b44178254c58f41001123cab7342391cd08481031c889fc1c581c640e3703980234d08d4900e2e30a127812b42398ac57234911a3dc5d84a3a14c812e4574115274a0846cd836c81b8d69c2161e0a0a044315be2e2a5713c5d3c2e9d110c107346cd836680dd80e0b071f4a6f885aa3c0d1e045c367253040044811342108e4081745058211a533c3b6cb87a1d6a098409861d4f0a0ab855088703b13ee2ab5487308583dc29ae1b0281ee15442d5ad52371a110e3c2e08fcc91e0dc8b92943680398df9743ffcb4fe3f0a8408e31a0a40fb7a1907709a0b4c45a0257a5710ade3a2178b7c20f87033703c980fdc0fda2e0ddbc482002204ad42c2b48b82e85012b665be785d3b70150a940a9b02a701d081dac5c0c6b6636b6c110e3c0a1f448b0b2b6ab338d17fe0d9b07058ae2adf201d180800892e6dfba102811ae046c03a935b2d99cc8a361c83b5c52880d6fd49afb339ab7ce8b0707d193c21464086b246b3a35a919cc0ceb0677819f81a240cee98f53ed099cd05a82207092285878e2112a3b338e174e882704c38262c098c0e76076303c6c1e3e079a079d169fc0cdc0f2244430221c1d54877c6d6d81e499a9a56c96671a2ffc1b3606ec09cd0f27079316e681f476efa08c00501033716ed1b76e5a7f0fbd0bffac8940f35fd90feb88036d6e246410fb61cab15e687cf56ec172ac07805f788f9ead3f83f0c0e880eda07e303e081e06d9f345ff818104640d46246b3a160819d658220689069bca8a0534e0f45054a2d3f8f9f856916c9cb6a607d22d68214040cdc0f8707ed01001b7048812074f8e6ad46408bff030201ac97e700ce60745a19e80cfc0b07a8a90fa303f7027089b40530342c103b7c1e8ebfb21fd71010534de401b6867224b90c000602119021ac91acc8d6746b5233980ce80ceb0677834e81a9e0d8f0348034ac1a4e0d4e06c5833b813a6532d4537029cc94508c8a297ba595d0c380458032f22dc849dc19b80e8c5b4a2da6dad0a9ff121aa9ff076085d3a2a6c0a9d6b760a0204be2da0a15281dac0f7e07d981f70b5b74f46b6540fa329fe22ffc7e700fda03f708c810d648d6746b52339819d60cef033f0344819dc0edf2d6d848fc1e8cd30342c1401b83df03e4c0f996c7213c65b16473f81ef81efc0f9303e616c75a8ac8501b6395ac31dfd0a36025f14ff19a28a32049010d3a8200224b9b5d2840a046b811b011b40937076b01dd81de4080b2d62019b81d86dad2051b14ff1a7fc0bff030008c810ea4ca084359235990a0204be06cd833980ce85715469d01a401a64069c05a9816a0190e09b2077121dc957080ecf4531d0c885d3b6b5d0a940a9b02a701d081f6607dc29e8a19b8b5b0dadb0759ae5ecd9541404160e04bea7e55ac11e050fda2d6201fb80e8c5ad11e0d0604a7f95acf1f6853038280812f8b5928582058395be43f243e8ed63c15dab7cd4c0d60ccd3e5a7e5048c1d2222ffed5156add0bb4079a07d981ff819063a446d3f82ffcb5443f0eb51c0fde079381f4819063a4445ff96ab4b5528582a8c50400440b169fcb5441e42b546bef11fafa3e7994108576b5415a9a5f9c128211b360dc6037f01c581c6e5361a809074604e1169fc0eb48eda0280819b846408d676a28233ac1a2469be1fbc5a8442a503c7c94883ef003e823e79160cfc0eb4fe1d121e4e07d21f78169fc41d83d6a15a5698a72f68c466068d43546cd837890dd806cc04e5a1b601bf608cf427d0a938807316beca3411a9416a895ab0390a8608072337ca91007304897ca09853f869bd381a726e146459f58b950c8303370301c1e4c0fff2d162311c0c480c4a06510328c1d3e0ea2077901de81e740f9b03ee01fe81ffc0bab02ec03268193c0ffa6d1f03c3d09845a4003b03291d169438336d05b2ad828081612bf6c28d80b5414b7195eb19d81b0486c246c3b428519cc0ceb0677826180ce40cff068701d810b09501a1ffe5a064305019481d34074e03bb03bbc0f340f9607d983fc80ffc0baa05d78326c193e0ff76d0981e19146c05aa2cfb11a290a023afa091804c22d04a1180948e8b4a1954ae0c5b03e52aba8350ebe428081612bd8568081ffe07ec47ebd9f38246028d80b5459f6075ba14040b0804be021b01d1871b8231ea7f50460a7f7049042391ce083ef35a56cf7c93edb0323bee0f88592c44ff027fc0a0259e807ef59d685d3a325d178e05e4060d0306c183c0e9e03bc0177817840f0e475fb4915b0dc888305a5028f9f3342e9d192ed9aa42a702a7c1d0e076c05df817881e04d48047a1a3acd16940b52051f0220ca44abe3d07d3b60c4b05e59af2cdca2de8196485340549a14a03d642e890b8c59b004a3a370d1b2c06de024b223cc3d64228e6e4439791cc68d96036801b7ac19564b8b33a599e2ccf96681b342c9f96c0f8220e95d41cdacb8c39cacb8c222acb8c39dacb8c11b811bc08df040d020780ec48ea64765b267193f2d929451f01b791b7c8dbf45a702d48161c0d9603660366c1dcc8ee34381038881cbc07340701038781ccc06fe0807165e11504217745c58e0e29704325d15268534065922de8662a055e0b290ba76cb0213181cee05e005e301df11d54d0a1451f0220c169c0b520e10ae52d1e56d8380f290ba76ca5a1120112408930739a39b91cf48a3e04418233d1b5e86d846d9236580d980d9b06f3038ec1bc406ec7cfd50a145a9164d975f6541a1e0d0a86054503388201c8e5e472fa1cc1a2040d9603660366c1bac06f007238379c1b3527d21d4e9de2451f164c4a160e91241ae8d9a5f4ed44885a51609475bc3c191d1c0770b24f0a3e0441d429ac3003f780e8c5921476b03dfac67563d90ed00f1b03e5164550b080b060757a1f0993f28b4a2c67b2abac6c03abdb22050a1696932ab85a5016c00b5c0f8a43e3280b83c421ef246232788c0a300c1f03da21ea9b1ee0a072a3d2366c1bbc0de32c7c83cfd14c75dae13c604ea41bb0548b0f3040044973633911ae08db076303bb8100c58d52c6c01d49af8650a142d8016b81dc487726c6c9637914660ecf43b32281cb0f35fe66e02c7761f72b1a3856e0ad6a0a3c1d9a08c049f945a558ac82c210c490ea4d47c45a5161bdb03f4aee0fa458782c54a2d2816a458b242301494c386a58bf2969077810fe40a3e2a1852df85d3a30dc131604c6079b01780178c07924789a28f87fac8a0606cdbcfb85d3a28f8b156d8ac426303cd88a8d4b4ac37c1d711d554b46b04a0a3e2c4a942850b6005ae075bb54c9146658972c4227960b0ca1c2c47b923d790a045879afad07946c330f2b85d3a325d18360ebf4fbf270d4aa648502053d028cc0f7891694531811283ee2885e1ce208caa850a16b81d749c352a9923d2914660a0607b9a3d7daf7cbe9da8f505842c3a22d28b04a47a61e4e0fdb2850b61b0a209443aa87a87f245a9524587ed94285b0d008833bc521921ccd8eb78f10880b83dd82f11502e2818c623416080e8c0fde07ed960e9151c100e42e702e6c1cbc8e5f43982398da1428d9603660366c0da00b5203870388c1b3406e42c1fa2e9d1536054e054f82efca44a8fa742ca3450eb50d60f51e4f4b42697e8794106bd0ac87c383c9ec19c37691b360d9e06e301b815d1c1f4ac14c1b915d1c37e9b05a1bfa0e348e3746cb0366c1b860dbf574757bf45a516094147d609208c127e61dbe0a07af7d0a3307b7360647ad44039a208b9a70e61238e507f08e604a3c3f5caece066e03a315ff112ec0986026101f79180e0f262c02a2edc19440ef205d5832680ec08f0f451b5760ac01b5e683c0560019c3485aa0f0d510b218f83c19146d5f7eaf4e57b0079301f79180e57e545db8189018940ef205d58176019340c9e03b035e8819168d8243612813d19cc0ceb021a52ca87d195f5909180a3602d510c7cafb655322a3f8a0ee7dbc1001125c88d70236134243a955f090ea48ec36be190c7c9e38876e42d8016b8a8f48d9b06e301b980dfc05282be2b3770549c14a09bbae422169550d21e0cd7be45a514b46a1fcab019e38885e02d8016b873884d542bd903ae90eb89c7f67680d46ab12229ea76941768176c0fc36971a301c9c348b4a02d514b443c3411801fb40f262bcca1fbabcf42d280b5432ad69690f0fabcbb5e680f008883527b05aa7ddb0fc607cf15e543ef55dd2bc84301ca7f649f945a5150daa1ec14a0132c576c0549a14c8aefe912f4365236691b2c0d9b0378037181bbc094742750228e40f4274942b40dd646eba251d1b2c06cc045181bb81bc404ea903d0dfa437f236581b3606ca071d81bb0225f433614c685ee0a50257f4549b35e906bd52591b360dc606ef0378c0dfc10b5aebb32bd46c1252ca86e4325d0a5009960549b58ad14c6053202750251d13bc84ee44ab15c8d197c0a1a652f2ae486f755d181526d62b42990251d16ff5c9e192e8a5205298251d22ea0b0f29ff2221811a688b6023522e8d16bc0b5a1a93b5bfdadf68afb06cba367d1b2c06cc0368037580e080e06071f929780ae484e844dd8568858794ff917468b5a6b450c9744cb013b913bc8956065f028691bdc8def46cb01b300d940dd71f7122cfab89cd988aaca32091902556448f43f5c85ac48fea0541b401c7f297a255285a80687a33981b040c924324218d818de86320b50123f1c32b1729965472921b640dc60469b03c1a624234d8c7ed3120f895bde17ff4ff2adea8a8f819d56f31fd440c082a440ce86f32379d1b2c06cc0371512585a988c810d648d6a4673033bc0d080cee091f8248908e52efe70b835aa0cdd5a960d94ab810495a1259a2368548a24705d045490b9f838d236580d94fb8a1f4656cd44c383b1c1e340f1e2b5615a9a06041f4ab64c2218759c221c761c221c77fc1f12b61410010b504b4c23aa0e195247f522a1e4e56ad03b856ae8200224b98c020922627a84908687a344919cc0ceb06bb036081ace064846492315c43384a2217750746ad4f07701f95a2a4884088d9b06cd3ee2a9fe22a3e061c2d4c95900b5323aa505386710403917360e5e46cb01b780e1c0728024b22c9d11e6319eac7c371a09843c1a16940b6325a611d50ad18564303c4039ceb44412f834dea323507d561e85a502d7816b40b6325a611d50acfe8e6f2b2187628200224b9acae888b0223022381cec074003a1039c91d1e8e92450391d65ac748d82436121518216a8ce606758370d1b8c8d2a067f836581b36046246eb036681c7c085e2a4b1297893fe0e7e427421cf113440a5a207f5643077f83c080ef80a072b1221518216a8dc346e32371d1b2c0d9b06cf037581b340e3e1f7112978a7e6274a0800b865491f9414ca9148c761b36dbf6201c873046cdd496ab1681d181e4c040065a611d50a142b865491f9414caa6421972a450fbf83a3562984813905864bab3f2a4b43c9aa4a44039a15687304a8eb8a3ab0e228f814763beeac3c8b6302d70fbf8781a2d683c241dc008008f262850b2d308ea855222a9903e7c1e0685b002d7069c91f7eb6e3107d11d6534de0d8246c1a1b091b0c8ce6033a033ac0cec0cf3067d034180d180d1f0693034a80d2c069806a101a981aa60d5a06b101ac80d6c0d7203620364819e4067c03410345c1a3c0d36035001aa00d5806b006b5835bc0d900cff034f0354819ec0d2306a50274ca9a8556c2ad48205daba2864c031b1537417748c57aab7092e46533572812768a4e02dc02259fc9c24b9125e55b12ad902ee918de55b70310232e80a80852c052d83db91eb485282a3d2366c0dfc07302a3705f605f5956cc457d525e09948ace0ba8744214bc04580b2a276a90ba80a0b04d9a31caa57c1001125c88420200955e0194c8c562ac5224bc115c04821056a2c1caabc884604239565d14bc40feab288c6f0e880bba849722ced12d622be66be0264c19760cba112334b90310424b912768a4e02dc144600cbc861005dd22abc18de056202c7355f021e701ae08008c3b0d15a10985f9424b9198c064c031b155a8aad607a26ab7024ed094955a6115c04829bc90582860708af45e1090772410f6e453183d690a50547a6a440366c41ae041450bba8074ed2424b9125e08aea8290400449723ffc102ed52e02ab026c80f44d53107b72298caa708b072aa5220b8083445a19e1b0bd7461d955149e1a8530a8c70400449722178082c0b2247ad287594116a57f4497812901b360dc673a3062250b10332c158c054053e40b3b82c24dfa8297014494f921502242e10a0430c08bc11e06862044610116011861a7245e9017a2a73c2b480800d0a163aa02d8c16b40f021191a1e116dc620fa23aca69bc1b048d8343612361919cc06740675819d819f40d1f0693034a80d2c069806ad035880d6406c40679019f00d580d6f067f81a781a4609d32a61a33180c9806362a6a153741774d4e548502186014be22f04310268c811840458046182f480bd008174bab2239841bc10011df4d4d903bf214b814161d646519390582ea0506d4fee8b070c250a632a4b2366c0e60100e42ef04004ea80b14572641cb70271331f8966054c4420091e1110945418462b82f5851ee118aa9821002194c8cb3a97f08174e5b4f0daa5081df923ea0a0b077db52bd0a580a5a077d352c119be100e6a4401cc11b37344aa94f52ae125c8540451122938e76c14b014b6257f442f4f0d82002241c94ce8a224427814d98074325da92c8d9b037f01cc0201c0cb2453302a4d0a503bee456a2cee1b343ee2a19904006850b2d308ea8386545af02d68247e505307efa120097e2205e192e86ca46cd236581b360dfa039804039057d291c759c28d88ea80a36a8f74a470ea5126c8a2d3f4e05d3a36681b7e06ec06fb038f8351cd46b6866a1220137405fa0911255ac493c2e9d1b3406ec071f06a39a19a85e644dd104e85c30ccea671b428c1b360dbf037501bb01c7c4a08205fa125909d0d0cda5cb0f8269ff0eaf82002100810140438225909e32a2694f2a9ecc28cc1edc8f5a4531814a250ed510975f6075c6887b4a950b79463674883c1a1b34112f46cb0c071bb050a18603942850b540b5203ae23c1d1107506aa5a43c1a0a08278a1db48584296902d487714835d1b34a19206cd81cc0201c38c6697f0c974237023781db684964ec4268cd93e686de45a902d381b2c0ee347732397a52ed4ae9a209428608008817444f0212823142278231438ed1c7c8e3f46cb0366c0da00daf06e30367d04ac1001097c38655cc489228280812fa68fd5000092cbc6229783c5d836f34f183704261a52542408ee0d43fe850c301e894419b8180e4d5423105009820022128e8c423f825b53ff85d3d4fb846403ae5091fcd4b83592359d1ad48ce60675833bc0cfc0d12067753da8539029dc14f61be04e8b8362d1b1c8ceb0677833a80d14123f7dad53d607ddb35f6981d36800f44a36546cd935f5feb42e9d1536054e03eb01f681f44cf1d1f3f057629ada1f481d1d4f0a1b2c0d9e071d8376a97443f5c1e8ed34b11b2a366c1b5c0dc6037401bd00dfc07160719038dc0e600fdb29b9121a0a72e8fde064bb4c0da73c21774549a329c0a5409d704eb0fc21128eb54355d78274917260dd64f7a10f68541014d014ce393744a3ac0ada5e0d68a125c8c9747ef08c810d648d6646b3a35a919cc06740675833bc1aec069006990362c19dc3ed669bb214b00a680a671cb4232c9128e8cb302520329912768c6e1c92135f03a30144a42eed371466301859cbe4fe50689427e913ee8a9351ea2115810ac052a04b7025c8118e892b45d1211280dbcb52755d790f683652367d1b2c06d006eb038fe974430dc0f4487e203f003e7c1d140fc725042366c1c2e0730080702c4a671c278c3868534a5fd8067e91902feb8803686b246b32359d1ad48ce6033a033ac19de0d3a06a7835d819f60d2b0693835381b160cee04e994c6ca65a403503f101f801f3e0e8a07e3d323849734c0915d40a5e052f824ed194c844c061182dc82bd4699d9afa50a31feb2366c1b7e06ec11db40bf8200224b916c607e207cf83a281f8e0f5a5045a14a0132c0d9b06ef0378c09d404ee44ef21128183e08c74621a210c08b03f1212773f4799cd0400449721501a5ee84580457824ed15d4081744a9820bd5cfc1001118e903f444bceee83260315870ce298a64a852e846eb237691b2c0d9e036501b81610c2e9d658822eb13a5108090cb05d4186532a903370301d8d242b3c2d143f5ca5ac8ce305030ebcc725231ee024b2ba943d74301ca142d10405033a4483a301f101fb652b0285594af50a403edca5930672a20d3c4c1f640fb5d1b3606fe038b01cc0a56c109d29240f18914154ae2180e0a3e9c7305bca33b0a3e05053a449f6414971f6bc1b791b848d960368038ec0e5cea7ea4f0d2ad690d100e851f14a8a952ce66da5128d9746cd28649171749f641ae8883292e0d9a82de0835d0d948d9a46cb0366c0e340ba242e302e2c192e8dc6037301cc07e0e89474659223bca25e8af7106ba1b291b2c06de038738f1864bae66d0d948d9a50c9236581b3608ce06e5037180e60512f196506cc06cd811981b9e1108a4bd526b479903cdc1e54866e060382d388c400f2369242152019be0ce2a489526968c8d258a933149957067496270634962a4c0866c02a40337c19c548faa4900883a4b50dc6071bd13086cd830dde23d495ca43c3f2e180f4286180e3eab68c907789a2229c2f43592359d1ad48ce60675833bc0cfc0d120677524682bb016f290cc440e63d527e475fc325da480523e478d521c864ba3dfe90e548f00f8942ae192e885e29132290814960ed207cb03e6c1f1c8c0705a7148bc93f21d6221c8241f1dae21e811ed4845624f92835d468a379ea436325e0a940742078f01f000fac07da07d52301c169d4286a1568cb25c820730a8f2a2ffca42a8c07a39f0e8e07ed81f48180e51e829072fea03f0547840e880f8307cf03b681f8c0fc307c101e40a33a075a451f0fdc10d648d674673033ac0cfc0d120d37947d89afa117268cf51a1842f0835d803606ca46cd272180f448d9606cd837280e340dc628988f1585d143c899a9a08877e7f074607eb83a380f89475e16160ba6438d238dd1b2c0d9b0365038ec1c1638a37e490ba768d1946a4a39e51c8454d815389e3e3e7e174e8c974627018a01f8ebf304585d126a8e1947151e754706a382d1ad1f8d098728d8879085d3b46b11d8c0f1b078f8207c178c0f2266a682acc22e48d9b070393c881d54856894fd0b0b1f86045c91b3717127e193682147c07de4585ca4d85d3a325d1834060e03f122c2e30343f6c1e4d467e7e5420d73b110fa3a32b0d9b9c970b0e2522b46401b3645bc46df82a2c9c96125a1fbd464e9a2237ce70694286169c1dca169c1f1a161c399b58fc0ba6a89e145551b8686e246e321b911b2c06cc06cd81b400e1c071a037d0388c1cac0d9a06f58398c174c8ba242c102c3816160b8b28b9028f80fa4427641ae8ba7464ba15281536054e054f81d081dac0f1e07d981f680fb80fba02f103acd1f3e85944593a32c90a0209260491823cc18b60b474283031fd78be7dea174ed13e46cb01b281c44513f454d81538153e514068a1816511c3c8e1f43660366c1c6c06e6a26709230477867642d1428f95d1c835e893c37280e3544ce0dbc8dbe46dfa36580d980d9b06e18372c1c6e51310cec8ba28477cddd8d0e0ba2864ba329c16f43eeb42e30251d14af21d20b5528a6147c42768c04387a1b5e071a20cb06ca46cd236581b360daf06e30234da06e11aa0d94912080cb0a061e970c23a15d0fff07e123f890b583faa174e8c379f374f085d72910382d50ea782c214429147c05aa1e0d05aa075ba8d5d71a23c1a1a241a6f9b8950ac2855b4bf8587233e82c103b7e7874320ca1ea89fe02808fb4287a42a38201c9bf66dfb0756451da9caa86dd0f2a878212320ef543c109190902a1ce8d9b06e3038dc0e60100e1c63017497e74e1b2174e8d9a0705838f894bc41260573a15d170d88ab702ae3f19891fcdd482c102c2ca1760a0703f703f687da0b066476f83e1c9e10d0ad091f93bd47834e5a44e941bb01c7c2107652f396986e301bf81c6e07300549a83140a4c094742a02257c0b8c0a6246633eeb854701520201c873047312366c1b3c0e3e05d3a841d94bd3ffa0eb8d0ab1d4f0b6e244d0f8775cb0a8e727f0a8e0807239790e608e6346cb0366c0da0fab61b34be9d9c3f4f29433602a1815140a8e02a40403919c60cdf0671063081cbc8e5f43982398d1b2c06cc06cd81b400dbc0dd6037801c101c8e072806e98379c0df40d9a071f01b90a0628582281ca11800a02058405839415c95dc0edf07ed03c9ca0e28a33051b0fd1c9c703c0e0fdc506b47c391d50247e4dd59e734dba25a611d50a0c8848c1f9110c187ad42e9d9baa0f036302212f89af204906503a3db911f409b60517a85184e5c2178a09e0f271f7107de820031804102ecbbf96890ba7454d81538153e0f7e07d981f70177e0f9f66f103e8915c48f024272028d8097c4b4c049121eb108e045fe06330a1aa7e613f0a81b425591ca540d1225e3ade7e8e0eb7652387dea8052189018940ca2065183bc81e7407dc05d58176019340c9e0645a36090d848ce60675819c81a1e0d72067f81af0a02e07606523929287e34140434de380d26ea23f1910bc123f0787b2978092cc9ff027424202433c3b7e7fe428d8097c3f0e67f193a892b8006224623233987d5206b24b1b0997026634e6a7efa3058182e065203cd03ecc187e8d76435e2339819d60672068781b089fc284600280869bc9c340fc367f181e19714633a5177b3811851b048fe69743af9948f296e9f9689ff028093f309fa24fd865148eb783d123c880eb4912f118dafac9161cf60a15a44fcd475530c50e10cfb8a7ccd3f1c5d3c2e9d9f1e4f9327e1a2a6c0a9c0eb36523ca82a7dfa3aa9948e43147f594fb4442f0fb889f6aca29231013edc41ae3a9e146c45169be9112f0eb54fad42460fc880eacca47279d22c3e18253ea01d4eca470781a2c3dfa3c28d88ea84b4c1f8a84aa49f388ad209360e34c78bc28e655682b5aa7cd07de85f9861a9f683f479fa3a2c3c420eca5e02742f658755c3c6c1efc0eaf6523ca5ca7c323c6c1efc4f88077f212f8146d36c641ae3f220f554f55278413d950fa44f7b276b93c389efacf220ef93ee2106b8f038246012f8146c462123aa12d309b604b005c32b34b89af20922467312e7d0c448c464359035c80d8822b55cda28595f5fc1f489ebe1c2127b022b4a79f53b5e79d41230097c3fac27ab932e8146c46045f5d0f5a856913c39fa3c21789e6c07d227a0a48fd0ce48ce74675233b951e891191481233980ce80ceb0677836081ae60d8b06b539b4a79b93ce938424f3b03c122c2df90d35f60ef43c881e06bf221eb54edc22073c171d72848fc7f5807d20783212591256aea507ad2841d94bc041e5cc54a8926de212300fdc4dec03e903c9e78e43c8980820887816d0fa2444382c2dfde53b111fb43035277403b7c9de64f10278701d69147c0b0b0443ceef87c12221e77653c226bec10010ce40cfa068792fd440bceb949dfc8a7f0df021b111b1c8ce60677819f80d14fb5a9a969a6f4687a1a29725a0ce60677835d81b1c8eae147c08879ddb085e051f135f50aec0a079ddb08467f253ad674890f82451f0281c7f0ae9121d6e8400676d2218808680edf040ba33a919d60d8b07c386f8051faaacc55eb0edf07c393b2c9aa839c41dae33a3434de4ea2673d233980d48a844435901b12753c29fc37c086c446c5a339819d60cea9d454df22731a21789ce84ebb044381d698c404e8e1d6d4ea0453d029ec9d3e4eb1273b8835d9a963f2a04438fbba6aa13a8919cc06b20362139dc73884e7a43522a11119d606bc06232a6ec51402eea0cfc0d469cf54e9a506ba221c7e540eda5f55876ea73b819b8147c4e7826fd0835d1b34a19206cd8e318110e42f51f7d3f2a41af04004687a1a211a24868a4673019d019d60cef06a3035d81a860d6706c702b69392c062245f58212c563c2b6d9b8e2b6a95d4835e41ae88871f954d16860b0305c0ca40776075f3386818848fc346bb235ed7e180ce6067783f3d0ce40d0f06814c7a851f1387c9c80876807c983abd9cb08576268b2e6a4140ee6a20f84bfd646cd836fc1c1604964495b392c9c90066e272283e09735304820b78391b50d28ba6851981ed1209a1eaa1f1487aa4f79023b86eb81f1a9c6a4e395c5f138ec9bfe3eee0aec0a0775ad0a0774890f5a47b7326847ddc2b489c344e09476f9381c7488ce29218f828cc1d6c8eae64d08756890b8f05c9c488d9b1feb4e0086df8125912568a060f12245b836527659303a8d96025c33a1860b0305c0eec0ebe4621235d90d788d7b50242339819d60cef021a0343c0d480d02155f8adb876f937f19c08431f26ff8eb69e0b843909bfe3ad645030f469feb2366c1cb5376e7488cdf9433725739c8a278b00cdc4a1e20750a3995365288613fc121a451f1338d94b00d9b9bd1058225992366c1b35379a41ae317c74890eb742c24de0829802e1825b43e7d110f2bba147c07d20793cdda84554dd8847710518503b959a6eb2e28c3ef42df80a54257a0fbcbfb337f10d8246c1a1b0919cc06740675819c81a1e0d6f067f81af07dac440611ded336080088ca663f8464867f834480d7006ba035e043687dac06127d3d21999b2f0a3b1ecd0f1b07c12fc843e151d526d2536b90ed00eaf477f212f89a288d3a60684d28a6cf936ac14761d5a1e0c84be26d192b2096008ce60339135e50d5d355d247e9c1037c10b0b8181040044972235c08d807524761ae37c097d34229a20858226bda3b7c9b200f8703f74d8a860b0305c1d7c87864280919e491fc3add0a024d801e0d092e42a02296c0a5c093b465322dc9b3e448fd086c3ae5183307de9bc88400981acd6488280dfa8200224b99ad209224248223fc08fc08174471024ed1a1e8ce606c10192119248638436f0d0e46778361c0c90cc4219250edf26b081fba6aac3058182e0ebe43c323109097c0d764673019c8146d34ba37c09414960144919a7f067246772339819de0d4606bb035a985743c8916161e4a75ca4d414673019f81aec3ed6462321a29725a0c23270d0d0f03624b04875ba3c19097c4d2f458583e1c96008ce603390343c0d6406c4269706f80221c4b140fbd0f879a3b06bc46bda33ac19de0d0b06814d1f869d21a791a7c8ce60675819d80ce40d0b0340012419a1c248a96008ce603390343c0d881be0258207e487c12fb3c3e1424b90a4475627dc4dbf61b2c1c3a95d00f879a150400446521191083064a21dbf341a0b08fa66146c4b4c123d4ca9429e029e814f60a360753a3c3c0f0c0f02266d893ed99ce0f0342c211b193afa3f8c077d2298c140c09b615602217876a6845604fda18580c44a844147a0b0690244281c99c68d9b06cd4c8e837f038dc22e485d2464bafb7d235e8cd641974c810781a16108d8c9d7d1c4f8fe307fac8efa46cd8396898f2bf3208530281810bc0f07464b2192976a6af11422b018581df68ba7462f817990bfc063a04fda6fd515040b7e42bd040044972161076b892171ce20e37038f288ca4497842bc094c2b7c42120205d08b4b24519cf07ee264123058182e0fb3075f21e190a0204be264613274992e3f0e0b080c42435e2812119d6160340cf4c8d2529a19b88c4238c647a72366c140c4a581f713ee6a5754c6c842f048fd086c067247e1a339881800d7607e7a2c1c621531ac783473ec7dc531e61066f036160e3d941f8a870a034defb5a95d44c7146cd8fd0062f88f0345030485c77d4ff58966407825e0b83c0d140f2c0a9886885e2633a1406567c3acc0cdc4c5d44ff048697fc606ec071f01d590a50faea8ea8126c03ad303001d6ccc5046cd8382c1c7c4c4b5c77b2978157415d2718c4b3203ae219b883bb03aa1b3406ec0705838f8739c0414652f118284e7cc0d6620c18e10dfc100196664bcb4200820a897ec0eb30337118848ea8460125a603aad0eb8b8c646cd836681bec0414660da4aa51a1e8d1243452339819d60cef06bb01af81b040d6706c7032490c90a19c06532331c8c3c18b21244849043ab2238811f44c044687a34490d148ce60675833bc1aec06be06c10359c1b1c0c92432428670194c93204663c61e84972f12812768eba44af811f81d5c8a6304df028bd0c7c39140d900e5e44a3c12fa5f8c24b912768896022d04628200224b90cdc462125a60248909208418047112f4519cc0d0f0359024ed09640462467f233fd0d008d02433a033ac0cec0cef069b01b081a7c0d7b064921921456aa19c149f092e433f011890964045a5923093b820032f111d6684be25df819b88c432ebe972684be25df819b897632ec2080086b246b3a35a98b948ce60675833bc0cfc06840689033b80920cbac102f09e33379040063aa0205d96992ea6125c88fb2595093b84912124111f608ff25a212e7d19cc067e068192ca8475c24b91a1e0d37049da253896548cff4340233ac0cec06c2069f20f18200219b88c4247540755a205d10844b4c25bfa4aa51a1e8d1243452339819d60cef06bb036081ace0d8e43470922424821d5908e008fa0240023ec11fe0eba47572864814c6041444972e450133409b625afa1ac91ace8ce60675836081a240c924324224ed18a60c6a0471828bd339c1d72174ecb4403ae2e3191b3606ec06fb038f809cc8a2f652f017e818d4075a5166219218c400bce0b110bba83422343943ba0ce606778361c1924a1d443734b4046872877419df187e125c892242482238c11f6093b4687a33981b041695032422ee917d44a9a96623ade7fac6fe2097d2c960800892e42130205d10643ec908c5040044972129811c4192808c50a0703e912c7d242e4aea258107dea57512c0839504b004673019c81a1e06c40df012c109624a54e5c6e3c5e85d3a3d691f76b89f1feb242981b360e5a03252325918be05e642ff0265a5464fb59738c70a27dc439ca7dcd04004497219f80d0808ca423222489092084a6020c010900964441a0d088d0b4673033ac1a1e0cff7dad0ba7454d8153815c63e7e1b3e9d2a39d50ba744c581318131c098f076303c6c0f340f3a040d8207c178c0eaa43be21404097c49c8256012b39959e4ad04e9622818242e3c4e140d170e0cdd2b220cdc4ac7256412b188b86ca9c1e2d4754247f4ac11e2d1c214e9621bb115a440428fbf0a524763085e254832a2c8b86866e050303c5995388a82052982948235e8d9b0376037d80e240e57027322b7895520f2b4eaa8931878bc325d3640094742e3017490e348d9606f30397813ec8cb244b708cb42d252a551bdc98c246cb0299c14c605345ed30a164df1a314c08e040d219250f22422231f7d8084369a3a44139a18241d227e930460252383c9c174eca7c454d8153872f60f9f450502218d95411080a086caa94b48a8b03ef22c3c110c0ba755e9a366c1b3406ec0705838f894bc05744573b29a9107e05f27e334a6504e72216c20a4788d18e4e1b6174eca5e02ba22b9d139c8aba05ff05e697ee8ba785bd1b15a5250f82a5250fc3a52507de82de45be86cd2366c7dbe91af429a20d1860b0305c0ca40fe343c3219ba2cd4e3191b360d9a72030b0f050502219f7442b480fdd28a6161cff5a161c3f2a82ad040046c1233981a3e069807b3228ec132c052825188403842f68a6307bd273bd1444842613650e5e4398236581b360dd606cd038f8225efaea1fb5288e14dc0a33028d027ad346426ce93f25df245fa4a9a73782ada54502b5aa075283b85d3a30dc15268dfa437f237f91b2c0d9b06cf01b281be60e3b0391040f1351cb85f44cd8e18c091011e418270d9b06cd01bb01c7d27fe1b3c398a1304097f128f08b7027d0484420a413a17b2c274a1b349d7b46cd8127905ac261893e68582058701d1a36bcf609f59527c6309c298cdeb415d8933e851803b801f124ee42e9d0d948d9746cfa36580d9806d006eb037b80df40e3f24ee8179913763d9509d14872174f0fdb07ef126f90a900ce3066f833880fa40c9764e3032c90e608d9b06cd1272d089008928c1b49c74441844bd146c1df290f121fe1d2c0f2e051b028cc1e1488830d3ea16b8d80c3f5c8922848c24d4220881046044804490224c141408830469236bd0db08db246cb01b301b36073e471d837880dd8f88a19060a3303e90220c1e4e38d14441a2c5a021104d821511d083a303a380ee12646147c0883124f0ba764c98179909b809f65fc7a2a0df3d418500998277e911e89fe04ff829f80fa40ba764bfa262c098c0f1b03c703cb80bc00bc60789b260110bd21ae90768c02174e8c9747eb9259118340c1b0307030780cb005de07a7a468c78ce8d9b06cd0380c225e046a436c21b301bc40e1304efa160115fe899702de0abe864bb24609286c95745238292c225e88a60365236580de004ee44cb0f568897a220c087c06ca46cd236581b360daf06e501c001c24071a06e301c200e60494408070e7b81e7f20161f352016928245ad92770c9745238149014960caa247307a0a3231168c9016100e22d882e9d192e88a60235320751b5e86d846d9236580d980d9b06e1837380ddc0e0f071d836881b6c0dcb06f10384c0dd80aeb2457b23140b7c0b7e02de0e34809d523d610bc0c8307ef02e9d192ec8a3247601e80114c464622d19202c903a846a46d7a1b611b648d9603660366c1b8606ee0707838ec1b960de2070981bb009d40aeb2457a16f816fc05bc1c69032c9128e8a6a2476af5f1132e122405439a2c91bac8b1864bb2371148e05240525832a8114c046a46d7a1b611b2c06cc0365037980e4c0de291232349232308c6c46008d9b06cd0368c1b6e06ec071f0852d82ac8daf436c236580d980dc306e70383c1b960de2070982bac192e88a62457a16f816fc05bc1c69032c9128e8534022e012e99162921544cb82a1c09240a3b04f1223d8ee1519403bd62d9a192e8afe45d1a160118540cb245c70251d0a54095e441f0164a3d242a1815140cdf0453011a9192e8daf436c236580d9806ca06f301c981cbc0de208072292c0f40bd805ebe20ff87eb83e1c90b0866c05470152019c60cdf0671121d510bc07c4243c122010fa521fe1fb721a21cbc8e634d04a36580da00daf037245b4879b3fac877703bcc80743b7e439c23bc4af41f124384266c4236274a0fa4486c479b121adfd6521a9110720161fb6486407ef100e8495abbd8085813821cbc8e63518d8682582b08d960368075cc1b5e06de03720f7687835206d10bc481f2425a3b480f1c07c00505019b88ea8126c077fa28fa400d21110fb40fba23028478c141411b008d50fdb05d3b20cd131604c6079d81780178c3fd646cd81bb00e440c37050507085139c8a3f18270fde1f950ff59713e0d9b0376028288b78c156240ea2df8114411e3020a2234d10ac460f0337054688fee3c1a8d211df60a5413ba08d49a0e8b790c8303371200c0f88481503e94812a34803c3814151f761e4e0a0a24029202c174c85bc076fc806838d21c711b2c0d9e06d9c641a2d80f06821f010ea2c6c12300f891ff678f88dfa437f2f9d86ff43f6c141447e103e911f9411060ba7461b841a11b360d9a06df81bb00e4447e445df02f0c18260a3e205fa13a113a484964216396a879dc313a2de228f816fcddda8fba07468b810e7623100792879383f781e0c87d2020022e9d0b6405b002d701fa911060a3e23aa03f591dbe0746235e236091b0c8ce6033b01ac81a9447b0441502288102e846a4561036bd0db08db242b6236580d980d9b05530383c1c760e13037602ee915d60be7090805e6a3d211e69172405be1044a36bd47168d9605410370c46ea1deb128f04520235236bd0db08d9603660383c1c040e130575c788a3cc316891bac234d8cc20daf436c236c91b2c06cc06cd81b281b860db606df81051128e847c0243092785d3a2df808a44608365f0d8246c3233980cec06b20691918385dd421780e8c0c83234d019b88eec0fdb8ebd040044972235c08d808db049983b0d0b6005ae077121dc98eb28d8246c1a33980ce80d5a06b101ac80d5838b91c5ea2ee915a668ba1e4e0fde03e901f100ee11d56192486485c3b23159bdcc3f5e3a9d1b4a39fc28288db08576133681fa91e0c85ae07eb283e86dc64712238a83d1d82b0234911802366c1b7e473d4eb3233b9297c7276125cc6bc451f036091b0686c2561b233980ce80ceb02b502b581a3e0d5a06b101ac80d6c06c4035601a7817748c6f238ca193019660c5611c721498457c0b3b447d08ad4124e893b4238016e059141001194ca2fd2362c6c28eb491aed2a631af208008bce23690315c154c1d66064931be91b048d834673019d019f40d1f0693034a80d880d92068f035bc8dac86100bec220b84c9c2e9d18ae0aa6078323d1d82b00c925180228f81b068d9b033a036680dd80e3e06b58852d0bcc8daf436c31b1d09b80d9603660132009d08dc3070781cd01c26290445758307c114ce78646ae3eab0fc90ca6452f81860862018820ce48cee4673033bc1aec0d8206b5019211924a19c05e793aa851f1222a3090782829702fc9108c1362192ea2fd06532c1610b840cc647011e23360146a046c121b093c588ce606758347c1a4c0d2a035901b101b24069e035e02ee921d60620635422968d80424b92a9c965444f5a68c812c404d6230e854083242324918ac1b01431c031b901ec3bf97d3885b002d7033980cdc0f8a43e321ac845a6e1da09180f878d1905d40ae01235879303f6a33c419b871121a3046bb235dd0d788ce6033a033ac0ce40d7f06bf0342c0d84126c0324268886494fab862141d180fdd198e0800892e43370caf5296e0d8246c3a58d919cc0cef03390343c1a1c12a902482f1281fdc8b57227b0fe68641918ec3ef4234d1b5e8db346cb036781b860dce0717839781bfc071c05d1b1948128eb5a235210973025c1b0f864ba1b281b860dce072f08dd408288947465921228883c38990e288d9606cd836c811a6846a4451011491bac34393aa2e1da8c4e8863043503b7c1f460400440ba19c919d48cee4673033ac19de0d8206c5835a837c01da30a5f11704649518801dbe0fa30337114580cdd0d6e13c668060aed16fe1b0e48b6179e1882125c8c3b065d0274c13dc8ca65046225a8199c8bef1367431f0fc90b067d5709b605318a2b851fac3384d509c382a4040397a6a234a10b62b9e34023d4a157c8bdf0b01460346090452230f1a010f450e13487c0ba68239058d88b95173e0b780b5e0559816512ad845ca192e888622f408c0119648d9b02df0366842968daf436c236580d980e0f070982298185477920a680ba7444308c011b360d9a071f01051429688b704db836bd0db08d960366037981bc409fb46198dbf5114c05e64543818500998278a19248c57062b02ee945fa58960d648d674673033ac0d080d122c470e0b81fb0f1343371a0189df8bba83f222c19f65cfca8225e0ba64abc21c690e388d9606cf0370c1b6608d34235222d8981c28fdce8514583f541cc11b36f066174e8c974627031481ea4a30047b3a366c147606f85b950e5e46cb130584979c808339233a919cc0ceb03420344a15b41001125c86205c44835d90d788ce60675819c81a1e0d0b0491313d82484325d1906431c2249216308aea8b6705b581e581e5c0fab07f901fe8225ec31f036521f991b2c07000709022980b008afe430a0abe85d3a325d8ac085e403050306818360c1e074d83bb81e660fb207ff03c39225ec31f051b114591b3489ff06cdbc82a24883e8c1e4c040062a5a3a7c1de432bd4787a36091b0e96364673033bc08e408e303390343c1a1c10b2628088178783314788a848c17074d01dd81f9e8b061cb33caa864bb0c7c0edc079207e983a2c8a2c912f44ff81b291b3486ce47a3236581b360d9e07ada8d640de00dee06fd037180e6006f6051d82658201c0a9345338298c0a6809474507032c91146316f142d0576228a044bd1b348d9b039810da0201d139e0800c50f125d0ba744c5826381cec0ec689e945000649236091b0e96364673033bc08e408e303390343c1a1c0817449da4aa4dfcc1001125c8c56062b88bf4267a94be0b12a4a982948847204719421845303c59877e8a3b02940314c09dc8c9246f1a58d91b360470037c1be3864ba1b291b34bf2a46cb0366c0e000e12071301c680e640dc6038401cc016ccc49c42db02df80b7c094746592257c198c0fda2259214f80a7444bf0649263311b048d87461f0339819de074603390343c1a1c231e78bd092e462b0315c194c86c446c72339819de06840c4781a28463c0746127744a206492192118ac0c57065328bf40e8c0edf036224cf519cc0bee0b12a3518163615b2125c8d82467301d181dbe0d0f71030c9745d1a171817160aeb04a3a32c9365e8a5709208abea248228d8783511c9176e05dc062383a7c1de40f3a03fd03ff81fccb2bd4787a44bd1b048d874b1b2366919cc0cef06cd819c81a1e0d0e039804aa40920900e1e250e31916ae3fba0800892e464ba3c9888768a96054b815301d06076a078f83eac1f640fb70202017581f4c878042b6244bd1a8c8d4746a521b291b348ce6033a019d81b2c0d9b068781a080d500d7e0343036180e340dc6039804aa412448c924807023ad0c5884a402530253c1966065a04a3a32c915ec0b8e108107d0878322e9d192ec4292202a17900c140c1a030701fc9225ec31f036521fa11b2c05bc07090468c2c04325d16ce05b403a503b9c1e5c0ff2025001fc10f60912f618f828ec0d948d9746cb01b300e340dba037d0174117468b57054301fd1122c4338881b3c4a092106484f1190cbd18d407ba44ff828bd136c3d2e1fb4431f21a6310000e8d0fb20800892e446b811b01d8c0ef307712e379225e868446872fca919cc0cef05ab8361c0ee48c924324218d91ac50d7d13fe053e21b410ea019248648462990ed0877e112f4365236690d9cbf2a46cb0366c1b3c0daf06e501c001c24070e038d037180e100e1b21e0216f086ec8b57031b031bc162e21b9467301a101a8c049044912166808e0056c42a805969cf707a485d3a262c131c098f078b228ec5b948528045301be178c613ba174e8a86054502a38201c98c203982366c1b34112f44c78b72878b436091b0e96364673033bc08e006720687834380920bc4a21c922a1815140a8e0807263080e608d9b06cd044bd37c63c5a8700079407af21e91225e8a3b04cb014a00d948d9a50bda36581b360a6706e5037180e603053128f0ba761bb044bd131e0f164795a28ec592e8b57202106f88365236697e548d9606cd82d5c1b5e0dca0380038480e340dc603840e7b87a542e9d192e8bcb0627031481ece912f451d86be16e543f7886b80f27225f3f2a61ac90cbe1a7436091b0e96364673033bc0ce40d0f068704aa40920bc4a03f522d5c7eb43f290edc079207e983a2c1eb6912f451d81b291b348d9606cd837e80e60100e1c6322d5c1f96c3262197a36091b0e96364673033bc0ce40d0f06870f128a4cc32490c908636063788630267a92a909dfa278ccb3427fc0a7c0f4651ac8755415268a631edf0576058301d19f55c2d280b542360478701e201e14077c731108861f0708861e454307174f076e45830eda84972274c0c24a2f050a7a68c80ba8131844b522ea82631a4ea060108fcdfc508f9f78503a91b048d8660ee833980cec067206a503b7c2ef8915a183301f796fd43ade0800892e61292217884f442da42360236c101634a91b80a1dc91b048d865b718ae7819cc06760311235081ab406b203620352816749c9605f58ac6a15390aac81d4bf1506c121b091b0c8d8760ee8339819d60676067781ac80d780d4a068701889188ca58d215ab0ae508840edb074503e7c1e440fbb47c181f800fc40fc71f95399b844303efd1e0692a971054282075303b081d660eaa03ac03aec1d7e075a5f958eb69a5fa2d2c70d284421d7542a45a5fa221dc34c24b981d4c0e91f8a836091b0686c246c3278b083ba1a6f0673019d019d606760339033e80d4006ac0358033fc0d3c06bc06a50119111948c465bf5101ad125e04b40ea1a1501197472161d268e6e45a587bc87e2a0e8a606e0221c739c25d8130c0a9202610e1b081d4bf1506c121b091b0c8d874673033ac0cec0cef035901af01a940d0e031123119463c258d20fc1094c84bc8e6e60738e73a1022366c1b344257075983aa87dc41d6a81ce0f0203be0fb88781d094077343a380ee1093a1d4cc0dc0ec542394f16103b481d4b4bf45a58e1a51e560faa03fb01fd01fde0f8e02610281e0ef4282a0ef42a38201c9b034495a8e0872f41f481e4e4227454783b7c0a0842296117a2d2c140c3d2a81d4bf1520ee8738934de40ec815934bf02814189a0faa25d8130c0a9202a30130870d840ea5f8a836090d848d8646c3a339819d606760677819c80d6406bc06a5034380c448c46518f107e084088d9b2103907f8834cc19583170fef4761303703c44325d1b8c0e37085aa2d9c0b682e7e83f6c0e720fd0eba87873ee6a06e03afdf7343e390eb0c0dc1dff07c407ef105e883ce8ee7075da1fd116963ee54f790fc547b2807e0606e407aa0c2906fc8394c1e143b730775b80d075516a63869451f405086c121b0919cc0ceb035901b100d783a950c4540ea5f8a81b0919d606bc06232f6501d6c8fcb606e102f43c14d2fc81d486c2467581af0188cbd94075b21db81f969e581f7705761feb2fca880c60d9b06df90300697e40ea46c121b091b0c8ce60675819d80ce406b2035e035280c448c46430b106251dbe41a407dfac19c75d506548316c127454302a28151c0ce2066f840391cbe8e63436601b401bce06e4832540dc03ad249b0e19c12591256aef610560b07d0828882a3d630f034f790ea783d123b281d569ef21e950eee075fa1fd916963ee55f8a87bc881b807e247872f652036d05e01fb705ba192e8b6702da03d2d0ba0871a438e236581b3c06ca431b107346cd836681c1641481a5f903a91b0486c246c32339819d60676033901ac80d780d4a062330560201c41571eca4152918d8f4787a3b03e14614214b6036237a87dda1db81e8c8fcb4e19a8c6c24d8100e03c1228f9ce7d04fc8288100e209187e4872f2e6941b2c0f4646d7abd2a09e24039734a3d1e826a0c4646110308c5ee48b532097b869835e2db8c19d606c2207681e117ddc851e2095adb8c7afc311918440c231c8e0fd6851f3eee85d3a15d171562b9e0aec4120476940f5a08890475148503d68232411a6020c0ac83ac40f5a07aa2828192e8a47029203bfd147c119a7dc93fa8208721f11f95503d5148440fd07c5a2d4c81dabf150f1604aa40f40bf216076028181c76875846cb036bd0a5c16f0174c871a46cb038edf924852d4394a39323c70a0707edc0ce888c84828222f03ba08a408a2203d123f80370b5381d50b5320738324918ac0c575ee50d8243613034919cc0ceb02390238c0ce40cff0ea1848fc2324ae780c908d8246c3b034919cc0cef0339034387894e1961b0496364673019c891fc325d81868b6702da103187f5085d045473ff28549015187fe42e7e818085461fda90b5a0390ba78261028f8495c1f981fa607e807a322818147c3f477ddd078e079703cd81e76079243be23c4d7fac8a3e0503232f85d3a325d80f48a4702920292c1f2e07ce07c323bfd0f408a3e05030fb991b360de3037a10204125684966046a1b291b3e8d960368037580e080e3f1962017990c10e3ca81060f8e604383e2d11e43fd5571136e30311218584159020a12241d7f082906de4370236581b3c06ca071d81c19f90d01dd1fec40561e150ba7603683c380f1007825feb2ff151b36060603041a1b87ef405685bf0ba68497224ed72188896147ba17a0557c17490970765a1a1e86884689233980ce80ceb06b7035d81b040d7306b381889808e311a1fb6404f03f303d19147c0a061fa3b9a8864ba28f87f668b6702da03d2d0ba08a067fe539af030922ee90cb40bea0c8d0d9b7fad09e3201aa18280e9c0eef03cd03e581f660ff203ff03f3d1616ff6a7f5c3fb20d379006d10bc3066074702e9d192ec01f201422f281957004e174ec020454d815380f8007d603ed0fef07d143f6e009c20980ef00ede4585c013849721191216208af049dafde8215e23203117085e1ffe2104808dc08de04a103bd80ec48494451f0281c0dbc8dbe4370236580d980d9e0377038ec1bc40dda02750f88876743f78192ebff145b3816d01e5c0f0a42e8228f8140e3ee71c6f3fea43c701e490ef8bfd6451f0281d197cff6c0f048f86051f0fd1c140e3ee646cd81bf81c640e3708d7afb7d0ba48b8b78a907c41f950ff591b360e0b7f1b07307f6d0ba7438221c191c1c8d9606cf01b400d940e3b03700376c0828892b42160bf7427446bfc6cfcfce17e54100e472f21cc11b2c0d9b0382038f9f8f42b8d0e088e0b46cb0366c1cbc100e7e0f0dc35fa18dc69f953f99833f2482919cc06b246410d125fca1117864ba1e381e5c0f3b5b0b0c9745b3816d01e5c0ff307fb01f9917448b0b038d238dd1b2c0d9b0365038edfcacfd1c7e0eb89f06cd8382df90c49251904239825541001102e9cf1087104fc42a104fe871f3f2186f32379d1b2c06cc038d01b881cbee67e7322b17a1c948ebcc63dc0d9b0495a12590e2c0e32071bac068200224b91ace8d6a4675833bc1a240cee049da42bc40bc3ffc7ec28987078d03cbd1e66079c0791a3bdd180e0790458582d8c110e0a3e7ea53f51119023ffc1e3e0f7f07d723ec81f6e07d043c02301c147c0f9e45858221c7e8efce21ffe23205fa58fae86cd01c5041ae2d9a0f008c077dc70a0709cd0a8e02a4040391cbc873046cb0366c0e08fb921c16e2860b780ab305d3215d1365038de171605c673330b0b1c4f8fc1d7e540d9b0705bf1e82de0e5d1d4fc16f015662c9e192e8670066f0cb29f7123669303a8d9b06e301cc071a445ca15661dc05723051e724b0ba75f710bf74174e85744573a1568156c38cd0bcd05744573a2add961c343d42da8ce641b7045a4279013d013ce821a146c05aa2b1b38a34585836691b36fc1e1b8ce7be1b8c0e3703980e6788b94fbc01f3cbef15cc8aebcc62f4392906cd824ad092c8db2038b038dc57de32494243010a8582a251e180efbba161e39546e1939a8739f0a360603b82f864ba38dc0e6081ce20e68d9b0705bee490300c469ce7210785b18f9e843d0220820a414a84a3ce5548d7c130839f6e2fa0e348e3746cb0366c1b860dbf7aa304004497211911194889702261d3f85878eb787ff81e300f7c3eab0f910fa307933eaf8259045a86e1a37190dc88d9606cd81b400e580e3e0731ba9f84972360d2c6c867404a7133e85d3a2658244409d244e5a1799136c0bda726b0ba75f088f9b820a4faacbbe452c86bb41b780dc8f54613840f877d350d4643522352919cc0ceb033b01ac80d780d8605dd25070311430c862146fd88074346c1a748b121dbefa5e0a02043671c53c171ebd221780f880a07075ba26180ee0066e1f46228f9ecdcf9011fbc3e77422402248119e8db246cd836fc7b320e7342d80125911e61cfa7cf205e6426e013f117e613a2099834d113bf0fd77cdf0d9606cd836780d940dbf06d988e5424b4f9a5ecdc26dc116e393e427422fcc4fdc12300b600fdb7cc109ff1efaa3d3d11e43c6748ee049685d3af90d19c60ce208072f6e07a3a8e5e472fa1cc11cc689e306cb01b301b3606d0036f0374c0dc804964495a23bc72368947420802efc0bc4090e0270394b83e90f3b51e4ef68a7b36848c03e93e25866f840391cbc8e5f43982398d1b2c06cc06cd81b401b5e06de071183958729686e40495a26d8121e0c7f04a3a2d0d11460b9708d50c831d8283a39f10c14a10a6cf6e01fae3e0f07f381fc87bdebdd4454503388201c8e5e46cb037580de00e471ec10265c08a0278a08008ba7464ba30dc15440ad744238f64910540fde1ef7a306818360c1e02ef02f087bea2b58454501ec9132c09de46f121b301bae0e43260509ff07a7af19d1b360d9a1ec7b94b9eea240391cbc87304731a36581b3606d006d781b680dbc0d9a0372010517bb485ce024b224ad5d4a042a160a847c82352234d116c042a04a3a2558493cad61739e89ff029e016b874e407ea420022a8815ae88471ec9220b87b343dba42b002ee90d648d674673033ac1b040d4e0f1182ba876a46c021e94a0ec1ebf0ba744c581318131c0f2e079b03cec0bc00bc61ca5a366c1b8c06f403980403856b089ff1ca983c4d128e8a67022e09f68671816c87322b17a1c948c7b878f0efca7b323c1a1844f64e24d8bae5429e3d8e9cac0ba782fd0a2b86113771862b97d88200221bd39e2205e136e105224d8886a0339233a976388ce6067582a8c19ee0d4f06a702ba9df7c30dc69a230ae186e09f644fd2137030d4265c08a013ba787889fe04ff814f814fc0a6f029e0f1087a028a8605470337c19c60ce203e20325d787e3d50075303afc1d840ebb073703acc1d540ea746592e9c81cbc87304731a2b6d1b2c0d9b036802a880dbc0d9a037201d7141ae05b073550c975ea2211b811bc094303bc03bd80ec48cb24441839795702249e7a803a72056da2a883f543f5c1e0c85b004418f4d108900892074f03a8c119e900e4ce78daf85d3a325d1fbc3d1d45e38179018340c1b060f0177817840f4f4fb8af19d14360d9b06cd036ec1b7e23b01ca5a24ad213abc32174e900e472f21cc11cc68d9606cd81b401b5e06de06eb01c380e5006e4024b2708411de391b44798251d15360a9f05df83d0d08b80c670469a2e6c593cf3f9147c3c3f1e0d3cd21e762f0fde7c41bb00e440c1309cd0f0642d801f101d6e888307eb81dc01d1c0fdb03e903f781e4ee73e787e3cd45e69810011dc607f003a403f9c0f280fa707c581fc80eb8ba72044182b6d15b4b9cf4551815480b5c3b1c040ba2b087efc3c1d74e4efce799a85b205af81fa979543c1a0ee03c78074703f78795807d21e5883aad1d7e075807550ef9d62f8b17a18f70e4a415d48d9b0353235390e2c0e370673033ac1a8c0cea1d280ed9c753c3f6c795a878e18bd3c7c8793bb2783e903c9de50c2a8815b68d4646a5233980cec0672068781a19e2f4f2501d568ebf03ac0ef9d15d486a646a72339819d60d4606750e941e0c42e9d192e912f4365236691b3e8d9606cd81b401bf4072c0398038fc78f83c81460d0306c183c3c671e9f10a61e2601929192cbc791e8f0c97452381490549ce655e2ec325d16ce05b4074b03cb80fac0ff307fb03aed1744871a471ba36581b3606ca0897b17c907f88cf86f18e5210a5408a309e10d9b1bc7092b424b2afbdccb426d9c814f114248437180dfc07160719038dc78a4bc5404a3a299d21a412780a54e07a192eb93745d12329c0a68397d17070d9a4dfb3b628200224b909004f2e1c2e0b12718d040044972f0f849141308130c0ea75d393bea847187260a10c100175ca3c2c4df021b111b168ce60675835181ace0adb456d22a8c0aa40bba4561881782002ea7415b68ada455102a8c0aa40817456182ee9490a06b24673035d80d7c0d820623218891846a1861b3444be77fe3a9e080085011d728440c78183a9d1dae22b6d15b4855204258817853f86f810d888d8e4673033bc0cfc0d4603450232915b4844c044b91459cc8a366c1b8c06fe038b038dc0e603b6758f72ed8810bc075c45510adb86cd81c581c6eed9e125c8c22083da44b512a4226a15b6ba504551bb1c849723ffc77420ea75de382b6d15b4ba504551819c919ce8cea46772736519cc06740675833bc1aec0d6306c98362c1ad40bba42b002fac17dc0c3f461183299199c89670b8904004497235191a8e8d4a4673019d00cec0672068781aa00d60068602482248908e03baa040ba23fc11f60eae449da298c11c6075643ae218c0132c05283187040047ff8154839300418047102bcd15e48c2316ed040045d3a12300b64399146cd837180dfc0716071b81cc076ce86ca46cfaed881b2c06d003ae237580e580e3f05510429815b6864a464b235191a8e8c6a11930314c732a0ce6033a03ab91d748672034c01ac80d500d6b1db68205d76e20bba45f38179918be1d5a08008c220896a20c85ebc241c0a2489a204d78139972862eea41ae3af31a6b024ad57dee33e0d948d9f46cb01b400e580e3f753f3b534d37a343d1a248ce60675835181aec0d67615d39c408c904600587019b875ec915a476f81dc0760a21991d9ea14f075ca3b3f5d6d228c824d807b843d72ea3056dcabdd146cebee0800892e5d990ec99764a8c220551819c915b68ce60415bafa9d95aec48764e89ff088b844642552e9421e0c88831d6ca27fc74863d1e76383b2244418ec487834ab0113fe053e07a3ae940748c3c1a0ce48cea46772339819d60cef06bb036081b160d6a75fb0400449722178754a8adb429f020cc74a086724673033dc0d08151c11350d46435223529753a8ce60675819d80a78e9b21774ba560c9108831e0d0cf706a78226912a415e222b4baf203b83ade82d93145828c03b7c75d8853e051f0e9d07834ea7475ca0a3e07832eaa524d838d36ee329024611833a93a12a8f44675830b9560ce9e0753a3aca076f83c1911062ac042d90e6457252317a18a28c7b869ac092b46cd8251d0e2c0e37024339f0876f8ea945580bab316130eaed16be0b5b03f523f5915441c7f456ba49b10ac074267252317a18be2c7b81b3606e8037a01cc1d58428c80f5cba920f713aa946118e7ec1e8eb504488c8e58dd284311952040d764b13ba50842f02b6d15440aa3051b0ddc547342d7c214ce6621a8c86a454222339819d606b2036201af0188c8c220611a5869d4602b6d10bc086a04318622d4f442a880aa407ea45af818c074fe912f43652367d1b2c06d00396038fc859ce9e41facba7b4868a9e88200249b1a67431e95bd427fc0a7c053c1d24a3b7c74cc8d4643522352919cc0ceb033b01ac80d8806bc06c30192174ace91674a086724675233b919cc0ceb06778353c1aec0d8206c5835a80c90ba53455182ee917d40c6b15618c3f856da2b5d17dce7fe0800926c056da2b69154605520aaf081787a3a3c19110620ec0f5d38f7177534d670b53a2b56130e82c08b80a670467ae8e11b3606ec071f0e801d0841ba00de806fe03980e7ed152686ca46cfa13b01b2c06d006eb038fd1d54b0987416094742950228c119e88b71d082366c0dcc0dde06f181bf81c9407301caeac0d1152686ca58f72265c61f630ea06cb02d7c0b6406da3b1b0d9a0376038f80828899747550ba746e1a37191b2c0d9b06eb038f8214c23aa427421330f59c429900f449b115a60cee59258af39ceba14d01526852a04a3a1170486804ba4467ae4e413ae48aa57de10525efc251e114c08d2422e02bac128e852a05bf02579174c8580457f218500b242afa174e8c9742c022bfd0b7c38d205ed832c90bcc853423a70c974659285dd14ac0a671cae894790420947961320899a6b383a85d3ae3bd0c1005f20ae90d9b08d7a1278730ee55618463919194d067e467fa340938508ce60675833bc0d64713a736c2844031122b690d788bee360b29bb05f59a1a851b0e6bc17748bea0617399d82ea02f3c18648cc70c8d39a81ce5391b092d0520716f34d66dfd0d9b06cd399b839828c6d1b36087e043b156a8228041485d32e3482e9432990cb4191a10e6087b08293955128f064a5cc78c968477b8cf85d3a325d18ec063c70e70d9a106bb17c85d3a325d18bc0c5b02f3218e865941201c3348648897c74f871428d9b037f038c81c6e117242e9212b81716e07a0a542a4e5586310e1d668b0f1f3f39730549a325d14ae04ae33f71121174d0c9746fd237fd1b2c06d0072f038e819648b7f174d041e0829386309d107b845318f47829f04aa5381a188a0a7c12a946892e4b519d60d67385f08a3181a2233d132e83fe0dd8e476136e04dc70c11d341d6520d4192f2393360709ff028083c4d38428eaa42950228c606e1bb2186e06ec03911b7686e301bd0128e8a67022e09fa8611013205ebc1b301bdeb72a674a403a174e86ec071f08bac4e5c23fc4d94b09808a0233e71fe8a6742ef0deb037c0283850b4270d476e840044e1a68b5c454343d72248ce6061120d586e1a37191b2c0d9b723f2ea5092d040044972240c0964d34e1416e4161bac072c071f313c85a5af7291d8023bc4a3c340939fe8cef0617035ec3114281814143aae1a1e8d124673033ac1aec0d674773040044652231d1086116a20a22a4e097c246e432410520a5c288a1b360d9a41af0a6314550dbf0705b8ca864ba37181c6e073004a3a6a805d142889436aadce0c908c9245e7886e5198e30fe0ab415d20b288b3e12550ba746cd01bb01c160e3e02f3276b50c0c0ae7456582ff80828883f139f0ec35c6f2e37114f6e29e091c8a7a123f06844685a1a1919cc0ceb033b01ac80d780d4a615d0a3671993895192f0a0a1a6b377684a3a121820a42b2c20a4570051405c56714604964495a23bdb714325d1b8c0e370398045c90ba48b7a05bdb8939c51b8b787ff82ce9166e866417150c6f02b00b3a8ea6874f8714284964495a366c1b8c0e3708b921749095804b8128f05640565017991574105214fe1be043622556118f410f0088010521c7c0e5a70ff0c97471da38f91b2c0d9b038d037180e60117242e922df80b7c1175128f0fff10300315c70ec97d8462321b0915546856134e205e0ca40e9a03bb068c1381a4aa610ec087e08291bdb394f093b4471963685d3ae1dc57a28c964573a15d117f60be20bcd1cb9174f06484649231bcd50c179918b432ca125c8f82076d01d1049dc479d5c24e1a41e0e85a81fbf0b4b05a9878486390c8e82390817825f048fc24842e9d137609ba164905e685d3a26681336d39a19de0cee247f36fe1c1d21608235e8d9b06cd036fc092c892b5c24a2a0812de384444a3a1610160e11cf1f7738460549a777d0b748df823d21f7a1504096f04a3a370d239e0d9606d7882440eb48b061d6d066e1c0eb80b85d3a31ec19ae8bfa0b490b4e1fad0fc645a70fee87e1a2d387f5c1001152c0a9703df01f601f3c8ad75422235190d488d4a4673033ac0cec06c4035e036190654d688549c1eb911e60496436f236fd1b2c0d9b06e18251d701e85bc0294353e87bba788c7f5cbdf914a6bd220a0210da58410400476f8dfa1176e05dc03120312818960ca3074f83f191fccb2ad0645a36091b068d864673019d00cec06720356035286fd407605bbb03f4915440590456ba2b6d108e0416102f05011786a04f9ba803c986f1a89ff0280014040a7c0a6f029d0de3c1f0e07de5be02ce945394b7761bafa36581b5e06de06eb01bc01c54071a024b224ad6d6e890f04890251d1b8c8d9b06cd0105108f0041c020f01e7914ac100d139734bf1bde0dee96eec3ade1e9ca1441ec737b80fd506362cab07ae5bd7aded142881cf26f5c895f04a3a37191b36822e42883d2a125ca0fa049dadea43c46a7a208008d8246c1a361919cc0674033b0345c19ec0d4a0e3fade6010de84160415812a916de1f920800842205610211815ae9cd30551264e82110211828943d0942883d5e08008f871bb80d2fc606c8a96054b81f601f3c8fa643ea22b5d40c00d4646a52311919cc067603620361819248648432d20ed8587046bd4e829b0348f1ac358611af729bafa36580dbc04964495a243c1224094746e32366c1b340414423c03d5c606c87de45a907ea86e1837386e52251e121e091204a3a370d1b8c8d9606cd81b781b340496420a211e03d5414f014660f2607c3810016e628a96054b82a680fb0080e07cf23e991eae8f6b45a904135208e0ad746cd8a1111b8c06e8030b0251d6e52095f029901f516df01dbc1e85371746cd837180dd009475b948d2fc55ee1f7a174e890f02e3024ad5e0886de46cb01c080e180e22039502c580b448bfb1b8ca215c567c12e92210d51a1b340dbf024b224ad6e1ab4bf44890244c082884781ea72af75f630b0f15e9a6c0d4e828d9b06cd036fc4122a37e06d7a777c8d8c1dc969522b9e0c9107ee6de10ba74376038f8420eb2c445d709b604e5a41c51b3606f4037f027dd13ac2a4e6d8811af46cd836681b6e0dbb06df8380c1c0e0e0b024b224ad6dc4db661696818211e423b0020a2251d10b40dc34571a3658164c8c0a6da2b6cd020a211f1090c094748e7a284d083cdb34174e8414442d34af8206020f83b5a0ae342b42243c12262c0850d29d8682c102c2c161e35a1024b224ad6d6a890f04890251d1b8c8d9b06cd2c7c864ba2e0d0614d9356cf6369b11d30da7442880c975b43a25bc090c2f3757a422a4d19840dfa46fda36580d9806ca036a036d80828a3a9020f09e284870298ca9742a080a50368a1b43a12e0090c367e46cb01b281b860414420f0841d1b3606fe038b038dd5f7c2438136c211a128f094746e1a1b891b2c06cc036d036e808f8840c122f0e2a038d35408611865e84790d99d090c364b420a22c980d948d9746cfa36580d9806d006eb01c101c0c0e3f05d3acb100bcc85686569094746e1a1b891b8c86e446cb01b301b3606d006eb037e80e340dba06f381c601b34106c0731810515e18042a1b28048a0549c325d0a6835a240e735be45413649825c0adc51d8414a014ac35f844790d8b06c80094751d82366d7bf42e9d1b868dc646e3a36581b360d9e038201c380e500d9a070d038f808288b17042d0d3a815cc8b2745ed0c67864ba2e4c164c361104a3a370d0dc48dc64372236580d980d9b036801c101c9c0e5607350366820d80e63020a232c910b435fd05732335d23a61902174e890e024308ec108288d9b03652365d1c9e0e6b10bba36580d980704072b0d7f419ae864045fd8474c57342e9d186e0c3648e982fe857342e9d186e35dd5a93a38a91c5687164717236580d980d9b06cf0370c0ddc07020705036dc1b5406f207258251d09d4047c51d481218083c083e6b8d0ba7461b8d7090970048617bf22e891b36071a471b236681c0e0e0b06cb01b30082886ee06f101c900838041e041f013a813be8c2b45dd817b1a8a4251d1b868d96036d300d91d30d6c815268dfa437f236581b3606ca06e18251d090c2c730829096f04a3a370d0dc48dc746cb01b301b3c0da7038d0391c0e300ddf02750d68869b42e8a57f4325e0dbc8dbe46dfa1b811b2c06cc06cd836780d940dab06e1837380ddc0dea06f981c080e180e22071d81c980e540e5e039a01b501b6c0de206f7838781c5607200392039480dfc0e3706ed01c18128eb57a0793354585d3a325d121e05c605d12d53d6a7c8b7a103e832c95764b55d4f7a0105111e4055c1ab281799133e356345ed09d288e98159057342e9d0bcca5da44cf8276c0c102f9a174e84ea022f2103058a08aca0455831ec0b4485e6459182b990bdc05ec13bf0c97458b0bc116a4e0b8342d122a4d194e056402990c7f858b8d4eda9fc299c48680a935a938ba287d1b53c979ba2de97a443f69a98c325d24348a67121a07bd042ee8a9345d12329c6a5ad49e69ca8526054103e1da95c105111e4d46e0cdc35261a93829597bf4af9464bc325d69fa350006592bdf9198c0b8e02db0d44d3de8041442ae02cad6a2e052818cf0ba745dd82f680ad02b9a0fc88ba75a822308c188c8d7646bba33980ce806c8032f2314c43728b2b45f3b2ed8653292150ba834561e8f0c9743300330c595423cc11e40506020a21218186e0a5610bba83a55efc8b8e045d0215c10ac0b260573228a823a606405ac90ba742ae02b7c156e31bb0bcd0c97579ba2a4d5e9085320533832fc141c04ea1a6c0285c3d74c4053afe22ae6202adca4753049e0252019b9a62c11915078231e174e85ec02f809d28f3f8817824b236f91b7e86cc06cd8372c1c6e20c512bd052a6987058608d5324459218d29c69765df269780fbf45a90fdf85a71da69a5c8d2b07eb423bc16f60496436f236fd1b2c0d9b0717838dc59a0b0ca15ce8ae345ed8abf85a587ea87f5a2d2c7f1c3b8916961dca165e325419d28d071122409131a3f0d20c1526977c464bad22108ec049646df236fd0d980d9b06e5838dc6918b48e45bf832c919a6d1da17448b4268ed0c975a2a2d07819a632ca192eb2a619bc232c916fece6a0dfcb2a446cd811d81b7e125a1c2c8e1746cb0366c0d940dc306df8b02024b4830568d60c9746592cde116fe0476024b236f90d980dcb67df0c974653814d0654c8476024b21b791b7e86e046cb0366c1b3c0dd203860388858648dda0e00a15900adc04e009d10ca64b2ba148864bad0cd194e05341953211d8092c86de46df236fd1b2c06cc06cd836ac0ddc0de20392036c809d4343d56192256c16fcc4061ffe0ff707fd03a5c1dd40f2f03e403eb81f84b3b10f4d0c9747ff832c966f08476024b236f91b7e86e043660366c1b3c0dcb070f039981c2e0dda1a0f03f09675a0b521fc52f7145bf9c0c8495a1b791b7c8dbf4370236580d980d9b06cf01b280da40dab070781c301c44072a06e5838081c260e1e0729039980dfc0e17071b837680e0c0a93429605df15ee2858219f70cfd1192e8ca7066b0b0c9168c8b7b162d0c9746592cde116fe04760453895e85d3a325d186e0c6a0669832c919660b7f05d1217080b3c0b3f19eca11d812bc8454044f820ec16248ae6595da145820a2ce80174eb3b219558caa4655a33bc44ab0cded174e8c3705dd84904654e0c7f45892298c677c89ff18172186022b48c2f065323e8c1e4c92160f488b520f450ba744af2cecd17760c7f453181450085c88cb117d337b174f08ef478909ff090b81d79113ec87a174e8c9746592cde11704095e598a820e8d1643979579c8d96048901b78495c2dfc670c339a0495a36f94616ce6212240b4263f50ba7436f236f90dc0af7146cb01b301b3c0b0b0365038080e0c041445650caec0bcc8abf02fd0ae685d3a23bc092c8dbe437021b301b3c0e1e073303768662a05e642fd017f82744325d65d0092b436f236f91b7e86e046cb01b301b360d9e036501b481b560df70707838881c5e0e5e06e58384c1c3c0e6606d90385c1bb40706020a232c91966335707d181fb99a443ffc182c0c1707fbabdc566468582056902b28187eb25a435e2163019d60d5f16ad0f2605d3a3ffc666087c845bf8bdc566468582056902b2865760b0f05858c9690bcc8eaf43e12163017ce050105ab235792372357e174e8fff19880cc8c1f848b5207f1223bc1704331502f321598171e1692174e8c3705bf8bdc56626095e44778c9690acc085702f32233c248232a71625124106310b2e861b822a811462c4a1ffe0ad205650c9690b48858c047782e0816ac895e46af2357d19cc0ceb036201af0194cb2ee47ff8298c65f207a644ffb2f285d3a8e7565760b0f02f3222f8137e10ba1ffe07a648502160981f4cbb0535c2adc2f342e9d171eb2bb196205e685d3a325d1ffe0912048981051579c06ca46cba366957520cb246cb01b301b3606de06eb01c000e08071a039901bf0092c8a6b4477012b065840fe245a903f09658805e64304027490be00be30cc504dc20f505640bcd0ba248b921680655e8b0b656d06240625064685d3a490415cc8bda02f623019959a49040c102b9a174e85e6455f8181857343d6916a43d7a1fcc8b521f8d0f8a45a90f8287e1a2d487f1c3098e114325d19a6ca8a1bf490790dfd0c97593c024ad0dbc8dbf46cb0366c0d94070c0711036c80dfc0e17071b8105115268534066b02d190b488b16442b82b2865128b7b17450fff061b83fdc1ff40e97077503cbc0f900fae03d323f0913fe121703af2233d11a684520b110fff0489010510d94aba906cb0c9ad0dbc071a02d00125909580ba20fd90c97592d236580dbc0dfa0495a2a4d12240cd6020a2365d0d9caba90366036781c460e1b37ff06ca03860388808288b1604890b47871da38f91c7e8d9606cd81b400dbc0dc606cfac22867783088e4e410515780c5d614b6288a0d10867419f731364bbe2c83d08180476024b21b791b7c8dbf46e1236580d980d9b0368036ac1c5e0e3b072f0372c1ccc0db2037f0385c1c6e072e0549abdc564388c9746538c6290c74053416192afd012b60b7e190ea22fc467c30dc58942e9d192e8cb245bf8257935fc3214190905e6862d044483314b3410c782bf437fd0c9758d08c81d194e318a431d0bd8511dcc51a636eb1d5464bac7f520d8891306cd838c81c6e0730382931e218f422dfd8fbc1051174491200d9531ef44890447c181631bb45d1236781c661722082886ca46cfa36580da00dd603963170864bac57d196488ef072f2ae0424b4325d11dc0496436f236f91b2c06cc06f5039781bde0a0e0659218b850bc325d125686de46dfa37091b2c0d9b036801b280e180e220717839781c6e072e020a232c916fe0ba242e4218f0637a8c93462d8b16831e015985a3c1b381bb40414426f04e885d3a179962aa8e3b438f238f91c7e8b7f06cb01b301b3606d0036f01c680e300dc606cf812595e2424ae0bb40fc350388ebe85d3a2eec63143155462d02dfc63322f201927316a0889019893812073247332399d1b2c06cc06cd8370c0e540dbe177b0c5b024b4325d194e2f25466983348152686fe46ffa366c0da00dbf071d0125909582e8a0dd80e3e62db0dfa437f236581b360e3b62dd06ca46cfa36580da00dd6071fb13c865f09e283760396989e424ad5810320a0e58872e46cb01b400d94072a06e1010511256891202440c8285d3a325d1964b155472f21cc117760d9606cd81ca0ef1c325d19648e5e472fa1cc11b2c06cc06cd81b781cac0d9a08360ae611256ab9c19050496436f21b811b848d9606cf01b401c760dda039702e9d214c2b800325213a10bfc179a1ffe3002024b21b791b7c8dbf4370236580d980d9b06cf01b280ddc0e2f071d839781b960de20392039980dfc0e3706ed02a4d0a583104429e028cc622e0f7658830f6297b8a16081466310f188823de9620c3d9a1e4cc4360f68b1060f55310a47b5ac4187abc3b7c0f5cb105167ca298d0a84c0ad0a6c3c981ffe30fa0fd90ba7464ba30dc09e084ee46611d8a84f984ea97b8a1608618289ff02808c14d60ba306002bb0c31061d4095e58758c39511463abe11461cda192e8b7f0659214d009d4c1da12bc8ba25619211280b840cb3186c0324918a6066245d3a2768184e68b21ffe0d8246c1a1b0919cc0674067581a980d5006b0035e0c318187ea2fd457502bcd0af48aaa16ed0c22030f305887a123ac920383d5e1f4630af43120328c1d3e0ef2064d08d5519248c1f06c1a19d01a6c306d04af2228c0ec08a4f60950f87615b1c4c188d0fda064bac26916fe0cb24663014d019a62ac242ea03b7c5e102f72561b0192141b686c24673033ad832c325d12bc8ba256192112819ac0cb317b9217502b802ac250c1a33981a8406a6183d01f911616057c022a017210cc4841445978314c10840c9246c3219d8158e07de46a50ad78200224b91844305460e10ba7461b82dfc12b6306d4ec504ee862322bcd2df635de192e8b7f04ad832c909e0853409d511034b1b0b0b0fc9300c435901b100d7810fd0e790c9743d42c1683b04325d1e9c8ebe429a0228cdf3c1ac80d880d920a340bba84478aea982782579114608aa1d6d0c9745bf82df8196485341e8d0d8243612339819d60d0f034f069bc2a043ffc13fe050103d3282543af43ffc60720fce458386cfc3af422a80b80257a1b36c0d256b01f7a0a023ade1b640de3037f0233d09dc89f31527062257858605c6bb4325d092c86de46df236fd1b2c06cc06cd81b280da406ee0717839781b9606fe071b813a91526853404f9813e019648b7f166822579114e041445650244821748af859dcb1ec23e4bf710fbc8b0b03f22bfcc0a54300146cd836fc092c88ee0f5d0c97437f01cc019648cc6161922a4d16f60a6603f521ee114662f724611a35185d3a32cc14ae0b7f17b9228cc0f7087ae447704135092c8d9b036f21b810dcc0d9606cf025790d940e3b06ed08b3d0c1067e65f5c094746e1a37190dc88d9606cd81b400dbc0dfa0731812590fbc8b0b03f22bf1d19662f72451981ee1209a1eba192e8cb246630beec1526af5046c121b0919cc0ceb036201af11d5c14d033ac0f4743dc29011146606c255ad233ac185e858e14662cf948268f5a84af81f79161e0b0b075ba1f915ef28a8217bd0be6d1b360d9a06db836fc47602f82424b28200081811f2125c8c974398039ac5efc8cb242db02e4c198c0cd7430b018891aec8d774673019d01a1e06a6036201aa012768aea065321130184615ea1b340dbf020a2b1cc24b4325d1c6e073008ba8ba2852987ae979ba32cc5ee48a3303dc2bcf10a64466a4feead6a192e86de46dfa42b51b2c0d9b066b03979069c30dc1b560de606fb81c9811760a6b430d04fc97aaa366c586484ac05bd812591b7c8dc2436601b401ca4072e46630dbf072983968092caefb1927240417a5a4134142621071edd2f4956480f5a92020f5397a02366c1b7e092b44b7812e015269dd7174506fe071b82a4d12e62e8a1b340dbf0495a8200121c3d4e22fe2f2846cd836fc4760092b44b782a4d1bf68dff436601b401c560e3a05c18ba2864ba1bf80e6085c25730ac1406cd812590958b0ca0e588e5a4397236581b3606d003650370c1c5e0e3706e101259125684ac16041c0a83112a11051e8204848819c998216091783112333937be35da18d40a3e15ed83f6d77d424ad0dbc8d9606e181c301c440947458b017185a3423bc31a4b72d150c0a8a1706aef4824b2b98c495c325d1ffe2c0d1763a16d016d4074a079701fe15b5e2c9503dd2bb8918de07f44489824ad57042d1a1774ab5a4359229e819cc1a7d43d8219f81aec104d4623218891b360c1f06638378c194c8c2303f322658161c0b0b04f123aed0fc0844a088188ca85d3a3ffc5d7684c604c781e61201c8e5f564a81b301e2e86fa14572e6117502338c19be100e472f2397d0e608e6346cb01b301b3606d0036f01be81cac0d9a06f581b90092c892b56042ea39040023b84a3cb2545c30904d5c2d0fff164a83dd95d0c0bba4359233981ec48d760826a31190c448d9b060f8331c1bbc0de306532308c1f9c899604f122779115404ea4823920b85d3a325d1ffe0be70637831ac1fd48ca64489832cc125686de46df236580d9806ca06f5037cc0e180e22071d839781bde05164517a179919648506466782d190b488b16442d818c811e66fee581241b2476413a219062c951727a31bc2ef88cdf080722d8c0b5c0e5f439823dcd0d980d9b037d039581b340deb5c2f0c9747ff82ee956b486b246b3229e819cc0674033f035d80d800c4643112307c198e0ca64639a32cc18460b2f171203f391ec48f765045a26581b360dc603740378c0e6009e2465921128114c08aa066781d79128e88c744870115825d4337c201c8b63072fa1cc10d980d9b037d039581b340deb170b8822c7a9cb8440a0c21734f2e826e83b4810525c1e8488351d0a2f44dd20b385d3a325d1ffe0bcb0627031480cac075007fdab034592a0f7b56f622d8c0b5c05b002e703f1d1fdea968431b0307c538a8ca647b3a440c18460ec247e9a22985b94846a4f048def96f3231bc1fde89130495a693428b42ee90d648ce607b3a35d8209a8c4643112366c183e0cc706e30378c194c8c2307e9a26585b9489e246f7237bd11540d9603660251d0d940dbe41010fde5b91099602940a1687ff8b6555b5e2dbf473b01e6116c605b215600f2287ff81fb1192e8b6302d7016c8586c2c9507b723efd0c6c0ca647ad232cc0a502cfc41170fff03a503cb80ff08b6302d7016c00fc087f443f8218d818de0ca645dd21ec10d649eec067303aed1aec0c46461181f99411688a605871a74864ba3ffc5b108b6702da03cb80ff08ba2471ba366c592a07ba482687b096bf2b608592a3c5e19648e5e46cb2312878b27085208e8a5237d90ba747ff8320c5a220e9716068b2541eecad560495a1b791b7e86e046cb0366c1b3c06ca06e1837cc1c760e5e037f037685ab0ad6345f3ac52861b219585d3a3ffc5a66094747b1214c80a2c8a2f4549a283c137684121ffe2d4a1f850fff04870244c1fd48c6f07b1241351b360dc6037f01cc05a66251e0800892b436f236f91b7e8d9603660366c0d940dc306f5037cc1c760e5e06d101bf85a2a09475699ab0b05a4e8817423b1f8a864ba3ffc177486b2467303d891aec0a52031122a4d198e0a6657eb040045d3a3ffc17ce0bea05f70b0b00bcca844056bab064102e855003af2210835fc041442670420829901459152685280a0d2c9405dd21ac91acc8ce6033a035d80d800c4643112331c59f02c95167ca325d586c0ca6465983d690a50104d46cd81bf80e606a8e56b03dba192eacc80495a1b791b7c8dbf46cb01b301b360dc306f5037cc1c5e0e5e039a037bc0dfc0e37164a831cd165e2cce0653232cc1964acdc05070b25c7a9cb36014cc094745c72bf9864ba127859a00cb245330145915268a520a0d0c9746539c13864ba329919660c2306592b17d65c4b2a5592a0ca646598308c59642cbb46e1a37191b2c0d9b06eb038f96504b2e1121c0488580f0f5347b7a23b8161605280eef894786cd2366c1b8c2c8f07a9a3dbd11dc0b0b08ed8947824b21b790dc08d9606cf01b281c760dda164a82e9d589c05e649112181809d089bb0216070087a9c14a0132c142a1466aec217ce0638592304ce08292c3659152c7b20d90c9746e301bf80e602c6319650ba74637831ac194c8cb31623ab16d59022c5912572c72163c03dcd0910090e020a2107808ec11de420f2c0844890371908288d9b020f2107864ba1b291b348d9606cd837e80e340dc60398032c958c60f7345c58243c39d82e8a121c0a6604a3a255c549c29980a2c8a934284050685d3a12590dbc86e046cb036780d940e3b06ed0b1382f3414695d9c2e2c159416920c1009d24274213381336041444dd0f53864ba3db91f7e89130495a1b791b2c0df30381038881cbc0cb245c5829980b488a2f442d8acf85692b5886cd83669048c42982744325d0dfc0e37039802a4d23002e8a08008bea05f70a11015ae882f15b50daf51b9a36581c76429a092cac0812570c320c450947448ba11d81b74a345082911034b170fff074b83f0922062b6a12ac233e174e86de46e1236580da00e3b03972b9586772a3d119de0bea3939090e5783091257872bc108290c9755ea22c2c57de0414424302448128e84ac04ab82e8915268cd60b910c97430b0331c19ae111a194d0dc255f221b401814072e0c950c97424b224ad11e4047604a3a25bc09700a9345d12330c5c1c2e9d0dbc8dc246cb01b401c76072e02f32303832541b111b168ce60675835d81ace20560c451d4d57370b0f20e7058641130e5a15cc23028325439790e608e6346cb0366c0da006de06cd01b90092c892b420a2243c08ec251e0e588e5b4397236581b3c06d00365038ec1bb40dc2020a28ea9083c125a3aa0270e1b8619d9224b063856b508f202ae0265c092c84204c0f0dbe8365236691b2c0d9b036f03718092c892b44778243c4a3c225c579431bc0c6cab0a12241052092c9172425611af85d3a38f81cb405e6432522f68649c365871dc16f015660ba6438d238d91b2c06cc07078384ca94c2acc11e40ae3442d04148513229b8511c38891b2c1b7a174ea3aa485302f8c64b410d8097c123a0c600c93489ea396d181e099b06cf2b7285190a1f86ed09d288bc0ba286c12360d0d848d864673019d019d60676036201a800d5806bc06a501889185c0beb065322b5d1846065c032d02c7c5594ab090c989fc6192eaaf745238149014940a4b03a001e380f800f9607cb81f381526866e06fd237ed0dfc8d9603660366c1be60e3b06f101bb056542b3d42ea2b1f9561219304fe2ab3114810311955b49103035e2a0ed19d60c5742990c1f1450230881f0c84f05574822983ac42e9d146c0a33157e83bfd1ed48f5642f326a391376048814550ba745f38179955fa14be13fba193041b68ce606878ac19183e0c23032d03e1919248d864278219d8114c0d4a03ac269bc2206258b4a050c4651a881af119d606c2032422fb83434910350770a36051983bfd1ed48f564d069a8e83a301f49560410010ce48ce74675233b940508ce6033a033ac19de084706c12ade8881a218808680ce74675233b94050a04f033a033ac19de0d4306c5835a84ca82eea38500c464b8aa35d919cc0d0f03590aafc17748aa651cd0c1f14d90a7090b18a6ae0ce48cea547a2339819d60bea0617036081b169a3e1846329a4f609ee21b16329a1fb4aaee08009a6f1024220cc4654100151d4066e14b42307c538aaa9043622362d19cc0ceb06a30355c1adc0d76035f0360819d406aa06b381889552e0bba53d8217a0179e0a33056ba322d108e290306638205d4dd88416103307ea82ea02fac17d40c8b432d018b151e4184a546e85d415350a93c0800aa6c45f5817d817d40c2e06532196819168d8246c3233980cec0672034b01a601a941103050582b5d1d540ec2075f81d591d56882f12bfa205d0a580a630211028987574a3d022063ade08c0040055278a7a10c700a3313fba836d297c0648541da193019cc0d86501d81a580d30067603112282c1a940beb02fb0288d15ae8422041788178617818891aec8d77435e233980ce80ceb0693034a81ade0d7e03610274c5476865a031621849429e85f851e50c8b464922fbc14dc27ae0800aa281422018891aec86bc4673033ac1a8406b2036102ee90bd00ad74423a6548200224b91ffe07ea550322a980c200c2205e7832994d460cc703330186015ae8c8b4423836091b0686c24673019d019d60672035601ac00d3c0817420b02c8916ee894b04a98a7a42a041001177486b246b32359d1ad48ce6033a033ac19de0d4606ab834681a560d5b06b9834481a4e0cee09360440c53c08ad304238205d082c29e2117ea595c14660f2707ed83f781e8e87ae52ca87b8832d019705914100115ae8550041782a88102e8842042181088108c29cf06532331c19960b3b075ba45694bbc193041b689d30537027a861943aa81d840ebf03ab28510755ca280536429ab0fd529bb14220188915b48d77435e22fb942442fac17d40c2e056d232991a94865a033b03618645c1b111b168ce60675835181aec0d67389929a1056d235191a94a8444673019d80d640d8614978bba82002a66915860beb14220a3d038782b6e08008bba4359235991ace8d6a4673019d019d60cef033f035181aec0d82068d0344819dc0adb4e3f818890aa00aa205538205d1084084e04258a5ad22b4297a117ea28d94bbc193041b68a334deb092e517ea329914f40a6e051983318199604b6049da1290456e698e40aa8a7a02320eb79481031191aec8d77435e233980ce80ceb068781a300d4c0d5306b101ac80d6c06c406c901aa00d5806b006b581b200d4806c214a482b6d529628e6547711f98d37895f50244a3f424d8293a0783a1fc81fce079403ae2a0ed14660f7247af2822d0a5020ea20bf0400548e02b5d154e0aa6040ba2ee91086042204230a4ad185c0bea065323158645c24b91ffe0bf24635831bc194ca35145c38315814f40a6e053981979096c05b812770400449723ffc15a60847040ba20ac082c082e148202ee917d6056005f702ba80b140648457982c7945700a6e05bba3299125e866218ae2f5e0b30162a0ce48cea4673033ac1aeca3e22206843406752812019d61d2d188d092e44a901298591419c950c033aa18460aa2056ba9c11422410013434971545619c3c82c60966c507a28a50200224b91ffe066e0623268692e2a8d7646bba1af119cc06740675819c819f40d06068781a301a4c0d2a06a9835681ac406b206bf81a081a2e06b006bf01b200d4806c205898a2c817748bd30551815502b808c8b440ba29e814dc0a73051b028cc109c084b0561023a84c2a261918e70400456182fb8102e86484419820d814f40a6e0539828d8146609d34e6f0c1f142e019b85140289b1d6f061002f402f3c15b6a6a350890400449722ee90d648d6646b3a33980ce80ceb068b035181aec06be06c1034681a240d8b056da2b690c4485501430a19300cb40c23032e032e841b68c8b52c2229e814dc0a360519820cc106c04aa137aa24ed1666059a04af84568096c84560469a36bd0db08d9603660370c1c26094745bd8228c16060fd303f4235e937b8ca68673033ac1aec0d8b507d05d41427a30e8185c0bea05f582b691a8c8d4a4673019d80d880d864d1f2844056d22fb80cdc062246bba1af10ce80ceb06bf01b0932b435190d488ce6067581b100d781be00c4527a85077082b102f0400433709fd90ba814be13fba193042ca20db4673034981a540d3703530a07117d60bea03242360d0d848d86433a033ac0cec06a0035e03528188c8ad74611820bc559410010c448d77435e235e90ce80ceb033b019f00d4006a8035201b081a7c0648464922fb817de0638032d032d815ae882f05592205d108627fc44972274c09ec0a624497a1d882a029fe415d415ea125c894a1135141346ad27b013dc2193042c427ee05dd28bf4428e1aca080095c013e322f3c19248d8246c1a1b091b0c8ce6033a033ac0cec067206830347c1a840d5306ad034d80d3c06bc06a5049b03acc0b1303112428015ae8ccb06638211c158e89b202ce29f243ac88ae63ac8092e53dc84848200231191aec86bc4673033ac1a8406a4036102b5d0c908847031b0ac784978a4f86532836d19cc06b210dc82ee919249200214506c446c5a339819d60d7606c10359c2614311a192e8a7a053d829b814e60a360519814684ef00eaa0753a3b081d7e07564757216c011e6104d424b2366c0dbc8dbe46e301b980dfc0e17071b81cc01b2c06cc0386038081c3c0e5213bf032c914cc0a934529046bd128e8b8e48850b7a0529876211526853211e50947820029ca8188c8d7646bba1af119cc06740675833e81a0c0d0f03460347c1a4c0d2a06a101a981aa60d5a06b101ac81a2e06a80358035ac1afc06a4036102c4c4c9084010415820bc082c082e056ba274c4e6e0bba44d982f5d0c54214f0643086e54b2885b0139f82ba8158e8af302ce2456811f4106848ee092b849723ffc4e70093b425522dcd15d42bce170c2b1e125c8fff02ea0158017dc154604850322d1166062c465b01930095486da08008c1f138b220bc0bd0264846a32351d0d488ce6033a033ac0d6406c4035001af017748ab243112308d2c2c9bd918440c23138029c100c448d7646bba1af119cc0674067581b101afc06c20653218b018d6322e17d60c2e056ba70786534921417748ca64359233981aec06be06c1018890c589a724dd299aa4dd80bba46b32359d0ce80ceb03600362c18e69a3e0c200bcf0bfd8c8b8200245684d3685d4030802f3c4d462648456ba10044d6a0ca646c521b190ce80676067d81a401a560d73034a026cc186489d304f1827a92dcc845604af8234d1b5e86d846d9236cd1b2c06cc06cd836781b8606ee06f101bb00e3809474e1082dec11460ba642d803c3809d4052a09e10cc7030c0332c1916a59446c1216c019cc106846a10354c1ab40d9b0563a2c4c1b7e059c447d092b86a32352919cc0676036203618194c8cc71917268e056ba35191a948ce6033b01ac80d880d8605dd22fa8185c129b19170400442382fac177486b246b32359d19cc06740675835b819f606900695835cc1a4e09b313362274c13d496e6422b0257c11a68daf46d9a36581b3c0dc3038e0251d16f60ba642d80f06861921930309410010c448d7646bba1af119cc06740675835080d6406c406bf01a900d842648456ba10044ca80bba45f70322d0cb418b20ba8061005e782b1d194c863619170fd303c901fa01e8c8f5b52ca8f6f8200224b91ffe0a33028d096b919cc0672068781a300d4c0d5306ad035880d6406b606bf81b10102e8b1304210211c08440843042302b5d0aa026010311235dd0d788674067581a080d4006b0036401b0811d4260d42ea02a8c0bd00bd30645a9854194c8b73033205444096c24ee125c8fff03260197918e685ba4844224bc5c5424b91ffe0bba455922fc9190c0c6b0637832991846065e45b921b6830b097f83ab89652125c85b012e722f9c0ba80c2f05f5030b8194c8aea1130024ed4bd8865a06118322d156496301b070c4646bba19d00d4006a8055922dc80af4844a08b483f784bbe88f30f5d04964370236781bb41c2105d3a12590dbc8dbe46cb01b300d940e3b06d1010510bcc899f08410fff05dd22a8c0bd00bd30623235dd0d788674067581ac00d9006c20645a331c194c8c73432f242210b6c05ba42e1012901744871a471ba36581b360dc303760251d38428ec20800867a069f835d80d7c0d820437a31190c448847056ba17a015648c2303160322d198e0bea12428ca682300485c49f2066e12b9a28d92ca4298d2bfc3be90f100f0e03be093ed14c6257f1df70adb4e248ada820022b6d4afa88330e0786b285dd230b865342b6d15b48ab245f58480c69fc14a0132c84ae08008adb456d2423010660bba446522fac1a04977e0c452502421a095b519cc0d0f0d37a56986a3035d841b6108c46ad06b212ad82b6d0d488d4a4675819d80d780d8603112192119248cc705f521b982002570010660bba4465233fd1a048ceb067781a901af60ada45f586228200224b9097c0436128508120188c862252980946d19cc0672069b81ac80d881c5b440ba24bc4a6685e80aaf02ee915b48c2e03522329914c4829a0800921e4212123c929302b6d15b485e805f5855784a229d0e0673034fc559435190d488d4a4673033ac0cec06720e2da33fc0d0c1d331195092e467b819f80d080d4604652248915b684a60577889e8200219c80d64081745dd223fc0bd048f22c060adb46a321a9119cc0ceb0e2da33fc857c813c40900c924623218890cb40bcf45fb0a360519877e85d3a325d0b6023fb1264a2f2c189e0c5207a9219b849ae094751d82299c1b360e37127081749174485bc120f22438121e24ca1ef704b802e3024ad1fde86de4f2c036583c460df3028b0f7b86e1a37191b2c0d9b036f03668125684964479041b008288f7b44890907c7f7c927c49888f3647630a2b51968c7e926028ec11b360fdb235f0c9744a3a76581b8686e246e321b911b2c06cc06cd81b400dbc071a06f38398c1256849645d32174911e40b7a020a2916d0858042a1251832c90a68066a41590ba7464ba306c183c13f2186e241b4479823c848fea40b04a3a370d0dc48dc646cb01b301b3606de06eb038580e34071806cd024ad48b685340e1081051122405c8486b06c446c5a339819d60d7606b391b585d3a9154128e8dc34371237190dc88d9603660366c0da006de06fd038580e3406d606f3836681cc6092b4549a916d48c884c604c70207c117627da174e8c97461b8105141588c1b052b032c90cd490d61e26066e0836010511e7c8912487d243d0789819b847608d9b070b838dc4882092b436f236581bd40df303950141848848b8e02e30797521fc30dd21ac2438121e0f3e520f8f4a921988ec11b360e17071b83f6c186e243412028ba285c7217785d3a1318131c066e1211824ad483c86de46dfa16f01b2c0d9b06f3038dc13ec89721745090e048783c5d1e569e583c470c370495a70486dfc12590dbc8dbe46dfa36580d980d9b06e181c301cbc0e1e037f0385c1c6e09475204225cc40fa8a671e9f0c370549a900d0b782c4a14661922192e8ba245c701718162e0b2a433003f6c65942e9d192e8c37024f02dec11de0496436f236f91b7e86e046cb01b301b360d9e0365036ac1bcc070c072f0372c1c040e1e07290385c1c6e0dda072302e99479c23ca42f20306c183c05de05e103d3d182623d104fd227dd10ac22ee15041bfe100f041485d3a325d189c062816550c3711e222c5d418a095e44550b1285d3a2ca90b288be211de0257910760af70abd0c97433002948633c2ee9185c188a09a82eea17fe09d242742265c08581052465e46be1b340dbf0495a1259090c426a46fe329a214c274a0838047c42de08ab8378237891b2c06cc06e1836f81bf609474ee8092b84ab0256c092c8ba648bc0dbf864ba329c16fe6cc2412224ae12dc251e12ac8b5611a6846a4ec48228c80f4325d46361188469f0c9746d7a36cd1b2c0d9e06e1839781bfc2170128f0d9606d7a0918d1a0ba386118c468d81a24ad12ae2091464ba36cd232e8d9e066191df83650370c80f42e9d1b5e8db246cb0366c0d940e3b0376013a113a484cc04cb8179909bc10521b3406ec027422749136e834a0b540b4e0f090fca43c123d6d11e605b0360705281eb70c6f43730b060fc922fd0c45062406250323d0cdc56f60cdc203b188d20fe0549a72411bfc88b706cf22d6838d2414118541c61468886cc1b2f0e2f438c236580d980daf0371209585d3a30dc150c0cdf08072397d463686cc026302638178c0de707271baa831a0c9382b4057286cd81bb0e10c325d0a6806680669027dd0ba491201bcd0c974531831dd0ba43c0d16bc3c1e463a3efe0c040600177521c41d87219705af0fdf872f21cc11cc68d9606cd81b401b5e0d9a0372209586eb1c2185d3a2a6c0a9c0f9f47d3a2d78d9541b3073341c690e388d9606cf0370c1b668256156605bc0afd071a174d0a57430b0db2105aa114823548bd0194c86c446c5a339819d60d8206b388158324430b8198e0bba51630648869501b10194c8618052f89ee826605e684d9a31b8667424b91b048ce6067d034981a5406b203620364817748ca6452f831ac199c89d30b2a268c812d422ca1b66234e0958208808d506c2467581a380d3c8b1213a484e8441d102d85d3a30dc0bcc8c13471da3658721447a0359416b8d80424b91ffe05220499024d812fc7562125c8fff05c52258c12d61502456a121218ac1642174e84c63497092e425814348200224b91ffe0a43053b014d8194c8a4e065b832ec197421654eb2089180e8c0aea049da89c445220490114d2100444ec08b3113d22608200224b9113408174473810a112d40b3b02c522878200224b912ce2281044d0205d090408fb02c50239c163e228342b622c1855943ffc39e62c2a08008fff0200889d81244090a4d09a2c4d16448aab05538b0a820023ffc08300836057b1a0a8200224b91ffe225d4200810581056082f045982bd816440b0a4589821a844c08967059b090a87ff812d916742e1e08008817421101001125c8fff04050210c15d4093b444d012d9170e8b3a4589a892511ce8b1a093602bd85854247816448ad610e50400449723ffc160e0584111b220280802093b444f0750c155e0462491f8108811ce87860800892e5105a8888445c081744458111823141001125c8402049da12c812ce04624419810602c6c0b221106090a8200224b9442e8402020b02198105e093b45910242912ce88320800892e47ff8205d155e0438424d024681714090b459102c4c59b41001125ca1ff4445811180804049a023122abc345604384c48891e8200224b91276881750f30124043e28b1342c522ced12d40462441981060591410011ffe0b3a05c3812d9118421e8458fa20d82c742ab808e820de08008fff020b0230c105e04b6459102e1d16262cea1a1c92b2467782fa81b0e192215d4089a0af50fff05770b7783422342d1a1c8ce60675833bc0d6406bc06c38867c3244852d0db091e3436602df808a4831a0800892e446b811b048f4282c51141a111a1c8ce60677886e51b0e86120d6406c4430d0c6e431910f41277040045f782878177486b246b3233980ce80684034821a9828e028ec7a9c26c9108c124214761d9a147639ee2240370e432010021924864850ce03299198e0c6b09848620832d018a840ac188214761eba0b88333a16ae0b5a1f7d0c97472f01cd1077475c90b8c607611c404aa4415892286d9a101868921a2919d60cef06b38363824962eea16fe198a18dc19221aec0d8206492192118a60cc703312307c31042a4d42568dfa4828112f864ba1bf80e6020de15270deb06fb01418515c32c914d42a4e236237ea1a1e868a4673033bc1aec0d8206c704e88311432e8196e56fa0d78188a199406660324248003114473c128e8a6708e19dd986e1a37191b8e8d9606cd836781bac06f0071f0377c09d485361a5406c4411b2103174f06c2192508d34235222dcd0141b112c6e188a0bdc05fa0bcd0ba7464ba14a0132c212b4533814d014c6094746e1a37190dc88d9606cd81b401bac0dee06f5838f81cc612220507032c90bcc8c63142d0ba74549a63081bf486fe46cb0366c1bd40e3b03760272d244409d244db01799141c0bda142d0ba746e1a1b891b8c8d9603660366c1bac0de7037d037ac1c7c09cb42830133013ac0a2b42f3217f04fbc2e9d0dd80e3e34311a1613a509963bab05bc174708d34ec4822dc20a4299c08b80a934ee908d38687a1a2919cc0cef06c10363819248648462b20ed82a0219211994298a19ae32ca0c6c329a4116852806cd901c864ba1b791b7e8d9606cd837381cbc06fe025d22a4d171c0a561965052804cb09de86bb03608188c865a1925087f043b841486bb0c46839806a808b94265c20a41b291b348d9606cd837e822e484ae15270c46464921921198e4a6e1b96257a192e84ae052b86c545d14325d0b5c1d72020a211d8092c9d88436f242b516fe0d9605c59bed86d903718dc5436681b7e0414423c09278549a294c6594828d055410b0085427ee1924a03b03612311919d60cba034f05408497229b809680c92501d8360d0d848c46433a033ac1846067c067f82278463c234d08d488b7022e1afc8469a11a90854041c08290ca6430c110f82940265881e42298235436cd341e2e9a0a809d5a13d705ae05b1816c00b9c80761256849642431048864ba25bc14d4092b436f236fd1b2c0d9b072f038dc19648b7a17450652074d01dd834608fe3435e2812119d60434055381a9056dc164119168aa623ff0636061704c24645c1af140768ceb031b1b048f76080d0194c8c5608510322d17d42eea0c908c92466382fa834d80bcf407b040046c121b091b0c8ce60675819d8f26410011aec86bc46bda339819d60cef03390343c0d480d023c910ca648938bba86bb21af119cc0ceb036201b0823fc329a0d888d8b4673033ac1a8c0cea3dcd0d76435e2339819d6067203521ee68339233b919cc0cef06a3035d81ad40ad74623217a05dd426dc274419b019c40a86054502a380a900cdf02e5078643dca1ffa03ef21001192e91e90ffda1528152c0a97054d01da81e3e0fb207db820380fa88cb246038397d0e609dbc03660366c3dee3d0a180e7fc2192e8501090d23b081d660eaa075f832c91cbe9ef90e610eb7479301001192e9faa42010201808681fc80ff123ce80fb80ffe0fe18cb28fe7a39791cbe8d960366037581b9e1fd843cd03eccfe1c7c113e388a330e1087ec93f86845603db2243825d4325d1964860a03fb27df93e388a333ee30c4703ff03fbd3e388a333eb30e5f439821b301b360dcf06cd01051090c04ba422b022e80fdc1fb2460b0305c0ca41c3b1e9d1f044f8e229e8146604644f96a33fd237471fe1d6e858403a301001192e8edf0fcd2311c0c480c4a079d01f701ffc0c8b465927e406c141001192e9f89430501e681f6607fe0d18232c91aec873046730366c0ce40d9a040ba210820a47c113e388a7a051987d643ef01f7a0fbf07df11e361d5d1e2707ca0eae8f4f864ba7d2865943df83aba3d0e192e9f710659239791b2c0dd60e109f6685d3a325d186e0c1b060f01778178407bc44db027dd3e96379a174e8c97461b832c91cbc9f4a46cb02efc0bc407b646eb03908136c6dda174e8c97461b8313c18a40bbe05e183ded21d4090e07a921459136c0df346cb1b788200239791cbe87304731236580d980d9b06cf01bc01b9e0d9a06ef8105110840486040ba12e90ce48456045d0339809d4067e06bb0231d188c844a060f84f0864ba3f9c1f4e07f203ca03e281ebc9c2c47b9232c9121c0e5f439821b301b360dcf0f799a8e864ba7bc81fce0fa703f901e501f140cb24f2c0397d0e609e23032421b301b360f7246350373c0df40d9a0487028bd0828885609750c9747f781fd81f5407c60795832c93aba0e5f439823d290d980d9b06e78366808288486045d04ba8f108192119248c6f062b82ee90d648d6a4673033bc1a8c0cee08819c7f85d3a325d0818081b0207020a83d82860a060d830781d360eee079981f281f640ffe03fb21fc90fc48ebf4603816100a021e210f11875740f788f4f448701ec908f00927436f236581bcc09b613ef0c974f592301c1f8e0cb24c61039790e608d9606cd81b780e500deb0f151e2d826e05e68f5787a783d4c7a4a192e8fb70659263081cbc873046cb0366c3d2a3d5e192e85010761032c9132e073046cd840f03ab4325d0f38078a4659263081cbc873046cb0366c0dbc072806f59e2a8200279f90c480c4a074f83bc80ec08fc647f72322d0b080d8246c3233980cec067206a50205d22060ac215b50c974f21832c931840e5e472fa1cc11b2c06cc06cd81b780e5006fa072b037ac3c5405060f2e8799934608feb47bba1af12430788e0ecc074607ad21d590b080f5e47afa3d4d3c42788e174e890e028b228a90bfc31fa1b0486c246c32339819d60676033901ac80d8806bc06a50440ce4b419c81a1e0cff06a50205d22061a6f056d2212c23242e9d192e8c4f062901d401de607fe07f7a3f1d1fce8ec242c2078843c460f7b4487014591be68d96036f0249d08f03d9e180e3d6a1b0492480d8504780493a2438141c100b4eaf0a17823c079e8519831c8324436091b0c8ce6033b019c80d640d4a08819c33864ba3f783c089e0d0659239791b2c0daf036f0234d08d4896e3af90ba7464ba3068183c78220d981b623b128450036c243f827843f6c174e8c974659263081cbc873046cb0366c1b5e06da036f01ca01b3408d3445b025b8124e847c43e9010511316098f02f00319850b4234d1b5e8d960365037380828848609750aeb0b01063422df075a45a70eba85a91c2c88d7a366c1b7e092b425c025bc0ba48a93471d21b406ffc488813a49dbd13bd0dfe46cf0db384b78a93864ba37781bc606fe071b81cc009d409de4549a25cc14d40ba346610cb2857d042086390b3a85d3a15d13b5a05ec0bcd0fff056ba35190d488ce60675834181ab40d62035e0428017140b37459b231c824242e9d15c68bf60ae9092e46878757108b024ee1f7c8b4b1f7f1da2201d14be24d30e5e4731a36580da006de06e501b90128e88a7023b025790b98125a0d948d9a46cb0366c0dbc071a06e30125939d82e9a09dc895e44cb08f782f80c2b8228046a824b247708b942d8c092c892b42e9220f8122e85a015c7041c020f04ee82c21c37820e09278365236691b2c0d9b06d78371808d488a3128f048c34030c9746cd260751b360b8b06e301cc022e49aa0128f086b021906c880800886b39e5064846c1233980d2c06980505851082680c66860390e48693034a888041860149c329a125c8a43033705408481031c809209a1e0c910cef1b0f040042180219c40bc1b791b7e8dc246cb0366c0da00e3b072f038dc0e5c72fa0800892e43390343c385a205e0e088e0b4383236581b360d9e071d839781c6e0e5b397d05841f3d04004497242bc094c0817447f891b86c59be0879123048e9441b401c7e429a174e898b026303c89139e8b6206eb21bb11bb48d9606cd836781cbc0e3708b92396ce75c17d04d9419f90d008ce6033b01b101a7c1be00a810c32030806208200273fc11948897040ba19c919d48cee4673033ac19de0d7606c5835a837c046d60cfc9c2846730308890b42e9d1b3e9cea43680303818140e3f0bcd095608d5055815ed0432102f06724673067a8625018982884241849dc12b04a3c6c502e941b291b34981d46cb0366c0e5807300d8a1172828201408755c100111fe047e040ba44190ce4897a3981067246752339819d6068406891499834b01a601416287e1356205e08008d66435a235a90ce806760677834c81a5e0cee040ba282c11fe287e0d649ca446730238cd0cc2e9d16c40ba642e926c5118140c0e0bcd1cad13870400449721004106404da4231217e017de096a1677040044d3043e417749a2d102f05840fbd04904491223f8dec424b90d648d674673033ac0d080d1239130cef06b50bba860b0305c621c2a9c56dc11c8154e6f6a385e1be0056da2b69188c85e838610a9346fd237f91b2c0d9e0d7f036cc235424ed255208fe09210a060f45040047ff8225c1066041805bb8b22820022b6d15b49c33455382b08841c1001125c84be0e2da33980cfc0d030342035181aec11f8446522b6d15b4884b04198205d220c8cee4259033bc091c849046b5023ad14f61c3305530188917d64436125c8672068781ac80d88093b4df00711d19fe8d024e14233ac19de06a406bd82b6d15b4862242f402fac5dd41001125c91f84465222b80964081744198106015b69237091d0aa7102f1117088c831092efa436a1ce40ec3087227074e17c2b6d15b48aa602b00bba8603018045dd422b849dc3b881d1e07a44872075c833f2340919cc0cef0362035ecdfbc2bac58142e9d131604c6139714141a8d06b246b3a35a919cc0ceb0677819f81a240cee21b50cb245bf9c0a85892366c70bc44106c5c33980cfc232a2c6e343e12bc889f37fd05c817450c974365236691b2c0d9b039901cc0c5d4267820a42dec17260b1616870c3704af211505894105109a0286a11f6124234e01f9237c0311a1b361cc2192e917245d32366c0e34916f46cb018b81cbc32ca0ef888ee024b26f8d21ee36fa3540257a0db80df3048b0a2a85d3a262c131e142a19b443b219cc364a09d08d961bad08fb102f08e312450adb491b89228240011c8883426d84fb419b8146c0a0a0dd323388150c0a8a066f8403931840e5e472fa398d1b2c06cc0368036bc0db40704039401be81cac06e40469a11a9375208a304a3a117012dc0f4344ff86c9c1f3e9b2a45ad02d780ae48c7e0633011e8145e89c71435061a13ef0bff0603815c87cfc6e6c1e8689ff0db522ffc180e0f9f42b9238390da00ddb360d0a6304db06e4914a40a93437f2366c0dd8099613971b880549a37e91bfc8d9606cf0370c1b660947422e08d38dbfa117011a68daf46d9236581b360de603761228861b8251d36ea8dc34d902365816b40dd607210304c2744251d1b8686e246cb01b301bac0dba037d0272d122c0a0f14550f434d9383e7d36548b5e05ad06d7436888dc34371236580d980daf367d049e0299014a0192e8a934c61037ed1bfc8dff4366036780da00db60715836cc1c74047a0469a11a912e40ba344530265817068cbf14350947452906cf51b2c0daf0451846a836b1b2b864ba36ac1c5e0e5e0d9702a4d14cc0cb245bf86cad1b668d9e038e017205d1c114857f437f91b3c0db3045f88d38839a2b8d1b36382e0b541b2144350218c24d894be31371a011e870c9746e1a1b911b2c06d006fd01c681cc60a9342e92294c171632ca192e8c964325232fc19a432ca192e88d3425d236cd171c0d9e0659237f814a62a4e132c274a19d606c20c91049648ee107387eb86be83dc41b4071fc1b281b860414444f8947851d03f78d7b41b291b2c37ba0f886bc21b2e0def020a220e80838142a354884880d7083f6c0f5c8a0a04dd011a935608db2445b0366c357e8dbf0477092787ed86b4d0a90100e472f236581b5e06de0469a249d10ac08b604ab06afc3d741eb9141409ba0d58222d8357e895604ad82568124e86de46dfa36581b360e2f037f038dc15268ba3453305c885d3a251d1b8686e246cb01b300dbc0dd6037d0249d139684e84509040b10bf428ba174e88d346d7a36c91b2c0d9b036901c080dd8042e427422fd856746a7c3d742a4d14cc32ca18ae2eea16fe32ca14141a8e46cd836c81b8c06fe03980234d1fb6100e0d4783d1d08b80a6304a3a2948549c278c82fc2e9d186e0d9a06df81bb00df00722020a2266808f009d249110272d124e8c13451382f682864325d16ce05b403eb01ee90f6085d0451d045e0826c366c1b6411aa16c605b01f7d0b071d6f092e44bd812f049dc196818ac0c4647df216103ae41f081f768eb642c210da8d3083f6cd284325d16ce0b6b074b01dd00fac0f0a43f321ee90fe887b042bf228dc0b5c088303852366c826c3a381fbc68fe147c45460dbc8d961be70ba744c581d901e2e8f2b479701df114140883051f016b8208e272e0fa4077007eb23c190fc885ae05050220c192e95784d04816f8659442b4495c10012a9e27ba182c0c170c410c570b21099209c512220bcd0fff03242360919cc0d5306ad035880b148b8a167704004248224892ad2682e1b0e8cef1a1d0b7b128f0e3e0bcd11bc188d0684124509d24911018202f342c2919d6354a18de0648459b242246c14367838e42df88f1c26e81336272e2640205e0ad82c2a1cbc873046cb0366c1b5e0d9a02352228820a466f1097c053804bb867040e8c67e2174c9121196506060bcd12a94687a1a211a248d134345233980ce80ceb033b033bc1aec0d82067d834ac1ace069406c701921192499e245d5125d820026761182c065a0653231ac0c300bba4407131882e30947831023e8c875c325d0a640a6604a3a32c90dc886d01cc70d961cbd0df3437d237d91b2c06cc06cd837b81cbe1172450d2403816f60544235f04004262026280e7404062a3304004cdb2201c080c0bae05d998c48cb58666433481966460b8183017540baf03102649d1aec86bc4673033ac1a160490449122388c7fc1001125c8446044703a680804080a0c4486311185e120129f50400449723ffc182c12b40cb32248911160446044703a5d0804080a024d0622431888c2f0a7d236090d848d864673033ac0cec0d2a03620595119fe06bc06a5013d914be04620311217e0194c873642c10308c130c0a0a0745a53bd110c07444b28856c820021010101c05d605d918b2820024ad0092089224ca822388311219274617852f8102e842602120655132a60d82064921968c47c507d19cc0d2a0a9504f68ca126528329819022a5515330a9c89d38ca2232e813a68d26467301a68527c62e42a5664ee323c99360c5c864ed19cc18ff43081926869d036080a808c92452f929b8200232e8324c8ce6035f0360819248bcf03162595c08e419274a5f053e90848205e31da626e125c8d0f0362063fd12768ca642ea012c898d41001125c99084a94024ed11f604b2023f023f82602190d4673019c831fe881742ea020d8c0b43608283e06484649232dcbfdc62e42a860ca64c7c218a831fe8ce6069d0507cbf4424b91a1e0d2a0359024ed21d60a5e27df0c9246c12360d0d848ce6033a033ac1a1e06c8034f054382a041001080c080e0c6e23058182e0c9f0310235d90d788ce60675835fc1a1606c20248255a432441001177492b403592359909208ce6033a01098090008ff0212036081a5606c0081f15688649236091b068ce6033a01b100d90065e194d0f2631650a1a46f7237bd1b2c06cc06e1839781bf610b52a3706621965092e43622363919cc0cef069d01a28c49c1001125c989c440901118111c0e9a024c02ee92568131a03592359d12448ce606758340c1b040d8b06492329918ac23ae1f460400440ba19c924d28ce6060b0305c1aec188212768a5e0a810cbb02c708eb834201af8124488e30c590400488c881782ea02ea8175605d605d702f382c5e129a0934812411244983f0c32a1001125c880a0240023fc3046894e0c35032491b048d834361233980ce80ceb036201b200d3c4a4e0c540bcf0bef0550c2ff619220800892e440ba5de02fcc888b022302238111e0498023004c6830a68c570984223ad0d888ce61a070fff0649236091b0686c24673019d019d606b2036201a080d500d52035e043cd194c8610058522bd916dc23ae0800892e47ff82f4c2b808c9246c12360d0d848ce6033a033ac0d8806820364033fc0d3c0d5209498608c102e888b02230118830480b0a455308eb855508eb82002202811f65d5a1b360dc6216b06cc1b4506ca46cd236581b36071a039810a78a0a0ca6849725fdc2fca862a02f504a68273c97de04912192111c41756452f012c808fc08fe0bfda18600c408d76435e2339819d60d1f06950348809c44c5e194c8c7346c5219d036042f3c0c200c9246c1a1b091b0e86740675833bc1a6c069e06870248911c40a4f02a022978bab45e38befc1001192497d846c3a106819de5bf22fa83ade1b0486c24673033ac0d8806bc24bb0c9245eba360d0ce835ae0800892e47ff812f82f488a43029101f211264064e07c1215011a748d3b434f233980ce80ceb033901a980d5006b0068581b08102e8aea04912324908e40470020c0314c179e07aa47c522dd816bc0af6051d81f090a5009960559816f014348b2e46f921b4038841001125c929a09348124112448817420c023882eac84b20231219f919fe8d024673033ac19de06c40361035ec24ba324a0800892e444581118111c093a039b212f808c4867e467fa339819d606c4036104c20649433bc6bdc48946bdc3ffc3f643ffc0e888b0f1d2f092e47ff82b482e9e161a0bb6a24e80e6c8e974745a4568b67c5d352ea8175802002205d0ce48ce74673019d01a060d4606c10350c0ad88648464922b1d18ae0c720475a25e8aabc23881f0e092e4965893b8497224d825961269094d12fa858303088b8ac1001125c9709040ba5d15126c0977094d0922849725cbd1b048d8646c3a33980cec0cef067d0347c1a540d4206a50343815b68922448fa161014ec097a0b80229189bdc32490c540bcf02f505c550b080b060b8d21a111a168ce6067581b100d780620430c03299125c85220523024c8b7d42489123e8538053b025e8b89c2b6d2376311a125c970f452304b2c97d45c2d19cc137b432816fa833c033dcb73c19c919ce8ce6033a01a101a8c0d8206a185a6848fc361d2dbe8cef029c03438491419d0354410010ce40cfa068f834a81a840d7f040ba5b7c0c908c9242f505b992dca091f4685219d019e4067c02270837845909ea850f031cd1366859a02712462c2b6436191b0e867606778348c1a940d0e02b62247d11640ac7481fa5598120409b344c911f28200224b91ffe1269096584a6825f4888a0223022381cec074003a503a5d1d3607500201020280930131a04c305a601244891f453b05a8426100ca64649218401b048d8346c3233980ce8067606a101ab00d6006c806a5019790ad885ba4563a2cc82c841b111b148ce6033a035181b040d4302b624908324411c02d248ce60681836082628324a1a540d42036204c20194c8c924659818401b0686c246c3219d019d606760341034781ad606c8034f01af01a460d4a05eba18810ad884c80563a2cbc11d6858c073da59790a700a76081fa19790b6c09934282022980a5009a3073f228dc22b28c6647292394d0d980d9b071382d988b9412411664131c4abda270d197609e60a8106180875a449c653434a80d6410eb13dd0fff0ad5233981a0c0d2a06ad035880d640bba4875853e909ec89ee46c1a17e017de04d6052f814e00ce8049043500242d15648b1a05c50b3686730d7686c12361d19cc0cef068783438b11c19d035041001125c8813046b811b009380776077914a586730343c954c4a98256412a912450d8243612339819d60d0f0a4081af028661882080084be02c2010d82b1a8a960ae0057f80e780f1207a701ea01e7e0eca099ea52f829569603040ba557808480ada48f611f88200220d81066092248f988ca8200224b92be015e542230223812740e9a074f844b12b788cff461784860a7d41001080208af08fc247f519fc8cff433a033ac0d4006c22b5115cd032423249189415d1049121a111a168ce6067581ac80d8806bc03112311921400c170875a19680f18329a0800892e446b820d8ad641001125c86c246c3a33ac19de0cff068702329092089224419811b0ad642f4c0bd00c9249000c468200224b9081004460447024e81d34112c498d019f91a048ce6067781ac80d880d7b21fb15a64673034fc1b040ab2458d8c928200224b90ce40d0f040ba1e302b2c0c92458d82ac90d408674067f042c4119484a61277092e46c1a1b090ce80ceb0350033fc156490b1243f040044972487915b6844606a3a1a911a9486740675819d80cf80cff034302329124484a6020c089e862b8324923d4163a22e48d9b06cd010511144046a46d7a36cd1b2c0d9e072f01c708b84366c70fc28485174366820a423fcab3c31cc32441200639c100118e4059a02482247d0a70041a08d9903f820022b0c109c0bba424821ac919cc1a121a0e0d0a06a38360c0920856c432421668485c21284f5c33e81a5406b205dd243ac13dc89eb44d708b285dd243ac0bf027ae14be06180310235d91af48ce6033b0343c1a7c12a90a810d26434a233980cec0d760363125b865b8324913a68d8246730d2684a3a2a4d22f2370e19cc0d2613a70aeb0afd0d0f43452339819de0d7606c1036380c408c92430c032dc6534366c6cd4129849144038549c3c98a84c14e012ee12a94344219d019f60d2b0459103f833e0345c113612aa125c8a5e029b024ed129e197a0800892e47ff8502c29c88446044701cf11d2e8e9f098fa30bc130c14fa450514ef83242324917de0c6b027b234a91a568ce6033a0507d1b144a6e0d848ceb035e01881183e08a6073da11a90a500996087f86d88200224b9296288630a5b84fb9297c126c446b811b012660eca495a030bc123c85380a672360919cc0cfa0693034a898c4192119248bef06358531919cc0cfa069514bf8a0fa1968194c8d8a433a033ec1a5608b213df067246752339819d60d820a0fa362c94f418901de40c9249362360919cc19ca293014ab09f7218901de414a119250400449721760294888d7076524ad048fc526d17d4064846c12361d19cc0cef068783438a4cc4a98256412a9092104004497211b028cc13ee4a27a175029028ce60342034fc1a8c0d8203242324917d40bee0953015b125520922441b02c6c559419c81a1e06c406c904aa4286612b2049124a79125c8d834361236190ce80ceb033b01a800d3c0d4a095d024ed12cc096702a0232e8194c8c6b199d0400431202eac0bb00c9246c12360d1b0c8d874673019d00cec0cef03390343c1a8406a006a50343825520922495d04afc859424b927dc85d40a0da507d19cc0672068784aa4286606204959035dd0d788d7a4491219d019d60676035001a900d840d3e095d0324912768cb704b305408200224b917d60bea03242360d1b0c8d87433a019d819de06a006a5034380ad88922441b04ae8102e88fb12770d7606c10188117d419222826062045f5030b80c908ca646c123398362435d90d788ce6067581b100d840ca646358648849723058182e060c074d01dd817540f4e4310235d91aee86bc4673019d019d606720687834a80d400d0b0352049b025520490449124ae812768966025909ee898f81cf01d94133d49df832491b0486c246c32361d19cc0ceb033b033bc0ce40d0f06a1035c80d3c06bc06a50343824d812a902482248927a493c8186504004497218810bd0056c442702b1d102e88fe0471093b8200224b90ccc054044a7024ed11f60817441b134c8200218a8179e0bd302f504ea824d8139e49d00205d109c056c46a321a911a948ce60675819d80d8806bc06c313a38339233a919cc0ceb06bb036081b16062043242331c6534100108024e12271e8ce6068781b1025520ca642482342d1a1c8ceb067781af01b0e0620466386488342035d81b04049043102192125528cc703452329919de363a26c6137009bda33981a8c0d7606c1015b126a61882125c8d0f06a104aa412768966047f015010d3c8ceb035212bb84bd02388124486844685a339819d606c4034f01af0194c8540433306208497229d826b4894e025402489106e8d0a433a0cf289a00188126988ce606a3036080ad8864842cd0331c158e8ca646a1a19d06c5424b91a1e0d4206b9024ed186488fe066382b1c0c90856c491b0d8686bba19d01a6c293e0800892e45dd21ac91ace8d6a4673033ac19de0684069d034fc1a8c06be06c10344819dc0c924954849b009208922495d024ed12cc08fb02a02205d196e04720c5912cb095a049a498ac2a9813262f5e14be0618262708b221f5103d463709b383a312fb862b88eb84f7234a91a568ce6033a035d81b040d66031023249179e2eea179e062a09808ca68453036bc235411484a3c304c4e94297c0c30062044f7235d919cc34aa1dbe0400449724aa424d80490449124b5519cc0d42035901b10177492e446c1a1b091b0c86740675819d80d90069e06a512c182002192119248bcf05e9818a8194c8618031b018810d788ceb0352015b1109c2b1e125c869a069d0360825188c924497829780a808cb7149f0d0f468921a2919cc0ceb0677835d81b040d6706c7125f8949824ed11fc08fb040ba20d8158e15b2080088e204718205d1564084e0ad9129a461781a111a168d0e4673033ac19de06c4035e0361c94fc24b912f4097712770d0f43452339819de0d7606c1036380c4086484649231ac0cb4329a0d08920346872496519de0bcf06c38c92849722538129e0540452f832990c54466208008684069d034fc1a8c0d8203242324924fa8ceb03510359c17748bd30921856c8200224b91a240d8b049da25e81244894e04710238c0a808817452f82138194c856c43150ab282002218c10d4205e0ce48cea46772339819d60cef06bb036081b160d6a064922ee9179e062a03102186065341a111a168d0e4673033ac19de06b2036201af01b0e0bba4310232490c30062a194d0d1246758d678673033ac0d6406c4035e110e842701668563c2e9d17be48ae0800885f04330817825f01610086c0490456da1a190cec352a16a40adb46a32352919cc067603590361817748c5719250be20cc50414421609f684e5a27584fb4315832f433bc68141850133e277e174e89d245fb89cb8471893b82c2010d823f091ec15b709ff02808eab867586c282c210e483590bba85d3a48400bcc84dc04cb89cb85d3a2aec099c0aff42f609d284db09cb833f2340919cc0cef035901b101af6443a17748ce60d65062048d906c286378bba862b0c92825f010d823f091f312450aa6177504be021b0161023241df918e41e1223d6342e0b54086e0324213891a4686761b0d06a446758cff88f28d8382c20eb786730d8286c12339834c419d0356417e8517c36cd232e8d9e02df01c705d34366c1b8c251e1b3636fe192e86ca46cd236581b36071a0398045dc8b942e9d0bf40bf319af085311a70c9746e1a1b911b2c06d006fd01c681cc60a9345d3217490b7c460212e6117f4549a16f81bfe8ba643680e3a856d21af119d61a9219cc0ceb035901af017748c22188d04e213670ceb0d791084128f08a61f450c9746e301bf81c6e073008b92251d0ba4897305c702a4d198632ca114c1fa22318046a46d7a36cd1b2c0d9e06e181c708ba4366c0dfc2a4e0c20197a192e8daf46d9a36581b3c0dc3072f01c70128e8cb245c705d28429112e86a5a33bc3494366c6d9414d065942e9d15360a9e07d122df8174c912815fd0cd619650c9745c7025cc19648a93472f236586fd4366c71bc17490b7c0b8e1965094744b905d2871b81cc0201c2e9a174e8e3e072d01799192685fa192d0ba7464ba3068183c0f4f43d921ef1136c099602940298c13c489f74378236586f342c383f2428691bdc86f846cb0366c0ddc0de3027504ee85d3a262c1cee076403c703cb80ef88a0a0441841cd13968d9b0dd9040044972205d1276884b025e0464852d028c8511431e819268ba743962396d1b2c0d9e0365038ec1bb405e64853026ec09d0843a021f041485518af38200224b911160446118d10f81c270d6746758d8b864ba370c1b9c0e5e22150e5e46cb071a838d242651b2c0877043f90f586598cb2833924454868c343d21888ce6060b0305c827c2e9d0bd80bde192d0a5f13d710a021e70bba4563a42786b34251d1964890f053504ba820024014497433ac6754100110c4422a0c24311a13a640fe13c486cc1bc50400420403a7c879c274c4f7413484e1c1b3071b41b306f7c36580d941052170e12da21de8c170875a4288653431090c448c16066d8ca6860b90b6862381d401de6079c07cd01ff8218810d1086d219f91a048ce6067781ac80d880d7b21770400449724320102e88af0431011912162097b127706724675233b919cc0ceb0677835d81b160d6a2177092e421a042bc216224ee1a1e8d1243452339819d60cef06bb0359c1b1c10a006532336c2144062246178bba82600260c4a3c429864b4428c497412f008b0119212f60896119506de46dfa36581b360e5e071b840382e942e9d181e0c0b0bcd0ca312770cdb03080c46866d01860311419d06a1c24ad092c89120479041485d3a1c691c6e8d9606cd81b281c760dbf037601799092c8c0b084004e8821a0155056dc10d040bc33986ad4100115840b3742110ada86cb0dc3840ba35a919de33ba174e84de05fb81051083c274a184415e20c0c13a21b2c0d9b0365036fc08288912125707300807106886df81bb020d88496420f09cb86cd036fc0828848812570db206e3038dc08d488d342e922e9912e4095b128f052804cb040f11b360dc606ef0378c0dfc073002750403809dc8a934451814c84a3c3658365435d8621417b84e5c36681b7e092b424b2122008f010521bac8dda46cb036781b8606e004a3a2438495c27fc4f54297c0c3027be174e8d9a0376037ac0df00e3e04e5a274917ee05e645ed02869142c84780507226e820a42e9d1334099b02f3238ed1c7c8e3f46cb0366c0da00daf06e30367c11a68947445b0414864ba37180dcc06fe03980403815268a67029a0251d196488a3047702dfc4af4401064bc233d13e413ba1b340deb037c01051141c04780a151002102f0cdf06710cb28675233ac1a2424ee

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21970 26065 == pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21970 26065 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b26 : f 26 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b65 : f 65 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 52, 65, 78, 90, 99, 113, 121, 123, 131, 155, 169, 173, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| pos 26 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 65 ||| neg 77 ||| neg 84 ||| neg 86 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b45 b49 b56 b60 b61 b65 b77 b84 b86 b96 b103
