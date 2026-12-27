import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 13087318147) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 10939883651))) (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21442020302851) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 1122313)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 79791760605864921497911300) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 85221748859011)) (.fork (leaf 1155085) (leaf 42334217805837))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 119691183188128672001376388))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 25840603750407) (leaf 43432789794823)))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113811198713999))) (.fork (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)) (.fork (leaf 114908697059469) (leaf 1204243))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (.fork (leaf 100615582834823) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (leaf 48930482233353))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 14698127515) (leaf 12550627475))) (.fork (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (leaf 51129237069845)))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 86441664369572614550765582) (leaf 1318945))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528894341157)) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125905424130181) (leaf 126945623549545180858433668)))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125))) (.fork (.fork (leaf 130303739076749) (leaf 129363770408741611182047396)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (leaf 105015105872015))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 129968307114532419996565670) (leaf 1450033)))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 132504104607917)) (.fork (leaf 106114751733905) (leaf 132504104607913)))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 29140480991253) (leaf 64324987297813)))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (leaf 1515577))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 35737953443865))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 132990990575935767857922200))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 134804600693310393056346270) (leaf 4362592289)))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575905)) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (leaf 54430590853123))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 1613893) (leaf 46734412161093))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 55531042086981)) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (leaf 47833655336967)))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 56630151012359) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (.fork (leaf 1679437) (leaf 100344237589254090412032012)) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 44535523139655)) (.fork (leaf 131406606491847) (leaf 122609439662223)))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (leaf 101553901350691461298454544))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (leaf 51132995624981))) (.fork (.fork (leaf 46734814781461) (leaf 64327135158293)) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134704738771141) (leaf 121510330671253))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 65427317907539)) (.fork (leaf 65426781003799) (leaf 65427317907479)))) (.fork (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 1777753) (leaf 66526426882133)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 66526426882073) (leaf 66526426865689))) (.fork (.fork (leaf 66526426767385) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 142662397308512430458568856))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (leaf 140202833862863)))))) (.fork (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (.fork (leaf 64328209031205) (leaf 130307766132963)) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 65427854876711) (leaf 128108608643239))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 1925227))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 139104396091621) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 148706731317236538923385004)) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (leaf 140203907735783)))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (leaf 149916247450678124873580752)))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 138005152948451) (leaf 138005018599635))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 2023543)))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 65427854778423) (leaf 140204310323383)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 2039929)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905641107641) (leaf 152334099125940578825339064)))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (.fork (leaf 17114816755) (leaf 17114816747)) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 2072701) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (leaf 139105067245789)))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (.fork (leaf 2089087) (leaf 70927023825015)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (leaf 70926889590849))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4210951))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4309257)) (.fork (leaf 4227349) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (leaf 4243741))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (leaf 4325663))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 4210995)) (.fork (leaf 4243763) (leaf 4276531))) (.fork (.fork (leaf 4325683) (leaf 4358451)) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4276535))) (.fork (.fork (leaf 4292929) (leaf 4243781)) (.fork (leaf 4227401) (leaf 4309321))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4227409) (leaf 4292945)) (.fork (leaf 4211027) (leaf 4243795)))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4342099) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (leaf 4276567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211043)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4211055)) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4260223) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (leaf 4456855))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4424101)) (.fork (leaf 4440485) (leaf 4555175))))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (leaf 4407731))) (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473273)) (.fork (leaf 4424125) (leaf 4440509))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4424133))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4538823)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (.fork (leaf 4407759) (leaf 4407763)) (.fork (leaf 4424149) (leaf 4440533))) (.fork (.fork (leaf 4456921) (leaf 4473305)) (.fork (leaf 4424157) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4456927) (leaf 4489695))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4407799) (leaf 4424185)))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (leaf 4407803))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (leaf 4440573))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (leaf 1531915))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (leaf 14227767307))) (.fork (.fork (leaf 1794059) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 113259361976336) (leaf 116557896908816))))) (.fork (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (leaf 9664552976))) (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 1335315) (leaf 1204259))) (.fork (.fork (leaf 1335443) (leaf 11275493416)) (.fork (leaf 11543085075) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (.fork (leaf 1532051) (leaf 1597459)) (.fork (leaf 1204291) (leaf 1597587))) (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (leaf 1794067))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 92369177608216)))))) (.fork (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 98966247473176)) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (leaf 113259898847256)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (leaf 10201489432))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11275624488)) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (leaf 14227767331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 1794083)) (.fork (leaf 1335387) (leaf 1794211))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1990691) (leaf 1335411))) (.fork (.fork (leaf 1990819) (leaf 98967321215016)) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 13087604776)) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (.fork (leaf 123156577386536) (leaf 15771959336)) (.fork (leaf 131952670539816) (leaf 16308830248)))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 12550766636)) (.fork (leaf 13087637548) (leaf 123156845821996))) (.fork (.fork (leaf 131952938975276) (leaf 98967723868206)) (.fork (leaf 12550783022) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 131953073193006) (leaf 100067638165556))) (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 13087703092) (leaf 113261777895476)))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 12080341044)) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (leaf 12080537652))))) (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 12214558774)))) (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (leaf 131953610063926))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (leaf 1597499))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (.fork (leaf 16107659376) (leaf 1990715)) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (leaf 1794115))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 1990723)) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 123159127523406)) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (.fork (leaf 16309190740) (leaf 15033172059)) (.fork (leaf 15034179680) (leaf 1925211))) (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (leaf 16107921520))))) (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (leaf 15033262176))) (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (leaf 1925235))) (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff8c0610a6c053708d626f61602484b915a38c08c0b141c8a0ffc3018429b014dc23589bd85809212e4568e2eb602c5076e975621ff81ffc0fff02270c00839943ff8601807f403fb86f6059e2b8a25d682f0517f70c0045ffa85331756215940ffc0fff02b2073583ff03ffc0fb8aeb60e5b07fe07ff8bfd00e48072b039881cd00e6aafd05dad07fe175b01e240f9807f917f32fea83ff03ffc0ffaaeb60e6f07fe07ff8bd245dac1cd60ffc046e17efabad80ffa078903ee2f4983ff03ffc0e48072b039681cc40e680735439b818d05fa0853302848bab1577065a25e02056417482137009ba2f9617d306491080085a64304a15602a828693434aa1a5d0d348694034b01a600d3606a4036581b480dc806f2151da1bc40d5406fd0376011e14e2e0610138e81044208005e742f2a16a00b8205450aa32f500a8181215080086a8435521a500d3006a4036901bac08f4904009e521555084c4ff65edcaf501785a1a500d2606ce03748100120802f87023d248c908ba06e65162040f8200216990c1285580352a1a990d4eabcb034b01a600d3206ef037301bd00daa05a442d1a4f29212085990213015350c5405a802ed05e797a921a500d2606e902d3218250ab01541023ca1a950d4c86a755e581a580d300699037781b980de806d502d22168d5d6485990315041000aaa9d0c0bcf06a4037219bb823a015905d2084dd0aa0a1a4d0d28bb120ffc2eb603f78bc045e12aefa426d81594086c2f240c922bcd90d268697434a01a600d4806e4035528698200212150d5086a9434a01a580d4806d2037201a7c08f485a34b05a1001080a041602262157c2a9410015e168694034981a785e2204794352a1a9d57960696034c81b300daa044c4212810140b4c85582a4f04005786aaf2c084611320800ab5908f506a40372123283ff01db9581284de59b907fe07ff81d655d6c1c860ffc2ee5575b0bbe40edcac09426f2cf182b2aeac977921a910d4c8694034c01b980aca741a0800aeec0849811e908f2845f2c170693434ba1a500d3006e403550159500241ff81ffe0735576b2bb490ac82e90426e8bb050b30191a0a81855042080ac91306b0fff03912b21909beb3c60ac82e90426e8bb050b30191a0a818550408f4983542b981aa10aaa86940da5069c03520af3423d416910dc886e5437321a500d2c0698035401a740d4c2bcd306b04e002b3aeac8de5869f175641681334e86e142cc81a500dc816920b4c860943ff03ff81ffe2e9042d6816b80b5e0619030d01c640eae07f943fa21cd10c680496084ea1bc90d280693160901e55568e076d484981628c13c3ff81ffe2e77429c0ac745cfe07f703a981e140f8e07d703f501cc95c50a6d04c64a12489e841ff81ffe049615dda1cb40e6a873716092c8696ce0b7a85c50adf317092b8740c682e601735a1df00f822c140f210fff17330b98d0e962e5d0e5b0fff039e0b9743924b0505822873d5cbb078303ea8b0503c9c10010b4cae32571d212680936049c0203810280b140436170e214c40a082e3b0242ab7990d5086a9435621a500d2c069b035b81b900de4069f035d01bf8099aaa2b538baa8d4579c113222e454a2080085a6571aa14f00a7ab01e58282d0a02c52cf597100b039568e07911390a41010dd8869b034d05b85713cb2116fc4b7cc5c24ae1d1607218d0568e07915c3d077155a3875e95822a4e970a84008200211b85bf0adf31709218d05c22840b02060b05038541ff96fb410010b4cadf502002169958f2858a16030b3c9090a849a024d81270080e040a03542b7995a12869415e58af380d4006b7035e8b7c0c0fc3ff80f0aadd20f12b5320a78053d22b505a642d8016c560ac10010b4c849a024e012740b14b3e65bc6871203a581f7d66e415600888907b0d391bab03ff03ffc5b5e2db256ee0b5dc39ac16990c1287fe16d9a16c40bd60617030c01c740eb4075c03c501f340fba07f003fd016a80c2207fd56daa10dc0b9c058a02c281dc10fd0850116de214180a0607b0507887bd963e06a315b6e0558037710b4834a0b17562ac10dc0b9cb0865824b1e61ffc07f703a9acdc87ff03ffc0a6a1013564181bed0dfa8694034c01ac00d2e06eb16cf81d4c0f0a2c7e0e6507fe031a01d6566e410010ffc057e16ae2b5b55b22840e038401e250f180634582507fe07ff8b6140ffa071b03ac81f300fb807ef039aa6ab80b041dba080085a6431a0b5e90a78053d038901d2c0f8207d503efac928dd583ffc5aec07375825060956092185c0c30075c16b7816083b841424086aae060ffc0ffe07ff81fd50fee071603a981e140f8e07d703f501cc9355c076b56aeaabb4809c16056464b4fc5ab22c8456e90fff16a6218d05aa0871203a581f040faa2d490e5b0fff160a01c950e14b5060ffc07fd03ee2c0d8200216995a82853c029e81e45568e2c070ecd2c1403cbad0f8200216990ffc0ffe07ff810380934049b024e01c200e78077c03c181e150f12878c0203810280e488771431a0ad1c0ebc8436168d8b018090a86a8434a01a900dc819de423d2168d5a12855f299f050402bf81e015a20abcb15e70a5f5090a8694022f01a888b5c45808becb4285828073d167a816083afcb0503c7c1108090a86a84354a1ab10d280696034d81adc0dc806f2034f81ae80dfc2a2b551a844c828c0133509da8460546f167a0b67a13f83c6cb018b2c416990ffc0ffe07ff8b39d0b5c071903fca1fd159ba1cd2080087fe07ff03ffc37562cdc420681d4d0eb28721431a2c8d82a703ff81ffe2ccb03c281f5c0e64ac8c429a8404d0df686fd434a01a600d6006970375ac7e83ff03ffc597285350809a18d00df686fd43c481f700e6a8694034c010dc0d60069703758b0588f6c1ff81ffe2cb503ee2c90965981591609410010b4c8fff029e014f40f8207d50204016ac0e5a8567024b01738086e0553436921b4d0da88694034b01a600d5006e1034e81bbc0dcc06f402f5217a50ab010b302222b1e90634173953dc6094375c1cd5092c056558f30565582507fe07ff03ffc0fea873242b323e587ff8ad1c392c3ff963fc1ff81ffc07fd431a07f795a387948b6e063248f6c1aa934f047ce091873360ffc0fff03fe01c680e36075803ac81e200f1207cb03e601f6c0fdc07ef03fc01cd5581a9aae03b72b0910afc2c5f427d81ff80b0a2c1c0fcd043702c2ac5a834981b84207ab12a58b085cc325b11f3161b8b13858a08693434a01b905850168a584e10530b452c42434a01a4c0dc206094f5b012150b4098e60245818b032501302080086b003630130509808424020a0121530e8848b026985398200216990ab019e90cf8a1a500d6006cb03690b0a0098285a2420a0157c4af8154e208842620dcc8698035911ed821b863ec582c147014bea1a500d262c1720a907fe02830140c0f5ca0f10f772984080105cc31e7079755a38aff95e0415391f2c3ffc0e4aab4758152bc00ebf07fe03cb2b02457f0af020ffc2b470f2d043622b51150486321a9957960698036401b98505616920c12abf8430b818600e3e075c57711bab03ff03ffc57ca85350809a18d00df686fe43ac81f300fde0735434a01a6c330812500356048a8242c1ff81ffe2bd915e8a14300e9007cc4395a16282cf416cf427e87a587ff81d440f8807314c792162833ca84fb2cc70fff15e201c855dc4a28c304c15602dc4110e0d4886a6434a01a600d5006fb0373271d95dc21ff80e8e272c0eb3076a03b201d980e0a073957710fff024a8125839141ff81ffe2bb003b721dc00e44863402b2294983ff03ffc57180720039181ca80e580730039981cd50e6c07370380818d00ac8058a13ed8a4c90dd286eb434a01a600a0006a4037201aa80b4885a342cd8a1a50a080507131aa1ca50e5084862aef056515be810d80b142b82429a8404d2fbe86fb492812c295bf8598c2542415209f6152e4c6b063402c50ade109f6152f4c6b166302d2210d82542414e0ffc0ffe07ff81fd50fee071603a981f1c0fae07ea039921dad09282b58429a8404d0df686fd437f21a500d30069b034b81ab0212604854918122a822e960b82b309b41086c10404374a1bad0dd88694034c01a6c0d4806aa034d0121509121230128a847783ff03ff81ffe04ff158ca14e00a6c2b1d159701fd00fea87f703a981e140f8e07d703f501cc909240485435521a600dd60566082026d083ff03ffc092c0493039081c900e56072d039881cd00e6a87370242a1aa90d3006eb02b2293287ff03ffc0e0484960e2d1bab03ff03ff81ffe2b0342010100c0e028703038301c3c0e200714038aa1c600e34871d0270018d00ace288f54a4104083ff03ff81ffe2ace03f981fd00fea87f603fb81d480ea6078403c281f180f8e07d603eb81fa40fd407324dec09b99570c10010df686fd434a01a600da40697037585b84208013ca4b06055582c103ff8380a273f137281ee53070a70742810136809b2079b43d0a146035aa9013437f21a6c0d5842ce080087fe07ff8aa710b18074f03a881e040f0607c403e981f540fd807ed03f7a1fc40fe40731431a0159c09c018f2437221b950dcc86e7434a01a580d300699034981ba40d9806d4037a8aa89084e1a184220841005542840f42c281128d854aa7c2dc210404f5d057e02c2874203f1c1ff81ffe2a6c429d01d240e96077d03df81f040fa807da03ee21f780e5a863402b3813804dcc29ad03e8a16084e7e27550dd7870140f6887a65383a140809b404d903cd2a8683cfc18250aa286d2436a21a500d3006a8037d81b980de805a442d1a9c740bd2a7190bd507fe07ff8a9310a18074603a401de80ef807c003e281f240f9407cc43e701f3c0e569bd3031a0159c4dcc2a54152725b8554a41a4e208086e9434a09cfc4eaa06c633d104005368a5d383ff03ffc54248497039d01cf00ef6077e03c101e1c0f12878b039226f3c0c68056713732a2982ac01b780dc8059a0b4906e4022127178304aa8bd0bcc05e30266a146830dc18250bd084d642ec181c82f529ca82f4c9cfc0b04284303bca70140f00a6e513aa89c1d0eee84da026c814080ee68775428c0148c0a7286c6436521a500d3606e83a0f07fe07ff8a7c5089e073b03a381d280ea0075603ab81d650eb6075c0390a18d00ace04e002c106ebc355e273f13aa870140e8a87435383aa4c90a0404da026c81ba50e7ea9cf0e8307fe07ff8a7340e400723039501cb00e600733039a01cd50e6c0737031a09b981ffe27550394215901ffe273f02c106ebc0e529c05028109c1d09ae04da026c8a4c90e4c87274374a14600a4664be0aca07fe14d62404d0c680631037da1bf50dfc87fc03ac01e200f9607db03f701fe00d280698034d81b900d2e06ac14d9a15f80b0a28430fcd103d14d7a4210212a16860ffc07e642c1a84382a70a6a40b04a6960ffc078603c421e294c44a5e1533a85eb03ad01f340fba07f003fd269483ff0a6650eaa29880eb1299342e781f200fb207eb03fda69483ff0a62c531ea9880fb707fe0d57aa62553101f2e0ffc29880fdd29874270294983ff01ff00ff06ebe52f8040f420021b990d3006d4020a855583721054820021b990d3006d421fd047b547b2138052d084500228811f008fa075403aa81d6808e2a9324c7da16143a021d3608f6a95b43df01f480fb007d903ee8a4c931f6858503e827404269ca2560c10a94f42f5818300c1a060e03fd8a4c931f6858503f3aa294e824a4b85262294a149ca1fad4a4c1f20526486e9437521bad24300694034b01a600dc806ee037901b880d540485422101230d46c6ec10b9e29324c7da16140fcaa8a508091040513707cd03f801fe8dd8410605246292943e681fe948f41001524c87c852410400548f2173d490410010fd607f0144da487c8204a43d095e041e13b2811c90c868646431b018f80d16068a0dc2067cd0c0a85f9400726d513b28a42d4e9c47d2380a04671384211c90a5606434322219150c8c8636031c018f00c7c068b03288195c0d14113b425da18150be2128e0ffc07fc03ac01f2c0fb607ee03fc09d9451b41bb04de301eed4ed604bc425da5d2c09ae04da029581e890f38a8c803d729d38352e8473431b0139c9a14a2e8518c04724239a11a00ffc07bb43ff070144e109737026b8136809b21fb403ce21e890f5c851802811ad582d2a190d0c8c99570ccc818d80c7c0652034581a28096885be33e705a543ff012ac095e041e0de301e893592047243dda136c0b4e864553a7018f00f5c86570281060e80f38851835ab06354deda710835421ab10d28069b037201bf80b489bfc0b470fff14498a23d0e0e073b144287238d4f05cdd384c3ffc0e22074a1442872c87ff8a229087207014381a88587ff8a2110e3c075b039b21259390c3ffc4f420720039081ca80e6007330381014001ffe28670393299304e4c28744249848587ff8a1c50afca1361ffe286a0391216081ffe28431002072f823728688919048593eda82787ff8131409b4284b42478a1650afc285c03912a1694fb69ebe353c846f34e1057f0e5f284e07ff8a14c0e44a7db13d728278d4f219250c7406390d57a76587ff8a1180b0a1cbe1ffe281d0397aa1090afc0fff02c501c894d287422502e283602bf83ffc3a10072253ed8a0e44f5c769e1ffe05040cdb07298213815fc4f5c28274d57a18d50c72863d431b018e80c7c9c820c128599024684220cd3c3ffc0e448fff0ed3a98d50a080507024301ca52b501ca24fb4857e140b89ebd1ffe05824fb9040047ff814c00a6405340249812150d5086a9435521ab10d280696034c01a6c0d5a06bd036901bb80de406c0037881a5c0d7806eb037f017a90bd293030b88817483326170e4393a6464084e27dd13f481ca14c7684ee420881391081e84210211262a824f81450097aa6e4432a219590a400636031d01a2c0cd81b840a5b27b3080107224a9f154187ff89ec8344019b60394a67300e50850202c2815384f96153e13d7a55044da81c8a08008fff029901254092607224242a11cd0d5086aa422b81a500d3006ad035e81b480ddc06f20375817a90bd299930b87213c508246f82084e058513d2874d10dc886e64373a1a500d300699037481b500dea7d2e09260485435427d403554125837562721422781d1c0ea007561396a13fc4e7426e602d2a16084eca278053b589e090c8686444323218d80c70063e034081a2c0ca2068a0dc2067cd0c0a85b4378104724dd7991f8e8409dac097a84bb426d01cfd4e4c05a342cd89dc90c6c0643023921078dd8418d40cec067d0202215a0083c041f0af50654432ba18d80c7806350322992082d2a14b00a541a9e4f10a191d0c928636031d019500d0c0682025ea12f10c0885b43383058213a706ebc380a27074202214a88fa416950c1086434323218d80c7c0681034581a283708181a0cf9a18150c1e85f822fd05820234070144e109957323d057e139b016143a101d3a355e8635431ca18f50b0a0636031d018f84e401d3a0e72858a139396578304a16912114168e09fa5b3e0dc886e7434a01a640dea99a2089a9b4e0d0c068d034219f08304a16910b46859f208b0620031519a78304a15600b48862002cd241e90d281b7a08f68635431ca18d80c740643032499278c92847f8dd7816954de81a9e0c902190d0c8a8646431b018f00c7c068b032b81a28370804bc4cf9a44d40c0a85be400705a54323a19290c6c063e032a01a180d1e04bc4cf9a44ed370805be08a106058d57a1608dd7c11ed093e05140ba4a54510ca886554ca4066700c6c0638023fa19600cb8043f307b04da0d101a738200290cd080a98a60ffc0ffe07ff81fcc0fe807f543fb01c540e2c075203a981e100f8c07d603f481cc94d0c848f0298014c80a680494024901dad090a86a84354a1aa90d58a64c034a01a580d30069b03cda1ac00d7a06d2037701bc80d8006f1034b81bac0dfc050102f5217a5260617110cc981e85323204d8134381e512dc2170e42bf09a4d08506ec20b4c8ffe0c1c266d8344004724239a1ee508c60457027ca76f8278c5b70ee0c3ff84c9ea67e5340814043b5c3ff8355c05000f290ffe133581dad355c265242158424d2f080693434aa1a5d39c20694034b01a600de4069f037e86e4c2f4c99544ccc8581378306e9037da64391f2899490864042d0b70a1a4d0d2e869a4e7081a500d30069b037901bf40dd805e94b88987482138994447ca04404af711eb42c21baf820029905080a8b5a0d5086aa435621a500d30069b037901bac0dfc05ea4eeb85e99199212150d5086940379098e531a413c14bf213c639c21218081ea5f74981c14bccbdc12150d5286aa435621a580d30069b034f81bac0dfc6e4e0a0413e60b4ca5fa5309817a50b82232d4240898710b0a054402aaa1b490ac08cae0ac0054d436721b410d280698036f01b900dc69806080086f24379a1bd10dea8694034b01a600d3206e1036f81b500dce0440020a815550b0a107c4304a15600c26061602cd016890abe16824bbe97e20a04139208008440020a811040aa686d24369a1b510d280696034c01aa00dc206df037781b980de805e94242a18250ab0061302cd016890ac24c7e0c12858502aa21b490da88694034c01b840dcc06f402d1a40ac2f4c10010c128ffe12bda14400a220512028981c3c0e8c077a03e001f1d0902079052c9296d90b0a22bb0207a96dc0aa886d4434c01bd00bd2844502eda5a98212840092cb817a50bb604004222896a4081e8693434a01b4822281d2142b0111f820021060084a044a02248108c08481d2143cf21a5009b206bf03780646409f407b242550147494bc10010de4a570434a01a4ca14c10010b4c855802f521bc90de686f4434a01a580d300693034e81ae00d9806d40207a10940888855442a9a13350b0a05bc0a8b0ffe121981fcc0fec071503a901e100f8c07d603f4895983ca416990ab006f3437a21a580d3006cc036a0154d0b721516080085a64304a3ff80ab024eb437921bcd0de886f5434a01a580d300699034981aa00d7606bf037481bb40df6069d035701af80d9806ff036081b500dba06f903648103d0830043e08598109408920423021201e6d0888855442a9a1e85213204da0245812240afc25154237013fc4a3605395292a15c80a8605b24253813c40f56a4f64304a18ac0c5217120b4c860942ac0162d0a8a85b902dd8188c0c0e86290c370ffe0297893c40f56849f028a251387ff04cf83b5c16990c10860947ff0156008dc24ff02c5a15150c0c050502d9816e40f728623028e8186d4882862402ea982482d3218250ae4058702a1890f10a1685b242ff8186d0c380623523e81748b99c14200a0e058b42b90150c094e90ea0bd485e942e90176c48688418116b212180894040042d323ff80ab007e1525f21a500d7a06d20377040e0223e843e024581224088404450212811240b72111443cda664c0aa887a142ed213680afc0588030e01dad0a02247d0b9981ead48e813c61ffc0693035d81afc0dd206f0037d8775c2e22079b4c8c81e8509b412300c73010f8091604890222891ec4896a46e4272815a84946076b42c412a78304a3ff809fe245603dca13e50a38062b02f2a186d0b7a061c030f091650d2c06d30b87215f848fa247f0265214a449042485431b0191c0c981e86480ba1670247419080c86045c08e1047b423286a9c23fc1695094042aa0cb692e00cb90ffe027d814bc48e804e303d5a13e9223c3ff809ca0502028381ee548ac1dae489684e5123524cf8953c18251ffc076b427f891580f7284f943158186d0c3c2459434b01b4c0db806f80b87245242c5c1ab80d7c1be009e304aa028e811a009a29b9203302405d353c063c02ce8193c24743ff809c607ab427c0127c0a2807b94265212a80a3a445a1ffc076b423407ad5087c63d20b10058747cf050202840141c09c8058b423084f0917e840082002169935b024260207a1a4d0d2a9ce1034a01a580de41d214367937f820021128084a0423021208b593a42848b022101224091806940d67a1aec0d7e06e10374816280b12240a02a9a1b4d0da88696034c01bbc0dcc06f4351b05a651ff817a90bd290f242dc81b310b64869602ef81b94c58416990c1285580379a1bd10dea8696034c01a640d7c06cc036081b9c0a8a85a242dd816f00b4099a34314018b047ce8502027204f08285a138c27d410010b4c860947ff03ffc097205ce11e3a16bc0ba005d1030c818680eae05a903fa21cd1213a8437037921bd137168694034c013940d5006b20c54812fd08488cca0c128ffe07ff88db846bc850c0288014440e1e074603a401de80ef807c003e281f1d0f9207ce02408184c0c2c072b424b010dc26d8076449b3213ec0a06050603d921e9547208582020021104082a0413119201f0d0b0a0555436921b4d0da88694034b01a600db206db037781bd00ad205744cc985ea820028e110d2806d20379074850bd2856002128447d081e855045770400434981b84081e840042ac01128084a1dd502d00168d0b44858502cd21b7d0dc08696034c01b4c0de606cd08790553820023ff81ffe075103c181fa90e628496021b863c9343086e4434a01a4c3baa844a20390ffe07ff889800fe607f6038a81d480ea6078403c281f180fac07e90399210dc469285340249012150d50a1fd0d55040047ff06ab8353a076b428088ad10a06050603dca1ead0b0422c7519121014464807e442a208cc9465a0553436928c1483dc17a50de48694035405ec0242c16990b828ca60d2806ce0a9b044002b0012150a9a90b50d53045a02fb1e26916b21218460a0ffe023408c600884079b428a010f9181c10010de486f3437a21a500d2c0698034981ab80d6406dd0207a162d084a042402210154d097e8543095106d24c1022c08200217a90bd285d202ed88bd0081e8697434d273840d30069b0c3a21bf40dd85c46080085a647ff01060084a04240225011240aa687e143d0a16e409b022d8434a01ba40b6485bd02ef8745d0c3822dc42ce84f942024405d3f680647431b1eb0835681ac0b93c1560090a86a8435521ab10d280698034d81a700de406eb037f017a90bd29dd708891470115d88b0c242c1098a0f410012e1a1706436a21a600de805ea4b9285e98349a1a690d28069b036901bc80dd87d2e1ffc1a8c4d7e06e1435081365091b017480f3687e142f4a10f8088a05db114f215f84544970d090b1dc14b8721ad10d361b5a080085a64304218251ffc048542430122c08800539428e018ac09aa07a14c73061d109b004c0420c010940d6086b1435a2745d0d280696034d818700bac06c4037481b300dac05b242932154d0b7a04f2029f043c931be856a031c019200ce60677034001a30202e9a9e02b4016580c1e846502cf0156d0ab885f90247215740af290a20c9d040042d323ffc4484849a024d81cf0081405ac039221258086e04bf435821ac50d6486b4434a01a580d30069b035401b380d9806e6037a01b58400805e9487919f5820023ffc41dc844f022a0115408ac0703039d81d1c0e94075003ab01d6c09000721424b010dc44568501027f01ce50b14595e43be222742c108891112c1ce50b145b3e0c0287e20c1085090281814180e72874543a1a83d408d005fd03a7216140b4885a342cb8166c4408220a43120167c0c1e874c42f9880bc40688458420f06094cd3a186d39a886fb4dec9b9e834621a350c70063a033f019e00ad015ee0d280698035801bc80dd682da0c12a1e003a7216140b4885a342cb887950b3e062a02f4a1bcd0de899a3434b01a600d3a06b20c4804c18304a669d3274861b485186f282b521de8ca51dd5823da1821432685f002fa017c80bec1f6a03a1a86dd0c6c06430343086f426c204704239211640ada1b29420e010640af8867e433fa18e00c74064803460193808fe860f42cf20a082328119c400a21b809a710778248a18c82d2a18210cfa0681034581a440b4e9b840307a86780e98859c02a4017700afa86264234014700a42074543a0a12d4098084f64cdd06b0822581d050a4205dd03132166c0b449bf14df501bcd34b613be4306846710028862c353c113e032186ca4239c191d0c948636031f019ec0d0c068f1006a029823da1695408e84591098a17dc0bfa05fb02fc81d1542ba868b434621a350d1e8636031c018e80c7c0643033d819340c7206820325010110b4e9a9e023fa150408e4841910a7812390b36057502d1216482b7411ed3708214749a1218d80c6a0647032601011353c047f42ce8111c091c851c0290013dd0e8286bf425a81a500d6013020e989ce10e7da6ca5088a044b020d81d05427a86362685047b43ff0191c0cb0065d0342811fd0bbc05200268a134909b0130a0ffc0ffe07ff880bc420e074c4e70873ed3652843e020e0846437080602434321a1d0d108636031c018e80ce0067d0339819d508641ff81ffc0fff0345a1a310d1c8636031c018f00ce40674033f019c40ac6057c42ab015ac0ad8156608f69f06431b01a180c04852c0dc2211c90d18868f4d94a18e00c7c0549033f019280afa859d08ff0503028301d150e86846802fb01169023c8381092605340242a1aa10d548694034c01ac00de406970375817a93a1677061ffe1da510612109c08701d0b421b81a4d0d2e8720039181ca80e580730039981cd80e020722434a01a600dc806aa100201cbd0a0205833a11060942ac017690c406a361ffe1dbc0eea8766c3a68204f039501cc00e6c07224397a160105ac77042f543ffc409aa04f039001c8c0e580733038081cb90e5ea028104fa17d00be41f6a10510740408e0934e353d056d08569bb28291048e902ba8228405e04590f83218d80d0c0602429606e1108e4868c4347a6ca508380638031f019f80c94057d42ce906987ff817f40e52850309ac880100e5e845a022c81ca140d28636032181a1840f0864a431f01a3d03543ffc353c1069423921674365284190242a146440d4868c431c0193440ba123a370818161ffe063503238193008089a9e0834a1674088e04854247214640a380520029ca1c9d0d9084b526c50fff1023880d10e5e85fd0394a140c26b280123b64850340910fff039127e553b6484f202831f4982d2a1821406885fb02fc880d90c6c0647034081a2c353c05a74307a11c10a8205930c8e0644832187884238480bc08e0852c0d4f265603014190d0c8c8636031f01a2c0d141b840c050fff0ff7080893eac85060ed91f5387ff86f1c3f2a9db20394a4d6408ca0467100201cbd400a20080d5f88034227a863603200190c0d0c060242961fef82bb015c10ade854102c99f6a82fa017c83ed47ff608b26b060b0a67660b4a8608434081a2c0b4e85f10c1f047b4ffba18d80c8e047f4243048587ff819000c8606860ff886a78ff7c19290c7c7ea6085411ce09ca1f560fad27e5508f6860842328119c3f681fbf42fd817e43fb41fd8428a8145808fe860f4325218f8347c17d40be67daa08f685a5430427f150c6c0647033081a040d16047f42710169d3708060f42752174c0b2a06684b68061d87ff819000ccc04ea4271210a8d8247ec43f6485f60fd3019980d0c04ea430121389370898aa0cc7047b422c101b8fcb1fa8823da145408fe86474325218d80c7c0686034799f38fcf848490c6c0661034581388370804ea4961860282fa817cc3efa1f834271018d80ca00666025104e8828a1f9287ff81c893eae1d8a08ce1f600fb4217d40be61f6a0fc1a18d80c8604044d94818e508e6863a03249a9e82d2a18210cec067d034081a2cfb7c16950c1086624331a19910cca8638031d018f00c7c067e034681a0c0cf4060f42d3a15a00b3805480af305a548ee0608889f019983e6084ec42bc015dc0942120e0809113d431b0199836a484e24d949b0487ff81cb90f6a85033b650fff027907d4808d01c8a355c1f493b650694034c01b480de406eb02f525c382f4c6b603db0075d039c01db00e08076903b281dbc0ec6076743b0a1da10ec485f602bf817f43dda0760428a07ca108d4046b0f95844f80ccc04ec4250842b435f6101208b60404480c9043821f011ed3e3285270294014780c0486864343a18d80c7006470325811fd08b66d463dfc845b0f7307c190c6c065b0343018090a561b84434621a390c70063c03350196809e884c3027304c6823da18d40c8e067d0202211fd0a92059d0afb05a54909218d80c6a0669034081a2c09ea9b84030121a1d0c7006670276212840b4e84b208091b2602f5217a53d368694037481beceebc7b6d0c6c0686030126e110d18868d431c018e80cd406393db30635033484d8c20247a9d0de48694034981aa020a89b2602bf07ad83d821e7b423da10f00e2e071c0385a1c350e1c8713428a011a008b41b713645047b4304214340a1c050f03e121e910f629ae1022d011a0d734642c200416950cd2068102d3a17f8f3e416950c86065b023821329353c84a10324a475c2d3c18250bd485e942e90176c3d3686940f45a15f80b4885a343101ae28200216990d6006d2088a0154d223e8414021281704097e854d426a012e10da2869b0d5f06e9037d85c443bae1e663cf705a542d3218210c12868103458169d0c1e85b3030e13ab825884f58f1a079dc3cec9e5c0e9b1e500fc51e734f21279c03d8c1f080fce07e53c3d047b4304279090a1c050f0d70811a00bfa0603484f84f4823da10e80876043c0385a1c350e1c870c428a01474d74c11ed08a00451022901cf90e80874243a2214740bfa051402fb1ae5823da18210b1a058e02c786e0d3648845a02fb011a00bfa056f42bda44cc33dc78fc0f7407bc3c3d046802fe878e40f5807af0efa1df7822d017d83c4206034dd4047082d2a12600932077f43ba21dc90eec87784234011680a28051d0279a6b8cda94655c3c420473423821198d94c14b0353c99580c0b1df40f0881f810fa007a843db211a00bfa1ad40dee815a02324154f0af91e0803d1a1e6108b405f6028a06c10382204e209d5046802fe86d4008e486434323218d80c7c0661033481a2c0d141b84030126d110bec051d0f3b05a54e84214ecef1416953bdc853b03e821ecd08d0778a3652841a020e0106c3bc407b643d0217f40a3a119202be2653427ac11ed269c1d010d4f011c108b2045a023fa1e9d32d4859d238105a649d686098200216990dc886e5437321b9d0d280696034c01a640d9c06e9036601b500dea05ea42f4a5c390b0a10f2224505a642602130534ec05ba0b650fff027d876d932461baa027e072987ff8769c3b6405010e4506094d42048d80bd284854d84a18ac09aa048c0c7306cb02d1416282d9475f21ffe194a0e708742c3a681d99427d86f080a02072242c505b28ebf43ffc3aca86f24379a1bd1321c0694034b01a600e400723039501cb00e600733039b01c040e5e86e9036601a980d6406d40ebf01c890b001d7b3a11050902c5048c8a15410010b4c85580eb88103d0a98055342a2a16f0084812fe3652841a0eb6875ac260c10013a4a169a1ffe0506039424d383a02045a36e50fff0dcf06e810bd485e94e7101c990d2805db02f1017900e400723039501cb00e600733039b01c040e5e86b0036901c9d0afe04d80e9c81c893a109d3c4e96a6ca50a06041a020d810640e5285fd028e813d509a2913f0cd704004207a1530e90c18250a12058a0c9d218802d2416143a0e85a442d1a1a500b3006f2281904004304a13053274841703100154d0abc168a094c041702d92152c2a9c16990ab006cb036901bc80aa6855442f5216e40b0a15160b4c860942ac0186d0df68694036901bb80de4055342f5216e42ed410010868042f081f1baf3a09058502d22166083d44d38353c19204321a19190c6c063e034581a289a44100139d29b9e437921a500d50103d422781cec0e8e074a03a801d580eb604060240072d439981cf639b4190e02f4a1788207a85610a0a05a289b0103d8349a1a5d0d348694034c01a6c0de46aa20800855802030120039a49c92391d060942cf9bf78dfd86e810bd286940372015842d141825373c9c8d037921bcd0dea8694034b01a640df606ff0373816890b3e061b430e017600a3406234dd7817c02b6e192137fb194a0e4c26e790de486f3437a21a500d2c0698037d81b300dfe06d40e46816910b0a05a64304a15600b44859f030da10dc0bb0051a0311a157c0aa685bb0a8b05580e4a21a5037f46e820ab0069c0889059702c28168d37ec715237f46fc60ab01b9e437921bcd0dea8694034b01a640d2606a8035a81b100dae06d8037b01bec0e0006b8035f01b7c0d9206e70dd58155c3882903d439d81d1c080085a64304a113c08a8045603a501d400eac075b0240071590a5e0503028301d150e869c5842cb8186d0bc4059f0316a15890b8618020e9c845a38331c5402259c4f8304a165c0b0a061b42cf85a38304a15600b34874e4df5018400bb01637029ca1d0d08b405f60d8207044e0bc18253870061b42cf8168d207a85580240016142cd410010c128610030e014680b3205d802cb81215089e0454022b01cec0e8e074a03a801d580eb6073d43a72702c0a72963703a1a11680bec1b040e088705d0a460745423406544238c13100a4c84cd42790127809c413ae0ccc8667431b018e00c8e064435d5044b026201d05099a84d9024f1c038d64a119c83fc6640097a87454adba14080bec1d0e08961d060b2e6f7a0ab006f3434b01a742224186d0df68694037701bc80ac266e60c1285580dd0217a90d280620036f059a8304a15600a5c06220cbb216690d2806df4dd021a58379c16990b74129e0b3e186e0c6a9962431b0190cb9bc1a5037941ff81ffc0fff03faa138039941ff81ffe07cc4270072b83ff03ffc0f1284e00e4907fe07ff81c0909c01c6e32d46f1208cc195708e5078e4281078d8d421bb18dde9bb082d2a1821374c169e0b4a85470233847a935921ad402a0014fc0b4e856802fd846482be46e50dd6410110c6a99784cb212dc8d569b85821e8400837226a08373419190c7c1a2a0bf005be0307a12f1097685f3323b06e9037d930382d3218250bd485e942ec0175c0bc405e0030da64dc2d9448608a645c44226419210c928638031d019a80cc604e109e705a64304a17400f2a87ad42831a8c890c1a9489b786088304a1e490f5285060db2a48d835189a840d84a64d8324605e94292012150c36848c02201b308d4f047087ff8100408549b4042fb019050bfa063c032281a2408e0852c0c0505060304a6c25246c1a8402f4a121509aa062b0220014990d8886c5434a01a580da41114034a840f488fc17d827541650244414b00a4e1a9e4323a19210c928636031c018e80d0c066a0331817f40c0484f442fb04e1823da10e80876070943872140c36129a840d7f26a310a38052302f4a17480e1885db35d305d602d1240a40ac205a0426024b14370c44f81ffe0640085506f2484a10b383c92140c3dbc11ed0c10843a023f01c250a060506038721c350bec046802fe8116808e28643432326b810c6c063e02ea81a2c0d14060f431706028879111f821b848d826ca0539424584858330a198d0c6c063a032181924d7541c250e1692362167047b4304218d50c6e8639431b018e00c740686033f01a340c04862e03178183d0b1c058f0af31a9e08e704d80850a4454264417f409d484f4484f0666831510a5828310858322219190c70063e032e01a280990852b0c0505850d67a1660d694148cd61419d9358e19e22a7c04854b70947082d221b910d280693037485b84d5ec1a050d048636031d0190c0c921a9e08e510210a73047b42339abe889f067b8232901b8200216990dc886e64373a67a40d280698034c81b380da806f509e5244842f4c10a0202410d499fc5b710d2e869a434c01a6c0dfa65de0c908649431c018e80cbc0639020221078083a134633c011ee0a141a840cb7067582db81704090b0635032386a4420246a100bd285e225a3047b4b6f011cd08b011fe263e168a0bd486f2437a21a500d300693035905b708f6c1bc90de88694034c01a4c0dd206b20b6e121183ff03ffc0e0485670e370698034b96dc82d3216fc0b8417a608f69a680cf0a16950c8e8649431b018e80ca80639034119c0823da10fc0a2e04910239211cd090e04590d1e269690ca88636031a991f834b06be82d2a182109789830020f010110c6a8637431ca18ed32900636031c018e80c78065b0329819f80cb2068d033c812d10986056802a4016f80990857942ea81670307c68e00978841e0ce5840483ff03ff81ffe0654432aa19590c6c0638031d019c00cda0673033a815580ac6055a42ea011ed087e04910239a121c08b205420ab305a54321a19150c6c063c031a81a040cae6702080085a64304a3ffc0ab0075103f6812080c2407314c7921b910dca86e64373a1a500d2c0698034c81a4c0d9c06e9034e81bbc0da806f50b7084100337285ea422221769080a041502d40154d0ac015360c10936f0c090693207b05a5430424f252682060f4312817e0cec4637037241e952c6685020f6507fe07ff81fbd2d9e1cc62e6e11fe0920049108ff0558034e01a900dc81232088910950b4905a742fa0605835421aa90d588694034c01a6c0de406f7037581bf8955466f4304416950c6a863d49e4a18d80c7c06540342060e8097885be0b4f183a025e242802d3c5bc50c1466d6246211e20d281afe213a05a642ac10b28cc7983082d2a5d252de28654432ba56dd0c5c0636031e017d40d02068902d3a17e0302418250b40861b4c3a86e28304a1bc90dea8694034c81b840d9246fe0c8e8636032a19218321a19150c6c063c031a8195cc90c16990c1285582265181e4304219510cae8636031e01a040d1606890c160183d0bf44ece0ffc0fff0809a18d00dfa873543b721a600d2e424e0a080507028495158c9605a5837613038304a15600d8c06de0379014e50b3486210bd50693434a01bc8213a5b660a0605060f4707fe07ff81c950ace1e5a0c6c05f1321b047b431aa18e50c6c063a03218192408fe8491022c04708969064783232612d0c7c062e02fd01a28302419193096863e0345113582b4219a90c7019de0dc8993f0dcf05a5431aa18f50c6c063e032a01a102e6a183a0b4f0694034c81ba40df606f526b50609430da4b45275c1bf60df686fd434a01a600d600697037591fc829ca1a5036346390c8ac18f52792863e02fd928e8c1f0539823fa124408b211ce323411e60dc892010dcd174b080904724233840482950472826d04a3831c019f02b8c41ec352416990c12862702e005e583ff01f300fde07f90c8786430c79c4860c79c6370379418bc9a146424c77c12150880609a080086e94375a1bb10d280698034d81b180d5406fd034d0404c08921633207706e94375a1a500d3006e4037e8404c82bc42e4265461b82d3418250b2005910b4504004374a1ba90d280696035801a7c097c8424089904004220184382d32182531a685d002e718db832981978096613460d28475a0b4c855802e4016c90dd286940377013302ecc62690d280693035401b840dd206fb0809862bc318a07fe07ff01fd022981fd6080085a643ff062b1094a040f4225062f00ff261ba0b4c860948a62159c0ba2061a030a817a10dea9099034c81b9c0b40168a0ffc07ed08a607ef82d3262a4c37418e8346c10010b4c860943ff017440c32061a03fca159c0bd086f3434b01ab8082810b3095107fe07ff01b180dc806f20c4621fe50fe8863402b3909d820021560082804cb088907fe07ff061b40f9807ef03faa61cd0b4c860942b2817200b64848b024601ba90dd69218034b01a600dc406fd0809846fc2d141a5837e4610820041699090a86aa434c01bac0b9016ca0c128ffe02e3845310dd486eb437621a580d30069b037881aa80dfa069a0809858cc30ae048542c8016440fd485670b4504820200210500916040f429ca61310c12862b081e811242f2c11382f4418210c868646431b018f80d02068b0345183182120103d08988695434b069f884386c882652132509b0130e09b404a0097b0ffe03d5a13f4c19c11e908bc12161ffc181b0f57182c0c1f04da025ea12f109404f6a0b4a862f0302218150bf8450a2cf45a220892103e0d301aaa0c1e84044346a18e831cc1a50374c118823d41364095412f20a4a186e0acc60620c5e05f30c0b17db0c0523ff82e64844203cda5d250baa0654432ba18d80c78068b0344913b8bf3210010ab0107a434a01a700d6e06c20379042010d300697037585f7c090a86ab435621a640d3606b6037f05fa5080a0449022221310208005a64304a4a6c0bd4949802ec13ab87ff05d282e521e6e20f486940379042010d3006eb0a592404d090a86fe434d86ac820c05eb82f7605a5430423ff8087c1080434c01a5c2e94079b428a01368093e1749432a2195527ae8636031c012ac0cba06810345819702eb484ca42ea817500c1e85dd0b4f17b9434a17b0820021bc8088017324207a17480d2e85e8434c1288820021a4c90cc3ff80bb61780424305e102f4e17492e71047b42d2a16991ffc0654431b018fc0c8e065d0340811fd2f1a05b242d98169d095e179003f0a17900f4284d9029001118268c111c0a94046908410ffe02f0817800f4287e1426c812ac0890052009a30400437621a6c0d3448661ffc1751432a219550c6c06380323819600cba06810345819702ea4079b428a01368093e13d0023da16950b4c8ffe0bad8169d0b6605d402d92131d099485e00261a10fc0fc284ab0224013450a4011fe095e06084222810f827ae84ca4268a17540a42183e2a065d2a1ffc174903cda5d2c0f4285e12e8f04d9251b101c080104da024f84bd89e8010010b4c85b248200175c0882040f4349a1a5d0d280698037901bf4202617aa08841e6e0920046508e504d9025604bc828a172a87ff010f80884079b428a01368093e12e2097b049f099504da024f96f382d325c4c2f5410010b4c86d24369a1b590d280696034d81a780df606ae035a05c4426060442022001131084804bf42dd04a88304a4f380bc6186e21c4169a080086e9437621a500d3606d2034d01551088050a6080085cd028505b640bd285ea42200103d084804c0435821acd0d280699037481bec0df44526097a913e0ca90608428a01368093e04bd432a219550c6c0638033081a2c0cce04e20307a17cc274c104020041001085a0432081f0464024804728200210b00862103e0d268697434d21a500d30069b037b81bf40dd84aaa0c741a422d92875603e481fb02cf45a3a2ba41826080096850b51a115008aa04560241812100eae040903a2a141008f086a4435321a500d30069e035f81bec0d9006e6037a0168d0b4896aa0304a13dd0a7286280311061b8304a18b00a46061b4226218800ac217a2080086094b3d05a342d1c8510028881ec90a080539436321b210d280698034981a982126047a423ca104c08d8103e089a5a220c12859003dc216910a08598e2a5e165a4282147c8279059fd0e9407c003e9859e8b00c58d02cae167a03d501e94b00c18250ab005070b318168d0b4885910b2da12040c261633436321b1d0d908694034b01a600d2606df03530424c0b34846008f50400437221b990d280698034981a98212658c22a5e1503084984a84242c10010c128454022a811580906048403ab81d0d0a0e0478435221a950d4c8694034b01a600dc206fb035f01bbc0d9006e6037a0168d0b489637030da18b00b3e0539428c131f8304a18880c3e13be09ca58b60c12851002888539823d211e50826582e080086094b05216400b22075103f6812080b4886e44372a1b990d280696034c01a4c0d4406e9035081a980da810930b080584d080a046d271304004207a118886bc1001208010af42aa21054a14c108c207c581d0e76077a2c0315de0aff058050f940790421a936c8a97810d8267e56da08008454022a8120c0eae0409024001cf50a12043508d0811e90d4886a5435321a9d0d280696034c01a640d3c06e9037d81b0c0d9006b308a604a6c2606053942602134c226410010c1284b90ad98572908a80455024181d5c086c138e023ba1a910d4c8694034c01bec0dcc06f4084685a38ae3841f0213a50ae080086094288014440e1e07460a8a8542429400539436321b210d280698034981a98920c56c0304412152542852f2a2b0480024081218ad0c19510cae8636031e01a2c0d12060f431706058ad1816282a5e0fff039615a187ff854ac395416991ffe152f039001cc00e680736039b81c042a7c15410ac40168d0dc886e64373a1a500d300699037481b500dea104002f4a43882f5418250b36157702d221b910dce8694034c81ba40de006fb037a841000bd293030315050a030dc3ffc0914059902cc01cbd0bec05fd02bf84d1c269c11920ab02553920d286e6434a011a80d3006e902bea1b50208005460aa9060947ff84fcc2a9c8694037481bec20f2861b429f0167c26fa872e42fe8464808d4057d42a484048352011dd08c605fd09a70180d20d28686428f018d80cd204f5425684048200210b80866103e0c128693434ba1a690d280698034d81b900de406ec02d1a169120801090431505e98a8f152883ff03ffc0e6a843602c505490091816920aa8855242db0545837221b990d280698034981a98a8bc1b910dcc8694034c01a4c0d4c109309180122423bc5424a814145009b4049f025ea19510caa8636031c019600cb804c3098f040047ff810d8085c0433039590be89e786978304a1ff81ffc0fff0a3e214300a26070f03a301de80f8007c743e481f280f9887ce03e78184c0c2c072b43c821e950f64858a0a50010012992847509c4a5364292805a44969a1a500da406de0379042612834845f0946104082002157c0ac214cf434a01a4c0dd2040f4820010589e8c1b480dc806f202a9216910ae644520ab014b14a5da52950d2806d2036f01b900b4685a442af8166921fa85440aa51389423ba15840d4886a6434a01a600dd206f4082005e98200252500b4685a44a508103d294e0477435221a50a48c52910d2806a208db06d2084c2151087bc420c34ac1060088a044903cf213640954051d09e3840482d32175c0bd485b7099b06e4434a01a4c0d3c06b90374810f8080085a64207a1131088204ce03cca145009b4049f09eb812e9095213da426b216cc0bc216ca0ffc1479494487f983ff03ff828b807f542c50100127d2138f0a3585a4820021aa127f88694036910fe8200212150d5086aa434a01a600d4006a4034b811dd082604624207a15cc084a456a0b4c860947ff03ffc285e85ee02f7818440c2807f7439ba1628288004004242a43590d5086a9435521a500d2c0698035201b880d2e047742d02104c8e0c10010ab004750242a1aa10d548694034c01b680dbc06e4034b816910846059a4207a10542ba43ff81ffe13b203992162820f65076084a103e0b4c860942f4a17a9279c062002f2a16910b8206e6485d0554837201bc82818168e0c12855802f5215550c4005730b350609435521ab10d30069b037581bf820804ffa0c1284854354a1aa90d588696034c01a6c0dc406eb037f041000bd29303205510810bd50416081f0400435421aa90d280698036901a5c0aaa8415081f0608431aa18e527928636031d017e80d0c068d09a0860f8242a1aa50d2c06a3218f0608431ba18e50c70063a034901a340c1e851f0317017e831341695095a04ae21550654432aa18d80c700658032e10a6883285e98375a1a60840416990bd285ea42f0914088200554831aa4d449ddc18d50c6e8639431b018e00c740654032f01964097484cf424f84c28304218d50c728636031d01a180d1a060f431706048242a4ea50d549040434c06eb82ec0175c0c3685df0b65040042d3212150d5086a9435521ab10d280696034c01a6c0d9606d2037901b3c0dd606fe02f4a4c0c22268588088a04ab10aa6840502e0854d883d86e482c5041010dd29074434a06e482002168d0dc886e6434a01a600d2606a60207a104c23bc15350b8217a608f6934e09ba84dd808fe84500229857082ca136e833da19f10c6c0638034581a1c9a4418b8914c17d808b615c60c128510028881f3c0f208509029ca1b1924741b22096013d6210e13020a5818120d5486ac434c01a6c0dd606fe08a61303835421aa90d280698035801a5c0dd6114c23f90636031781a183024191d0c948636031f01a180d1e134122770635496e218d80c5e05f2034306058317817c8302c1424943c1204090c12d4427d814100a0e0509029a84b58262c84420989811001ffc132d4995816283d5c3ff80b141e520800931942248103d0d26869a434a01a6c0d9606d2037901bb0956c16990c12855802d0218400c5442ca08f68ffe02c512f987ff03ffc0b141cca0800844202250112c243004400207a1a4d0d2806d2037903ff825cc858603ca24bf43d5c16990c1285ea42f4a17800bc4450608f68ffe0973216180e2a075203e301fa40f3687a143dca1368093e051d02fe812a809748654431b0191c0cd2047f423504f5888a041000aa685600bd304ca49620655831b018e00d16068722770635431ca18d80c7406860346913b87ff016283fbc1628960c1b842d0418d8343416990c12914c02f5217a50bc005b242eb016e80c3684c1437da1a50358418e032e445fc333c1a5091543ff81ffe07f703992490023a8122a49128110009120694023b21bec0d4a86a7480981a580d3206cc036a8162021e41040223f113c02f5245242f4c4a9423a8444e246084890349a470823d410010d5086940352011e5084649220b4c860942f524a4c2f4c13450808865e431c063783108186d0a3685df02eb85b2834205a7825584bc83762103d0d361a6a20f842760dfa404e0800924009358489424e89278434a01a800d48122a08de811d908f2841302c30462835401bec2026058a245107fe07ff01fd00fea92360242a48a90d2811a4242305a643ff03ff824a01013092981fd00fea92360242a48c10d26869a434a01a6c0d6006ec08a601305098085ea42f4a16e80b8416ca0800842302c5124c837f248bc0d3606ac090b12480242a4549245e404e080086a8435521a500d3006a4034b8472423d41bc923428694034981aa0246012160d280698037481ac8908c1aa923e686980375914c823d212282d2448ac200410010dfa8698034b8108c90cc1a908c9c18bc307c11e50d4c869822a706e94375a1a500d3006a4035511948375a1bb10d30069b035501a6881dc1100207c1bad0dd88698034d81aa80d3440f60d0c180e229804c0481804c182d2a18dd0c76863d431c018f00c7c067e033c81a100ad005a742fd8579834a01a600d2606e90359010010b4c84c04260a12dc096c05b24253040f82338472835421aa90d280698035801a5c0980903909830429080905a548c50153d08520404431aa18e50c7a8636031d018f80d0c068d0342114782fc817ec0c1e85a74346a18e834141a4c0d5040f60800844a08e4012150d5086aa434a01a600d480697023b2104c207c1001088004890207a11d90d2686940d49044a081f05fd235b0539431605a08200215600d3806a40358011d9091204130242a11110d5484a4034c012f90d2e0424081f11920afb07fe08d42137809c01e5a0ffc0fff039aa137c392c1acd0d3206a723270400437a21a600d4c0476422a010f40de486f4434a01a600d5006a60242a122423b419f50cfc8636031c01a180d18113b4317860482d2a18210cdc866f431b018f00d02068b0344844ed0c16451a0c701a1e0bea169e080085a64205016b00a9a057f03c02456922d40485482a212240dc886e6434a01a600d4406a602368477835421aa50d280696035201b900d4605a44236815cc23bc1b390d9e8694034b01b900d5241520b140552436921b510d280698035401b9882a41215229e41520b4686e6434c01a98863416990b8e05cb0b6505a648980609889da18bc0c08860542fd817c42d3c186d0bac16ca0c74197e0c6c0635080911240b4d05a54304244d40c1e85ec02f686038317017e4302418d833ec18780b70176a225405b242e00177c0c0e861e0c3705a64304a16e00bac06074313861b82e4817142d94154d0b8204250a9b040042d3217a50aa685c102128103d0a9a90b50d2b04d14843065b836590f28200243ad0d2806a4036581b4821ee84150879243150a0810fd023ba1178090a86aa434c01a5c0dd6040f4820010942aa410010846046d4207a1a8d0d2c1a560800855542a9241010b8c42e2080085a642ac010540a8a85b902db05ea82d321a4c0d5006e90242a41000bd485e9486f015550aa885b902e085b2820021b550d3206a7022001224081e842308ef040042c50168d0dc886e6434a01a600d4406a80353012150912047a423ba1410084611b6091211ea080086a4023d211e508bc0413021181215081e86aa434c0697834c06d4831b065b8375210940a9a86960d9f05da4221048582f4217a50b6a176a208005880aab05a542a481520080885a7431ea18f83424130c26341825208e42620d281bee0c7419fe09b01342095e10120d0c86360cd305a64304a17400ba217a2091841f20ab006de0246059a82cc0485834a06a88200210ac0860103e0c1286aa037e904582d2217a90bd286200315061b83160539834c06b2831b065d82fb07a4837e21a580dc416820c40186e0d5412160d088404431f063d837921a500d50121620a4904020cb047b43a381d4023fc10010dd286eb434a01a600d4806aa021e8415108a8045508ef047b47ff81ca80e6011fe08008fff037921bd10d280698034981b500aaa84360217010cc0e420702081f06eb434c01aa80b48848c090b060942c5041000aaa85a342d2217a90bd286d24315018800d2806fb0c37061b42cc8485823da1d8c0ed211fe0b4c85ca02e305b2820021128081e8440090b102e0801040042d321ab40de405ea420a016e80998129e08008693081601050207c1090200415840c541682080085a6425b012dc081e85b2434d21a6c376410010d8c86940349811240882103e0808847f431ca18e8324c11ed1ffc07c603f4847f8304a1ff81ffc100803fa01fd50fee07c703f5018c00c64186e0c1287fe0318818cc0c6807fd03e601fbc0ff2186e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 8239 12334 == neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 100 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 8239 12334 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩, ⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩, ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩, ⟨(m.upC 12 0 [4, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩, ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.upC 18 0 [22, 26, 50] (by decide))⟩, ⟨(m.upC 18 0 [26, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩, ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 37 (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 58] (by decide))⟩, ⟨(m.upC 42 0 [40, 58, 10] (by decide)), (m.upC 42 0 [46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩, ⟨⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩, ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩, ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩, ⟨(m.upC 60 0 [61, 62] (by decide)), (m.upC 60 0 [61, 56] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 52] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩, ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨⟨(m.sepC 61 (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 3 0 0 (by decide)), (m.bitC 3 0 3 (by decide))⟩, ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩, ⟨(m.bitC 14 0 2 (by decide)), (m.bitC 14 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩, ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩, ⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 21 0 1 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 22 0 3 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 1 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 24 0 4 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 2 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), (m.bitC 26 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 1 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 3 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩, ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 40 0 4 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 45 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 2 (by decide)), (m.bitC 59 0 3 (by decide))⟩, ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 60 0 3 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 0 2 (by decide)), (m.bitC 62 0 0 (by decide))⟩, ⟨(m.bitC 62 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 8 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩, ⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩, ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩, ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 17 1 0 (by decide))⟩, ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 24 1 2 (by decide)), (m.bitC 25 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 2 (by decide))⟩, ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 33 1 2 (by decide))⟩, ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 1 2 (by decide)), (m.bitC 34 1 4 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩, ⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 38 1 0 (by decide)), (m.bitC 40 1 0 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 43 1 1 (by decide)), (m.bitC 43 1 2 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 45 1 2 (by decide)), (m.bitC 46 1 0 (by decide))⟩, ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩, ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 50 1 0 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩, ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩, ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩, ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 62 1 0 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩, ⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩, ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩, ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩, ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩, ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩, ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 22 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 26 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩, ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩, ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩, ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩, ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩, ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩, ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩, ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩, ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩, ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩, ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩, ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩, ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 52 1 (by decide))⟩, ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 0 (by decide))⟩, ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩, ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩, ⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩, ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩, ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩, ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩, ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩, ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩, ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩, ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩, ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 100 ||| pos 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 87, 104, 121, 141, 143, 155, 158, 193, 201, 214] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : assign p 52 = false := by
    rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b70 : assign p 70 = true := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = true := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b1 b2 b32 b38 b43 b52 b60 b70 b71 b77 b79 b96 b100 b107
