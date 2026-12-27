import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531)))) (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1105927)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 84122371432583))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 85221748859011) (leaf 1155085)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521))) (.fork (leaf 97316511015053) (.fork (leaf 114908697059469) (leaf 114908697059465)))) (.fork (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117110136316053)) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 48930482233367)) (.fork (leaf 48929945346057) (.fork (leaf 48930482233365) (leaf 48929945329673)))) (.fork (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101715094462613) (leaf 101715094462601)) (.fork (leaf 101715094446217) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 18144022454295) (leaf 52229017165851))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 55528894308389) (.fork (leaf 55528894341157) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 125906229469349) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 26940786663461))) (.fork (leaf 22542605918217) (.fork (leaf 26940786647049) (leaf 57727649128485))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131404458745999)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))))) (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 33538661720085) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322573461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135802102669463)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 136617030250594996665729156) (leaf 1630279))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127008023044231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 57729259986953)))) (.fork (.fork (leaf 57729796874309) (.fork (leaf 48933166948361) (leaf 57729259970569))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 44535388921869) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028331806795) (leaf 44535523139599))) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 61028197523471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439662223) (leaf 131405532684431))) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 1712209))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045589)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 121510599237843) (leaf 121510330785989)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (leaf 134704470319253) (.fork (leaf 134705007206597) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638))) (.fork (leaf 135804250415303) (.fork (leaf 122609976631495) (leaf 135804653068499))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122609976631447) (leaf 135804116164807)) (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 123709622395033)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202699579599))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 123710025212121) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 141302345490641)) (.fork (leaf 123710025113761) (.fork (leaf 123709890961617) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217))) (.fork (leaf 132507192074449) (.fork (leaf 132507191877809) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 141303419347153)) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 64328208916533)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672215) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4358437))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260185) (leaf 4342105)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4456903) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13825564750)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 113259361976336) (.fork (leaf 9664421904) (leaf 14698020880))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))))) (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 11543470124))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))))) (.fork (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261912113206) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x282904f5825442b361d309e14c778444120af10a758dec4166128298a8d8c0a639d620298a7585e027f930b9b0e7587a6c3a6208c11d084af26116a0b65058a48f2610da17630ac18260c14a616930ac287ff411fa091c9f64c21b411ba08149b64c7ee42eb126c98f95873b275930c4b04a582ccc13661d330b0587c043b8238c98b6485aa2519315070bc085fac17d53f499d848d124601239491ea4873ac3d3623498b26874c27a930b9b05a38a404109a24089ca4c5ffc11fe14ff188482dc478121ceb1e848e7c43bc20adb0578877ac3b361e309a24c21b42ffe3a0914808862411fe14ff1104853ac17d61ceb0bf587d6c2a0e30d1043487ea42b0609830bce87b7412392189964482dc471120b1b0b8d827ac3bd6159b0403821346c112c8985cd873ac2a3638898ef082304109a2f089044c5fac18b60b709784ce8445da23a0914804ec262b0e2cb10e75853ac44113d098a8d82c6c6a131ceb04f58281c19b639f09884c7e6c49e209eb0f038c3426c130b311304c7bc42f593a098fa3827ac3dd62209846085e027813151b0f4d8b4c2681308330409490263a62159b04f58874260130a070f03873ac13d6151b0f4d87e6c7a612bf18a8385fac17d636809ef8c237417792df18f9987daa6be31e51061485ee273e330d1134087ea263e317790ae08d8c419292ef18a8d82c6c4de31ceb04f5853ac19b622f18fd4830a42f012cf18ae085e442fa124f185cd87e6c39d609eb0fad87bac5ee33a810fd44ddc63f5a3631044a857043e021d33045987acc16660cb304d9831ac3ad61f2b18a84f9c63f5a096b0eb582ccc196608ab0595873b43afa0a9c9638c77842ec2307113084e1c613d61eeb0bc04c1c615e217810f18853ac6f631ceb0f4d49ec61692091c9dd8c55f42f252bb18fa38a4042d4923b18ef08566c13d60b1a9ad8c7eb42f9635310f99820f417ba1d2b0e764bac62ffe2ab10b2c825642f9d2ab18bff87ffc2d2e1e590bf34b2c6170e09eb0acd878c4102216a10ac382e1c3f0e1ceb04f585fac1736159b0f8d8f4c616e22d319488878c26a630bcb0be582ccc3e660c6b0ab58b14410660c629b18c7eb416c60c4b0f2582ccc2d66152b04b5859ac58a208e310a84a0c610c616b30b35480c63bc2151b0e8d873ac2dd60b9b0b2d82fc416e123d18ba1873b27ba30b330ff94b7463daa0b150ba587ccc149529d18f3482fa263a30c690f0c4874616361ffb15a04bb4616e23341057887fec5f220b309968cd70417f522d185d68f3463ff6080704f5877ac2b36171b1c884c34610da153d045e824725ea3086d10c885d8a4ea31fad0b1e82de4162a0c4b0f2582ccc2d66152b04b5859ac62a32c5110a8c20cc18c60a6304918994612861cec9d28c5a4c54a31f7d048e4c9462ba616a49128ce24410d93c5184e48550258a31fad05b18814410260b830bc18218a40a31fd30b118318a5f2309eb0acd4de463f5a1f4b046582ccc3e660c4b0e9582c546b230bdd041e873b273231f930ece85bf2632324910bc0486465522091d056e87ff43cc61f930b494aa4610da17630ece87df43cc60ad30b494924611821e309c48c5cf43c7a091c9848cc2842a1520918560876527e2316eb05754bc46173a099d0ac149c46172a1d9505ce85b74123923118ef082bc45a2317810460824c24a230af11bf04e4461662291185788778262231e9b0598874c41122361184608984616e23a118bc087e6c13d61eea9108c281c3c0e1ceb04f58546c3d361f9b0ef082cc415e20b7097f0c27ac2af537e18af8853d24fc30b330a854ef86140e1e070e75827ac17f623a10ed64d7863b821f0092f0c5bac39f539e18ed082dc253c31e8304c185a742df93ee18f808bb8639da36e18f5989b8613661f2a9d70c29a411d12ae192c08f604408224c11ce089c847e422e6104ac89d8442c120e18b528251429c12f618ecc874626ec31dc90f8049d862e62179f063f87ec266c3086d0bb1859f43cfa1e829ab0c7e1c5b8217eb0af887c6c3bc1216195308213417592e618b9885ffc18be1e7f0fd84a9862e6234610fd88269c48c12c618ee685eb268c316671230c2134125a17ad11d0827ac3dd633a116508b4842b0e2ba18e7582e6a67431fc10bc048e862ec61f9b0fa38ce026b430bcd0b49496862f5a158304c18c68618a609d30b494fa8618960a4b059987ccc3e96174b041a87d5479431efd1ee04b286109a20a09a50c7ccc119524a18ee985a92714317fd0f1a4a286189214e89850c2ccc161520a1999085eb27e4317310b0782a3c3f6127218b9882c7c39be1fb09990cb8845a4123218fa58f48616660c4a9690c5d8c125a0b7105e6857c42d261de11c4082d1a5c43179b0fcd8316c2dd609eb0bf58261c3dd60cc712104d08618a616929210c21b42ec6092d0b498314c2b061e830bae89f067e0209029de0c7acc3e012bc18fcd82dc267831f0104d987aca7b83097d0f414b7062b0e35c18e758970617360b709ce0c5cc411ae0c370fd848706140e1e070e75827ac2a361e9b0fcd877842d423341040883044126124c18b9887ffc2c2e17170fd848306140e1e070e75827ac2a361f9b15a0c7784668317ad0af882dc27a8316650bb28a5026a830b470b49495063c6a0c55049a4a5062e621fad132087ec410fe157f0e76499063f5a0b9f0b2f873b26483086d0b2e85d94123a1e350b4e87bf43d05284184268c1063c5a0bac9020c5cc4129a1e9f0fd84de062ec61dad0b9a8280c6703169305e682dc27b0317310f2f875fc3f6125818b9882fe4133e1fb098c0c21b43e7a093d048e4ba06116a1f149b40c5d842f0126818a758ea06198217809540c21b418520a290bc08247469030beb0bf58541a71031ceb0a8d4a2062b7630818e75853ac7e030b610bc04bc062e6217ff062f85f7c3cfe33018f8087ec411662d018659823ca6a0317310acf85efc3f6129018bb185ffc440208ff0a7f82bfc3b3e1fbf0619858cc2d2522018bb185ffc14661e330a9982ffc14be300184bf87bfc2d25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa311baa8297c2d2e3f559d528ce825eab08b51b324dd5610da17630fff821547d4a2e5504218290c3dda099719d0853ac39d6087b0a7d8ce125cab1d41132a4d95657420bfa932ace694674214eb057587bac17d61ceb0b75827ac2fd60bdb05fd8561c1236175b051d87e6c3e8e150719b08b6543e9e0b7096cac96542ade0b7092cacd2543b3e0b7094cac21b429fa1e530f418560c3d3a26958bae82472752b1fad0a9585aac39da15230bb28e3e2692b176305d685eb43f9a33150eee8260c2b0609d3062985a4c562b163d064f4cc56522a2d150fcf82dc25a2b2515050782dc24a2b0b710f538c452522b171f05b84c4563f5a086d0bb182dc417f21e0504af8327c5082169f045a8218439c214e1060c8c79446ca099906018540c123a1fe90a8e858bc2f3208490f5487fcc16661f4b0a958c90439d931e584368260c2b060c0304be824747f0a162f1972c54142f3208490f5487fcc10160b330f998782c3a163f658534853a25ecb1799042482df43d52179316f88202a46cb086d066e824a25acb1fad0bff85994142a1ced0e9587ccc11961dab1c504d99650ca08330ea18298c18d6166b059985acc3a661e4b1c32ce6643e0128658fd682d8c5f321e230a918204c12d61d6b0599832cc18960b2b16d2c2a546b4b16650e76496963a462a049cd2c7ffc3c2e0897054b880e27d4b1fff0a90858843c2e26109d52ca8e43dd52aa58fd685d8c2ffe1fff1e0282fe43c0a1ea70fab8283c2e3e1d9f0fcf8217c14be095f0aaf8244c16261e170fa7855bc3bde084d14e2877742c7a17dd061e8327c39da1d2b0f9985c2c578a086105b082b043d5e1d9505cc82b24170a0b190abd87bf413d60b8704c14af162f0214eb0e75879ec17f60bad0bd68b9e4618929c59aa28f514498a35190bd6880a439d61e7b173c8cb16519231809162c79ec17f609950fba85eb2498b351905d685e04618b14eb05f5873ac2fd61e9b0f3d8541c568b093118c0858343b293d458fc082184420935459f42820c45289394584a885e02528b08c11a8c82eb4101a08551014873ac1436151b05ed821ec29f61587042387784770a3f850fd04c1163b3a20458f4e8560a7f0b086d047e8560c2b3a17e89dc2c2154104633858ab282bd2470b1fad0e9987acc166609b30ff987cac19520a490e764fa1610c23a851b42c78b44d0b1761168c4ea1610da25050e7587a6c17f61587049885eb412ea31050bc082bac2dd6091b0b3d87bec2c8e14e11b2c874343d460c030fae8260a4a0b14eb188285e02520b0c03048e4c4163f02210585b087abc17320ac905c28e81654b21f009502c7d0c14ca3de904314f0162ffe38050f7f8b70466c138058bff8efe417fe30390a7f4ffe617363a110e75879ec41213bf9843685d8c3ffe257906218290c3dda1ded0a8982bfc132e30f90f268d84416e2179b0fcd85bac13d61efb0f758c5e43a1934f98eec85b142f4538f98ae482d7251f32d0105954c3e616e20b9b0bcd873ac2dd60bfb0b838561c130e0bbd04c18fba45082090292bcc7ffc48723039044b4c5e61582178090bcc7fec5fc21d94973cc7dd4172936798bb187e6c18b609eb0bf58781c198e31811a108560a48f3157b18c08db6250f31e830b4e82ef240f31d430bd14fee616c61743052482a743d52157d0ee28204c3c4617a296dcc7eb43d663e5904d98548c4d9131b984a88984243731fad05b18312c11563999058a87c042eca08b30f598f964196609b30f11875ac3e5608130e768750c17260a49054e4ece62fd61f86959cc2ccc3e6616cb0ee58b4e63f6a0a749a9cc739439d925398fd6827242b923ee0989cc7fcc10160b330f998782c3a163ae09d1cc781c547309eb15e04c8e645d21ff2911cc21b41306158306018a94248732839181c87a3a507325d9181cc213440730b710bb182e6c18b61ceb0bf582fec198e23d985d685eb4125a15cd0b49497663efe1e670b1b8567c2dbe15cf1d6c8287a6db31d95136cc77942f013ad9842a82dc417361f9b0e75827ac1436151b0f758778410c217810fd08fba43f0209690bd782e6415920b851aac87c025ab331810eca4d5662e6608b30f99832cc2e16090b18e84f9663a6637e91dcc4d96610da3ec91c8c8205254b31d330b99822cc16661f33065987fcc2e16090b06548786410920c6897cccc66473321f011dccc2d8c3a6608b30599832cc18d61d6b154c496663fa608129cccc770453331f65064a4c66616c60c4b0f2582ccc2d66096b0b358aa66102632998fe98318a453308b505b28d7841929349984f58781a493309830ac18a26629fa08fd104cc5a4c7e331ffd048e4bc6615920b85058c49c6613fa1cec9d8cc793463020a0710e08f46639d60bfa968cc2eb46a33302905fd4946613421fb09c8cc5b74130529198fe98d022623317630602828142abe1f4f0f7c8e8662d4a2a198add8d4241775221985e485ae278330bc506314b06661a225689a0cc2e6c3f361ceb04f587d6c3dd61e07186888bc26fd30b330419831ac18c52be986358298a67d308330aa18298a7bd30c6b0b3582ccc2d661d330f258e9a43e0121e98f7c8fd227dd30b6113084bba6109a1e8e9b74c2134189a153e9d74c2ccc2a552ae986598cba611e61fb09174c2ccc2ee53ce98b05826cc129534e9859785ebc143e15050bcc82124170a0ac9065487fcc10160b330f9982c2c3a160b191e5087ba24ad3086d0bb18560c1306080305018e9425cd3266904744d9a64b52080a9334cc2443c313a698ee085394112932698e99822cc16660cb30635875ac58a138698599831aa50d3165d048e4c1a610da176318688560c13060803048e87df42f3a1693043482d1c6b531ceb0fad496a63e661d0a9cd4c2eec2d4929a98e758f022635322510ac18bd4413052ea98bb18774c165926a9843685d8c44223fc905b8898a43bc23c291638827c460e21d311e0482b0416c2159b0e75827ac2d7616fb0f4382d1c17760b0d0b5287b4c2d2615450b518247412061f7d0f41498a61636) (ReplayFast.packedGroup 6 0x1603060185a4c123a22390f4e87df43ca530a38b9882d8c2ec608550f60824842a421fc119d08573c2a7e33f5057587bac17d616eb04f585fac1236167b047d87bec3bf61dc70aed85dec3e8e15070fca8a90c7d0616a51ea1876142d261e9314ca82cbc2a0a1799042487aa43fe6080b06058282c16661f33065985acc2ee61f0b0f45854ac12d60a8b0ec5859ac6a0208130fe985f142fe227430eac87b6413b21e110f2185bd24e871fad0f1185ae42f4615c911e84f50e10da1763042a8304c2ba6094504c187a0c3cd2169d0fa485bf43b420be89521c2d8c2ec6090504c285a142d260b2f04a985e6410921ea90ff98202c14160b330f9985acc12d60c730545859ac102608330ea18298c3bb20a8d05884fa0e2e620b6304128789429f215f90618828c4143e163d190182fc43d421da10597854142f3208490f5487fcc10163139059987ccc18320b85056485dcc3d16096b0e858d3a46a021ee9040482df42d722a038f118204a6407086d0bb18333410c23dfd0be685a4c401a2bfd1b2c85384161a160306518a1e413052bfd850182f4c181a17349efec5d8c3f9a31fd06098314c54ba0b2c98fec21b42ec61fff042a85a4c12a609d304c187a0c2d3a097d0e96824742dfa16bf0a708597412d208b517aa830645aca297d0f8a87d9472fa0b3316bec2ecc169615a10f6a4e5f63a661f0094bec7eb418960a4b0f258252c16661f330b59826cc2a56096b0655859ac2c163fb90e764e1f65f7a2edd0e9b87e7c14fe239c97dec5d8c3bba22bd0eb883014140a0cd7042f831c45bda21bd049085484562a1f4e90decc4642a522abd0b52856ec7d5a0bba955ec53e42bf22aa4915ec5d8c587a174d0466828dc2cfe0a710f0985eb45bda0bfb0bfd87fec100e3ced0e7585bac13d61deb0f12857e429d61edb05038586c2fb60c7b0e7d8311c2af6171b0bc38ce84645a1de0961ec5d8c67ba229d19d0853ac3dd61ceb04f582fec2b0e0bad0bd68cd84526933dd840883044166e266d0fac8cb347dba09310a90858f43bad3edd9bc685d8a5dbb289d192e8204418220a110f38825c4166e088105ab853e42a621e9b0acd873ac13d61e1b059d82d1c17761ffb05c382eb42f5a215d0bb182ee42d4a16d30b2985a4a42bb17630ee9859142d2614e106298a976166a1e82992ec5d8c6d3a239d0602828143bde14f90b52856ec17761ceb04f5853ac2b3633a10e988ce763ca2178091cec8a74674214eb0f75873ac13d60bfb0ac382eb42f5a3361171a4da762ec6174d060f85eb429f23cec914ec87a473aa349c964ec57c462d9349d90b6853e42bf23c04944ec7eb43a723c1d04d2856943b4a1ed70b8f8537c2bbe23ed0f608548467421d5f0a75873ac17f6158705d685eb450821fcd066685d7c116a3ea117404f076735a266d16f6853bc2dde156f11f68ce847fdb14eb0f758dfb639d609eb05fd82eb45c6a17ac91f6c87a473aa243896f6c5d8c2df23ced05d687d3469da29ad0add82eec39d609eb0a758566c67420c9105984f3b617f6308d0ffd4d3b62ec6216d14ea83214175a17ad0af882f3462da33a10a7587bac39d609eb0add8561c3e8e16a519b08774c2d25316d91d88d82242db3aa519d08ebd25cdb16930b2985a924cdb176304088304414221e7104b882cdc3aae16f90a9887a6c1336159b0e7585bac13d60b470e9d87fec175a17ad16ba85d8c2ca608530b1c4e6b63eb23aac94d6c5d8c180a0a050b524fab639d609eb0a758566c4e193aad8bb18268c6f9a174d046682a4c146e167f05388784c2f5a0bfb0bfd87fec100e1ceb0b75827ac3bd614eb0f6d8281c2c3617db063d873ec188e159b0abd85c6c2f0e33a10ef08bf34645b2c2d1116cc604785b31790eca4b0b610aa178119fa87e8416c208f50f348fe1410452fcd8f1289c326f9b29cd0fcb8283c4d992bcd8a7587bac39d609eb05fd87e6c4b9b17ad1ce6c773416e129cd95268cb344d9a085f0fa78db36124231189366ce7547eaa21e919864cb3610220c110f3882cdc11020871052b87be412422cb1059887a6c1336159b0ecd873ac2dd609eb0ef58786c140e0b47055d82eec15b630d111e4895a42d4a1fa90b4c85382549b17630a948f3d4751a358d0408830443ce21dd7059b85484763209311bc6c7a6c2b361ceb04f582d1c3ff60b8712d082eb26b1b2b0d0bb183014140a1ea70fab88b547a8a16a51346cc0a42b753a8d8bb183054761a0c0505028335c45aa16a50add82eec611b1ceb04f5853ac2b3633a11386c88243a613b0d9a868ac367eaa330d92e08abd439d61e2518884d43610da1763040885844166e2df50ae68803439d60b470b49824b4175a17fb040385bac3bd60c7b0e7d8311c2f0e3bf49006c21b410f614fb0ac38211c77eb33f51cda82bd267eb086d042a8bc442ac92df58436821542f5a17fb0b75831ec39f61cf50a7a8dbd63f3a1564937ac86d416c53af59fe482dc255eb0b711fe48209445a93cf58438831c453aa0bad0bd6877c4179a35750bb18ce8429d61eeb0e75827ac2b0e1f4719b08b5d6125a16929abac7ffc73aa0a971dda824b43b9a26749f3ac7d0c151a0a65115a499d62ec617ad05fd85fec100e1ceb0b75877ac140e0b470b0d8596c2d8e17870b4982244536a0bf09ddac2eb417f61ffb0e75827ac29d6159b04488f0d2736b304504114a6d610aa29950bd0486d63fe60a0b059985acc12d6166b155ac204c656b1fd3053148ad64b4a34349e5ac7bc4125a23a104f58566c2af61e0715a2482d62c4217809f9ac5d8c29d61eeb05f5873ac13d617eb05fd8561c2a0e0bad0bd68c604526b23a104e98260a426b1ceb0a758ce825c6b092d11d04d8d677621cec931ac73ac163614eb04f58566c786b394504984b0d63e66156a9a1ac2d8c67aa33e9053187f4c1026096b0eb582ccc196615cb0f658b4e267ab0c6b159c829aa7bab17ff0fff85a5c109a39d596308a75617f61ffb0403873ac13d61deb0a758566c2e3633a1118848b562ffe1fff155287b042c62))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9410be8879cc12e615730eb982ccc3e660cb30b5985dcc2de61f0b04b585ecc1516174b0b1582b2c3c9635010f04875642b4209d9066182c743e3a08c3044a8204c139a0c2d065a87b5270f7086d0b2e8247411fa30290ac387a0c4f7729011c3887d1a57771fad043688aec39da165d05b882e6c3f360c5b0e75827ac2fd615870f038331c123a2901047e87a0a45770a490f54877142e860a631c5dcab4c18d528bb8fd68ecec39da3a39164d4bcee2e620b2b122d8d86a7677165d108d85ebc3c0616bf1a1d87e0452763c9b0a9f4a4ee7472313b843682474630208fd0bc0853ac3dd61ceb04f58561c3e8e29010ac14d0ee6636153f05b882e6c3f360c5b0e75827ac2fd615870f038331c6302319a91edc7eb410da177105848a4ac165e1da1110d8a06c5636219b0a9f8c60474b6361b1e698b26c39da165d048e823f43e021d33045982ccc19661e730635823cc6a0215090fe88763452b617d318ad82aa42aba0c6294adcd4cc2b05315b8b6c8298a42b70b330f9987c2c15161d590f6c4e96e2e621fad1e698b26c60b61ced05958916e70d60cb30a848cba260b7086d0b2e877244236091d055485ebc11fa1f89150582f6c2fb61ceb0b7582d1c3b0e319b94808ceca43373f1b1e698b26c4e5616a905cc85ebc3c0616bf1e4dc22d461d52c9b8436854741492091d0f548300c173217ae9f8dc21b44c36331b048e854745c352b1b99758bbca66372ad30ff98312c423617af0f0185afc116a311b8bb28325242370b990f6485aa25c373ee10fd64d86e67821f2a930dc5974100624ab045a85afa44371f350f5a876d42d7e153f18758b3aa503733eb148082d1c3e8e1ceb04f58546c3dd63e530ef04cfae7dd62ef30ef087c6c2fd61f870f418260c63023d6b0a9f4fbae65d62f6b04c18561c75d71ceb1575c53ac7ca532eb8a8385fac17d63e529675c92ac3e0217650e998f484192930eb9ccc8312c4c561e4a97b5cc6042a7e3d6b0f4182e1c13d6081b18a94f5ae3f5a086d04be85a74123a165d1b558f34c775615c50ee28e1ac39da174305248599414c60a9d053587ccc1955386b8a9582cac16660cb30f39823cc2fa209911a804eeae3f5a2f0b0b54829242c821ced0a9582cac16660cb30f39823cc2fa215091a804daae3f5a24ab045a85afc3ec217af05cc8bc2c69570a491f70492ae3f5a1f010e9987acc166609b3062587cac5b49272b8fd6877242d921ced0bd7854ac3c060b330b5f8312c7e15292b8bcc8212464161ea90ff98282c4c570b330b5985dcc3ae636529115cbbcc571609830ac1825f44d960bc104e0854fc3e022db30e99879ec2af60b330e75827ac2a160b47058d8cecc3bc217af0f508768417320b2f1b65c5414629526cb99a58f32c5b661e8d0a9f48b2e3cc20b189e65c79ec2af61ceb04f58786c168e0b1b12b48cecc3bc214e10ed087e0464160b2e99a5cfccc42961de10f5087684165e15050bcc8c52e10921ee890a5c7eb42a360b1b0e75827ac168e157b12b48cecc5b6616bf0bd7854fc116a0b991d648e664152a0c950f80859942eca2ee095c5c21b46302153f0f4682f047e663c0b0ef08546c3a361ceb0b75853ac3db6155b0bed8e42c3d06169d0bc087d243f02320b059785a1417d2208b85b0879a27e1708b51ccc4bc2e3d521fad0ff98202c16661f330a95832ac39da17430b3282a727217086d0a8185d74123a159d150582cbc64163a0b8fc085e0254171685040c4c82e2f32084913694f02e10da1ea10af88768415e20b2f0a8285e64109226d30f7487aa43f02097d05be89bd42f021e830f21853ac2eba1ceb048e853ec133a16f49779c7eb4140e15070e7585fac2a360beb0ef087a843b420b2f0bc0854142f3208490fc082d842f5e1f010e9987acc166609b30ff98542c3e560ca90f7487b243afa1cec90b9c21b43cf6097b0abd875ec39d616eb04f585fac3c360b470aad82c6c2db633b312b4877843b4214e1066085ea42f3a08c895d9c57043e0133b38bb1888e42c06169296d9c9c4410d935b385038541c39d617eb0f3d82fac78593eb38f5e827e47f2609830ac185e0419821fa90fad82b6c39d61deb050382d1c3a8e2f509059c54243fa13f338a858742c16661f330e9985dcc12e62e529199c54242fa22d3384c887c026a6715870ec382e1c3f0e1ceb0b75827ac2fd614eb05038556c10360cdb0abd87c6c65a61de10ed082cbc2f021f8105b083304158217af0ecc8b5642a7e2ed30ae78c34473e208f90bd48287c1192151d0f468b6e43e012ed3842482f044da71ea91d69c7fcc55a70b331cbe4cb4e60a6215318a94f34e3fe60a0b059985acc3a6617730eb98b94a41a70b630a8285e6410921ea90ff98202c16661f330f85825ac15161d5904098750c13b131538ea085c8242a70c210bc04f94e3a8217809729c7c046ca735011329c264474a715090be84a94e2ec622510eb18558c48a617230b494914e10da16c30f918247260a708210bc04814e2ea235929fc9c53ac3dd60beb0e75827ac2fd61e470fa38541c63512d9393148f0a26b272fe30f78857c43be220131649877844c6a151a9b49c7ffc5af9269384368260c3d060bd30b4e8328c12392c938bb1821543d8209210a9087f04674215cf0a9f853ac15d61eeb05f5873ac2dd609eb0bf58296c12b60bdb0add85c1c110e091b0b3d823ec3df61dfb0ee38576c2ef61f470a8387e547d0616a51ea18c04e2f9a16929009c561c426a356097f1ccd8c39d614eb0afd8ce8443d215cf10f182e1c3f0e09eb0bf58566c3e36231090f1ca38c4d5224e305988566c13d60b1b05dd8da043bc22ea904f885a9249c70af113148778251c71e250a7c8224440621ea10ed085e0410c20b611a744cd8e10da17630a8d87a6c14b6095b05ed856ec10f614fb0b838221c2b0e0ac718518778443d21ea10ed082bc413e208610ae782cbc166209310a8285e64109208250a7c88824741234e9057587bac17d60c190b75827ac2fd63139051d8576c2a0e0ca90b34833241332) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1efd0b0187ff42d7e17af048e82e641592151d11f785aa2543f086d0a8d82f6c2b0e1de1040c85a0c3d6a1f890f7e8580c3ffa16bf0bd7824741732151d0f5488fbe7ba23a949ef7c53ac3dd61ceb04f582f6c2b0e15db1b57487be10da36ef1977853aa6ddf33a1043688bbc4b8232ef8e758b39a45df08911077873ac3db6296f0bed85bac13362d109077c7a6c5a213f6f8e99856cc3e021f651e284edbe140e1e070a83873ac13d617eb05ed8576c17d6296f928787fa262df172316d7873ac12b60bdb0ac38791c4f5e1e0704f587e6c2bb639e10ff4820643cd216030b4185cf43e912faf8eb58debe196608b293d7c21b444a216830b3187ff42b86091c96d7c2e6c3db60a0711288e7844d5e09eb0fed82e1c6d5f242f0ff449abe10da1d5b0aa38598c2b86091d0ffe85a0c3b0e16eb05b885f6c3e922a0a9f97ca93c669e17710ed085a14679e352e9997c7f6c17761fe915a785a926a5f086d0f4682ddc1122390f150587fa4505e33a10a7587bac499e1ceb04f5856742b0e15db1217c5a0c2c061e689417c2cc43d36159b0e75827ac3db60bbb1de7c79a4113216a499e7c23f43d1a0b771029822443d6a390f12678ce8416621e9b04cd8566c39d616eb04f58786c3db6155b05dd8e49c41c124cf8a7587bac39d609eb04ad856ec2bb61f490b5282fa4569f09450f344cd3e7a9e3f5691a7c73ac140d3d4f9ae08d53a5a9f394f04364d53e3d363f551efb4e53e11fa28690fd68b35c7dd217af05cc8d61c69561ea89527c5d8c51ee1e8d05bb8ca3c5f1e25c10e758256c3e92320f0a7e8ef5a5f1f17630ed085a141122318f19d082cc43d36099b0e7585bac168e165b15474c63e2ec614eb0f75873ac13d60a5b0fa38aa3e60260bf09947c21b42ec60aed0a8e823f46c1e1da10b4282244721e1fe91687873ac3d360a5b059882fc4674217cd17eb4b43e29d61edb1287c822c2f01390f85ed85f6c39d616eb0a758266c71ed360f84368b7dc2b3a35c11907c5d8c3d360bdb0add8561c501e1e851deb4a03e2d4a08190bf48f7dc674209e10f7587a0c13d60c990aed879a27bef31b90e984b7de4b821ceb0f4d856ec3a0e15870b418560c3dfa1f350f5a85afc616e32f784818261c2dd6179b05b84d3de13d61f470b494e3de67420b30947bcd9dc2d0a337705a38b1dc39d6173d0ae18791c3ac533778bb185a4c29fa1ec30be68794c158e16c70e7585bac140e094715294d9de2ec62bb7163b85a4c3d8631b71d1c8894258ef086d05a387d1c39d609eb0f238781c44a2091d0f918558a4f6f0b99056485aa2576f17630b9e8570c3ac61e470e7582d1c2d2616c318dbc758c6b821e469f5bc7eb42a0a179904248801c65ca31390b0585d5413662ed704a5873b42eca2e80985bcccdc3fe60b331d4a8287c29f216450aa88e0da666f176305b887e6c18b609eb0bf587bac198e33a10b4987a143b863a37131bce5143a613a378412853e445aa0a1f05818af5c4a720aa8921bc548c39d938378bb185a943a621e8519d08bf5e2d261eeb04f587d1a77af36470b494af5e3f5a1f89052e831942f022ed70fc0873b43e0217650e998f4843e292ed78a9587cac166609b3062587acc5d023cd78fb287c0259af1ff3040582ccc3e66152b04b5832ac61cd3f578f4682dda5eaf09450b494dd5e730e0b770f848829c3e6a1eb50eda85afc2a7e2ca7100382cbc44ce3e0706258292c3c960b330f9985acc2ee61f4b0a95825ac1956166b1f8b85b84632e2f970e928de9a5f2f22970f4282d8c2ec60b71062d85fac198e169304a98204c732f08330ea18298a632f0b710fcd8316c13d617eb0f038331c61cd2a97850382d1c61cd2297964b8d70417b52c97840c87e243d520b990bd78d7042b7636669f8bc5cc42ee21da10b4287ec43f5a37a71c0b8805c3dfa1d03164d873b4423617650bd78580c16c61763043082a643c6a1fe9061682f6c10261ceb0f498d502702f15070bf582fac5ccd201793738561c3b0e17870e7585bac3bd61edb05a385f6c2f7630e7040c87fa43f121e690554822643e0209c915c349b9e62ce30e70b418f39c45cf1ceb14734f39e10da2ce784ad82f6c1032159d0fa44a39e29d62e669873c7eb410da0b630bb1825f411fa14fd048e85a4c2cba09530e768204c14921665046182a7262cf1f4704f587bac5ccf3a0b0f804d99e3fd208990b528bd5429f20a1e9133c7eb43a661eb30599826cc18961f2b1833c2a54192a166517d3c5d9439d937a78b1287c9452020c8305a385d1c3e8e08c70e7585bac13d61deb17aa82f6c2e761e3b0eed8287c3fd20b590f3487c642aa215b89653c7fcc2c160b3304d9874cc12963e069053cc49c2ee225270f928a404168e1f470e75827ac3dd633a11d048f0224a4f0b8d10294e49e16c21f4914e84c49e668e3f55042a8970439d60a1b0a8d82f6c197615870ef08af0413d61eeb0f1d87cec3c0e0b59172382dc42f36085b062d85bac3bd617eb04c38776c198e178105b0833042ec21fa10f3485afc558e31811263854fa558f086d0bb188f242b063f850a7e88262498f086d0bb185d74123a090317aa8fe1415a615d3050f878943b71334792e0873ac2b0e2bc104f587bac3c761f3b0f0382d64548e2e4794808d91e16e22647866385fac18b52a4784368260c3d0631810b4e854fc123a0cdd0fae85e042ec208c10b5f8bd54143e14f90bdc4ae1e143e14f90b5248e1e18c20b189ec3c2df4188a08129ac3c2e647191258785118204a730f1fad0ba888f6c5ff61d050488874243fa21e7304b9875cc16661f330b59874cc3e16152b05458282c3c96200705978f81c540e1f010fc08a32459361ced0b2e8846c2f5e1e03189d85afc7e16153e9f03c7cd43d6a1db50b5f8e1942a7d2a078f8087eb43f0228c91c3d873b414920aa90f6c827243ab120078bcc821243d512ffb8fd68a4ac44363cd305978bcec51762bbb0fc08a7ec39da28c91c3d4a7ee3f5a0b630bff87ffc14921ea9055485714168a0cc504e4831042c82) (ReplayFast.packedGroup 6 0x3f490f88877342dd616e10b2d82fc29c2317ff2308823dc2ef24210a308cfd24b2021f110b708266c2dd6165b0ee682fc284231fad0bb1821547176361b0e7685994d68243c104968790c2d26158d0548877343ca61ec704f5829ec15f615650b7a5df8610da1763186882ed43cfa0c930f4185e1c6ac21deb040390f862b1a17acbef0c7eb4bb821cecb6f0c5ffc2cfe30d104bf5578610da17ff042a9a98461a2091d0eff87d9c2e6e1f8f062f8297c2fbe1e7f04bf85bfc3dde165d059e85d743eba08dd05ac87e542e7e15792fb087a34d20208f704cd8566c7e9216eb04f58596c2ab60bbb0b709c38616e27a610ee6822443f8a0bf0afb0c2dc42ee217ff3cb0823dcb6c215bf0b5a9e082b6c31fad05b1822d4c08238bb1b0d873b42e860a630fe9820cc10261d6b0659822cc3e0179619fa485b84b202099b0acd85bac13d6155b05dd9e9843f8a178104648d7c416c2332f0aa25e986d94216a4ad30c32cc3ad56a61843685d8c2ffe1e7d04498324c3dfe0bb50f418761c3f0e16eb0bf58556c3e361de11cf08232290c317ff050d8546c3d360a5b04ad82f6c2b76087b0a7d82fec2e0e1587056390e843dfe08ff0a9982ed466c163a19ddf9ab02874317ff3080877fc3ece17370fc78317c14be17df0f3f825fc2dfe14ff3dc085dc4cd42173f2e5087c34dd4317ff0f46887fc11ed56a18f8882cc2cd43086d0ada82cf43bc2091d0af88781c13d61f47148085e342f595ca1860a96282d94316850464532863ca61692ba50c5d8c2c721e530bac879142d2558a1843685ffc134615bd0b2e85d743eba08dd3590855e43cf217790f778787c11ee1f110aa8878c2d64317ff2890823dc7e9216b5042682cc43a620af10b7887c441192270d046087fa43dd63ebf04f582264576151218bff821542ea215652d1087cd4116a15bf0bb085e0415d64c210f75568862ffe08552c1087e04c08217810adf82bac3dd616b52610c5bac13d608fb0bbd87e54f0431e2d0b9a560863f5a38bb1b0d873b42cca47c10ef085ad4b2821d49064292d04a48255c10b5251f062ffe0af10ed0857c4115e43c10f21856342de943c18531820cc9b815dc199f482d0c9b830b631f388aad2ab8317630ef096504f98242c10f229db0417e2083905ec8794c2f7216930b9d85bac2e8d76c18b5687cb447420b0d04f5827eab5830bd905f85ab063f5a363115e487c042cca2ee0a160d23049a017cc18bb182d84128a17810f75827ac3e8e23a10b4982fc410721e52a460c5d8c3d7609bb0b75827ac2e8e09fb35a0822b43ba61f2d0e8685a4c17e20b750f295ad062b1a0b0ca5a0c23042f020aeb0f7585bac13d6091b0b4d828ec2bb614e105a8859a42c8a0998aca0c23242d0a1fe92520823042f020aeb0af585bac3bd6091b0b4d85cec127614e105a882d6411321db8a520d31042d4a52419480832b43d5a17470b7587bec16194c41844c879a413b615db0b75827ac2e761ebb0f1d93404a0830b590bdc581063eca15c1064a8312c3c960b330b5985dcc3ae6265317305ee0610da17ff05b885e6c3f36085b062d85bac13d61deb0bf585cec3d761efb0ee387bac3c761e070eed8331c123a2901059e85d743eba08dd0b9f9a404b20208f70bbc98a042f017a819b3f8c9fcd5031e2318cc52a063c460cb32940c75ac102562818bb187e047dd208c10f349cc043bc24f013f8087f149a021e450bdc85a4c2fb21e530b5687cb416197f018bb185a94150a6b00a780c5d8c16b208c90bdc87fa49a021e853580c5a4c125a0bd2b980c21543f421d4904f482d642d4a17b92680c2d8c2ffe15450f0f8254c5fbe1f00ac80c21344e1969018bff87c343d1a2637047b584062ec6153d04de8c3442c0e1e070a8385bac13d617eb0b9d87aec3df61dfb04c387e6c2bb61f4705f58a404535a580105b885d343e9a1fbf05da876b2b0030a71300085a14779e287ea800c22643cd1600196bf877843d6a0bb50fbf873fc3cce16370f478567c2dbe17bf0a9f8fbfc3e1a1e8d05bb887fe11220b309f7fcebfc16ee08c9137fc7c4463213aff8bbc85e042ec61f81046082d8411920c850b528baa47efe1ed3113f4fdfe2ec616930aa28f5fc184617b905ec85f3417e13d7f9f2c87c025aff09f10bc085a945cfe17630ae98da0416c20902973fc5b843d05367f864a82c545766166516dc4c9fe53be0b62913fc2b041182170d0586859d415220bf0943fc76843fd1307f85608577240ff158715df82e1a5f7f08910f184defe75021da893dfc336c5ee13bbf85b28c7c2577f1ceb155f4cefe16c61e7305b982ccc1366152b04b5879ac75bd31bf8b59875ca437f0cc11f5fc5e0429c20aeb0b758246a757f343f1a804aafe13d60cdb165f87ea2797f16eb0b034b2fe10da14eb050385e042c52091c985fc22143a9216a50add82eec39d609eb0a758336c60a608689e9fc7ba42dd21d990534494fe2d8217809c9fc2f04527f0b8d05bb4c4fe2f320c490f544f8fe2a56283f0599879ca4c7f1cef04bc8e77a547f173105e08d0fc3f6215911d294d0fe3a1217d11c1fc2e443e01283f979d8742412221fd09fefc5ed43be92fdf8e99822cc3d660b330659826cc18d61d6b0f958eb7a6bbf0b3112efc224416e139df9bab873ba53bf0c4b0f2582ccc2d66152b04b5859ac75bf34df04094ab7e730e1cee996fc5e643d5216a90624894e269bf1fad04198318c14c6152313284837e10da085505bd87dec140e1f950b9a8cd7e17ca091c91afcce842df21de11fe482c6c16e209eb0f888566c16613e5f8ad085b525cbf0a6104288fdba4cbf1eb50b5f8fe7c7e0217ae912fc74cc11661eb30599832cc136608ab0eb587cac552d3f9f85cc82b24170a16a90ff982ccc2ee61e0b05858d40418d21e610f0c4e67e16e2365505d64c67e6b8215ba90cfc22d43dc93e9f98b787a3416ee14f9050f8927c3b4216e1116a4f27e17320ac91d6985aa2493f086d1db7887bc7bde33a1150f873ac3db6296f0bed85bac3a361d870ef085a0c3d6a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9eb0b2d85f6c190e16c71f80879a429c216e10fc08230417d20afd215485ee43c8a0b5911d085a4c17e21fd90f2950aa62ffe1e1f0f3c93402d9532901049982d1c39d65d28b254c268c10da17ff2e94873ac29d60b9b050382dc4123a17710b2e833743b520cdb056d827ac3bd60bbb0ecd85a94190a16f118c887bbc11ee15792db0574a610da1f5b0b83876a419ba15bcb294c5ffc43d27489047b831bcee1215bf043685ffcc79267f1048e822d42ef2165d066e876a43eb60cdb0e75827ac173616bb05a382c6c17760b711480877842ee209f10ed087a8410c260410b52822bc9a021d990e9c9b722c05373c93664500a6ae121586bfe4c2d8c14c60c6b053582ccc3e66096b0fb585e4c10255bc984198afa2d7931fbf05da98a22e79308ff05da96622c793688922f850f262ec60855052985bf2db931fad1c5d8d86c3e021ced0e9985994113a0b33053187d14ece151c98ef58201c8393158d05d65fb2616ca363131d08325412463e5915d959b265ba21ed50fb29bec2b5931fad0e76825242a560b3304f958b262ffe54c90eb387d9cd99330d13a449dc248be154c9bbf883054bb121f3525f8821b42ffe6de12c4885ad4176a1dff0b9b87e3c18be0a5f0bef879fc2dfe1eff0adf824742cba1f5d046e833743b521f5b046d873ac2dd614eb0f0d82e6c3db616fb05a385f6c190e290132248fc043cd20c6f05b885b8429c21f8104609aec4e49209050b42822bc3b321ee8b924c5ffc10aa0be9045782bf43b321ee9046285414d01154498426874c2c8931ea11f80879a42ffe0b710a7085dc43f0208c137c4822bc2d0a0be8b7c4c5ffc3ffe085504b482bf43e021d33113382ccc3b6617c10bbc96d843dde0c85210857626ab125a892c4853626576629990f80556262ffe5a892f4487bfcb313153319b08561c170e1ceb04f5853ac19b637beaf44c21b42ffe77093a448247461a2165d0f3f9cc22b5131507344485fac17d6368122f858a262ffe097f36f0854cc140e3d192ef85d22610da6889048e833743b5230810fad5a2262a0e17eb05f58fc02a1130a070f03873ac13d60bfb0fa38a40441817709a38495c2639d667098a758da028e13086d0fad876a419ba2bf1048e5cc2610da17ff042a917c4dbc2091d186887d7411ba0cdd0eff85cdc3f1e0c5f052f85f7c2dfe15bf0ed4887a4116a1f5b046d8336c11ee1ceb0b75827ac2ef214eb05cd85bec168e0c87058d82dc452021de10bb88882413e21da12db098104115e0afd3404d08443ddd480995d983252e01308b50bb2980263e961e2b0b55878d416ba09230b165dfc6ebe24bf133f8c21b42ffe091d186882cf42e7d4bf185038541c39d617eb0fad82fac6f7d5df18bb185d343e9a1dacbaf8c5ffc3dfe09bd059f517c6140e16070e7585bac3eb6091b28f8c76a4c3e30cc10a70507c62ffe0bb50ada85cfadde3086d0bb1821543f1215a92d48859f412fa6a310441826f461a23d090f818281c2c0e15070ef0873ac2dd617eb0f50857a410c20a1b0f4d8256c2b76087b0a7d82fec110e15870f5d82fac2f0233f5046487e84535a16fd0fc085d8416c20c85137f829c42ee20af10af88304c3d261f930b52855143b0a1d392858956c482e25ab10a9f505c6cd624e710f8685eb47ead4e71b0d8909c2ece30c4b05a582c543e020cd50b9982f543e6672718bf985c2c2f920b18a138ddac43f5a0b63045a93ec4e0e24bb105c185e0c116e14f71c5d85de410c570718b9882d8c2a9a0b4d0feb82b54df632ad305a553ec62e620b630bfc820142eae0a2f0b749aec655a6150aa5d8d3ac4f56216f50ac682cbc16ee17af0ecc85de4d6623d7eaad8c7eb416c6087d053e85cbc3f5e1d990e8c8c24439d161b18b6f85d7c77c208b50fe69dcc29d6356b13b58d6ac42d7d56b1845a91ac2cd635ab10f3351ac6d5627ab18b1b96ac62b1a20c0b558df2c42ef20b771df087f343dea6d30be58c7eb410ea16f50ac687bd4165e17af0ecc8d86c7afe1ced3b1885994fc6150b18fd687a24131215f70f7b876644cd21ce8bb98c7eb4134a15a50ed282c5446420c34b598c7eb416c6155d0f2e8288c16320813161a85c2ada6317310f6282714118a17790edb87ba42a160b33053985dcc2de60a512098c78243f617e318599978c616960a2b04e687b52ec630bf3058587eac2f920b190efe82c8ad46317ff0eff87d9c2e6e1f8f062f8297c2fbe1e7f04bf85bfc29fe73912e2885cfc2ffe48512928856fc10da17630bff82154134676d10e75856ec2e0e08870ade873f415fa165d0fae8304c14a61d490b5287bbc2af241d105b88fba42f361f9b1f5f85bac13d608c10b9d87aec3c7661d1a8208551283a317ff0bb896d8411ee084d17c75db4610da17ff0a7582e6c167616bb0503824742cba1f5d046e9f5442dc244d10f77855e4b4a208f73ac89640289a317ff042a8752415fa1781064385a1c3f0208c105b085bac3bd60b7104cd876ec3cb60c852c8085a9411ee17792680879142f7276c12d605f5463f5a17ff042a887a411ee17792d288752415fa1781064382a1c3f0216eb04f58e2ec6c360b710e8d829ec15f61ced0ef0855942cca47c0ad28c5ffc3dde0b710bb896d82a4a316b50bb08c0a410aa7850ae28c21b410aa15b5059e82474140e1ceb3c28c546c110e49910ef05214610da17ff0f8695e442e7e15b5059e82474140e3d19106055e462ffe1e8d38c8823dc7e926e910b709b642e72308551480878cc168e1cfd0e758221adb230b7137509d6461336159b0b75827ac2cb6155b05dd9c382932315e9057e5c64617361f9b0e75827acfd231e9b0f759a402dd2308550ea48324415fa0b31064385bac13355a91a430873ac29d60b9b0f6d858ec167616bb05bd87dec2df60a0705a38a404dbc270912c48c5ffc11fe30d10a7f5c24610da17ff2af0875242f021f81056082304efc21dff0fb385cdc3f1e0c5f052f85f7c3cfe16ff0f7f822bc16e2091d064285974167a1f5d0b9f938443e1a1e8d3750823dc1336) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x159b060382dc44c121530a142c21b43b1217890f87822d492f255792c8c826dc101e1df70aa8859142d4a15b90add873ac16757f058fff99814ce0a0b17040b822d4b2316705ab0292414157e169f0b5f856bcbdb2158d0f8087e04da0a45790a705b41629c24d058f0d8246c39d616eb0a8d82fec2f362b40b482c213464b949058bff822d492f2591905db859bc2f5e65f90637538163a823ebebb02c56ec2d4956058bff9a812cc0b17ff060c9f014fff26a058f1b87cdc2d6e17d724bc997e43b2d7c058fff8225c162e49790af3955e4142e16450aa885a94177609eb040d8566ca89240058ea082c82fff317ff05b09bbe44d1a29ad0b5287a642c8a7579045a925e4baf241f922fc9f7e4aaf21e1ebefcc5d8cfaf20a130f49997e450ca0a1eb2fcc21345db945f98bb185e1c76121deb0ba687d343f7e08070ed6507e660520886bf7cc2afc2d3e0b70b77cddbe48df27578bb7cc22d492f25af9237cc5914caf216a4ad7cc5d8cbaf233a10a7587bac2bd61ceb04f5877ac12b6153b0add8221c2b0e1f47049d8a6b42d4a1e9904a29cde4142616130f4985d64d6f21e8304be87df49b7232e50ba4828e498f16b798bff8a1943c3d73798bb185ffcfaf20bff18005f5e666c26d78aebcd55e43f6d6d7984368215453c17579840f955e68b7232deb2bccebac2b754579848d85bac15d63e52b4bcc8ccc3f614979845a8899ca2f343d91c32854243c961f010b59826443ae617d0ab3cc7eb4400e20d30ff98282c4dea1fd3059985acc2e86152b0b35873b414460c62a63cc7dbc3cde08b51432591e63d06175d0ac15e1e6130a16a4ac3cc5a942b761dbb0e7585bac173616c705b882f343ca56fb984798debcef731773059987fccfb3147b98a84876442fa15bb98f39875cc166616b30e998282cfb3143b98fbe965642b055db98ba082d042f714db9843685d8c10aa3990b2dcc9edc8b730b630ff98282c166616b30a95825ac2cd634df3f5cc204c3c463298b75cc5ffc3ffe29010a9987d1c2d2e08f704f587bac67414ab9851085e02e57314f90afc85be43df222d4be5cc73ac3fd55cb9bd2c87eb2d973150712b4532e660a634811868552e629d61ceb0ac38cd847f2558b9847c82be43cdd48b985b193ce4843208330ac98298afe73166b0b598792c9b114f398fd682d8c3afa0b7d300c92fa463315b398bff95f643c3d4b3985b187ffc2bce14f90b7c8285c182e36651af0874ccca322db9059987d8c10661d433f0c82c142cca21b93fe4504e62ffe1fff3b1c85a5c156a0b16bb1cc5ffc176a16b50adf518e62ffe1fff0bf382ed42f9d4a398bff87ffc3cfe0bb50b8b508e62ffe1fff05e08899c70ca0c4b0f258252c166616b304d987ecc3e9615ab0eb98582cfb32799904b0830d42c6a17650bfe55f66116a67d9b9ec874cc5b72651935ecc2ccc12865bc8b9ecd856416c553d9845a9fb22c7b357990fd850f66116a7258beecce1a42ee55dd985b98cefc13661fd30f11879ac18c545d984f987fcc2a920aa8b4ecc5ffc3ffe16970bf398766839241d985fd9d364100d5ed98fd6874cc3d660b3304d987fcc3e56211b189f873b2d5b31fad0e99854ac6a721f00b16cc78a43f7142d98bf285e02f9b3086d04c187a0c2d3a43c8ba6cc73ac3bd60a0705a385e1c583158d99a4c87d1ad1b30b3304198750c57d150d98e759836617f641c8a06cc21542f0214eb0e758286c2b7664990fd059d66178227b73dacc7fcc14160b330b59874cc2ee61d73151f50d6610d21fa905a48aa02dab30b470fa3873ac13d61f5b0f7588bc2f2b3084d047b5656610da1e9d0b4e8794ae2b36ef12fb4929a2c2b35e590fb18c9fc9b115e599e6b9ea02dcb31fad05b28d8c44ea222990b329e9663d663e5904d98248c4d9172598b9882f043af222671c328312c14961e4b04a582ccc3e6616b304d985dcc2be6174b0eb98582cf7321fb0a02cc5ccc15661f330b5985f2c13963fdeabccc59e4687d679985fd89bc43ff57b998e8485f443fa209110a7887dc43e0216412ecc5f6666b0e1f00aeccc7eb42d520aa90bcc855242cca171d0f6a5e6663eca0c350620821042d5215c50be8586663bc208610f50830d47a8208d4a74cd36243a661733113382ccc3e660bc105a58232c3d9e3d090ef0821843d420c350b0a823529933327f1a6f9aa02a93317990aa459266110a16a4a24ccd37cca3178998b9887eb416c64d890e9985ccc11663e59059987ccc196609f30a8585dac10d608f30485875ac16461fb10409831b42e0a09a10f66820cc2f263d3f3a8cc750c12915519a48c8be62ca330b63045992a047cb159199133953a2d23335c10f4d5246616c61e2314328204c5f5e35e0bf0cc7eb416c6157d0ac9820cc14c60c6b0b3582ccc2d661d330a958792c6bc2311b0e76508663f5a0b630bff9806418960a4b0f2582ccc3e6616b304b5826ac2cd6081335f485df2c0335fe90fb28570419295fe98fd682d8c71761f010459832cc3ad67de904099afa6163a32b4a5f4c312c1666152b04b58961c39d97de98fd682d8c3e02361b1ebf822cc39da0cb3051194a02b3d31e9b0acd873ac13d60a0705c38c3442d057ee98bb1820a43f521f5b066d873ac13d6163b059d82d1c177615b90b4985a94150a0b58a174c21b42ec60ad3056e8240a99d309eb13df5d3a660521586aa74ceb2470c964e98a9587cac166609b3062587acc3e0239990fb2920242b6d7f6985618298abed317ff0eff87d9c2e6e1f8f062f8297c2fbe1e7f04bf87bfc29fe77090adf955a4182a6ca9325487f1413466568aab4d8f24cfe165698fd6821b42ffe0c15045a974a4ef521ceb10f49d224c7920b9b047b8247416e217790b2e85dc4e61260410b8e8fb8294d31fad0bff98b242d1260290eff87d9c2e6e0c5f052f85f7c3cfe097f0b7f87bfc29fe65290ada85ad483e215bf3654992a43f8a09a33bd4c21b42ec608552e94873ac29d61e1b05cd87b6c2c760b3b0b5d8281c168e0b71048e87d7419ba1da9046d8336c2dd6) (ReplayFast.packedGroup 6 0xb330f9985acc13660a7306398282c3c960b730b548801c2b921d5d0b288225417a20a650b8857ed63f5a3631275a873b411ca0923044a8325414ca155534da829ac2cd61e6b0f9985acc13660c730e858282c16e60ae9100382b14b36b17110fe85a6d6e96a0c6304b5820cc16664234a0dac75f41892313f1b34873a29d6b152b059582ccc1966150b0635875ac58a21f0505be82ba2a56b7035041358ad6c9ca6415325a90cd2b96b0cd304095b2d63dca095d3a5ac2d8c52320c62b25ac54ac1656361b0599832cc3b821ff30a8582eac18d6090b10038c4fc2d52358704a0829a4112a0c950532855543aaa0ae90b6287c14fed1433585b185ffc3ffe4fd5061b82a3c39be1e7f0e7185c5c197e70350abb82f042b1a42350599874cc3e021f81271ac78b45a3176358f1682eb417f608070e75877ac140e0b470bc397852a46b17910a72857d2846b1fad0ff982eac18d62007189f85aa439da1d5d0aae8225410c60a6505615c0d6109a387ca81ad72e458a21d7d0f828250c10661792a7eadfd543d820bc11af0874cc16660c6b2eea5af563f5a0b631f2c8cfa41026155305119b092bbab158d0fff9a854c9aa49d53f6a8215c2d1e178f2eb282f9a93ab1fff04eb82b7c17be71650a8b5fb56f42a51153b6a91264f5a976d58bff87ffc162e387d0adf5eb563ffe284105fd87fec39d609eb0a7582e6c2b360b711b4082244142e15510498593563ffe1d7704db859dc3eee15e70ecb825dcc14a40d5ab8482feafeab7bc5370a87fcc14160b330b59874cc2ee60b0b0f45875cc3e021f810ac690d52c6ab084d0ecb50d562e621fad29ca98d144ca61fb10bb8874242fa21fd10f48879043c220911044a831942cca1ced0b2e96e549cab086d0f1682eb417f617fb04038301c39d616eb0ef585fac173616fb050382d1c39f617870fdd99e549f2a68550bd2821941219685585b89215610da17ff0b0882cdc3e6e0af5048e87a744ad14f958ab78a6b43ef21deeb3cac5d8c2e9a08cd0a7a56e5610ae1e0f0b47878b4733d53958b98821b42ffe6a150f1682eb417f617fb0ffd8201c39d616eb04f5877ac29d60b9b059d85bec3a760c870f838551c2f0e5315388a856243b121789042b85a3c2f1e084f0af685fb4136e0b710bb887ec4a12a0bbd2abc94b142b06080f0bfb936e4879214f9051c542562bf26f15040785544114617b8b78ac27242f0a08510b5c8308c12c64db90f4187bf43c0623870efb54c5610da1fff0bd2821942a2e16770f0682434b82a1f61061187a44139209af05c285ae2e22b7a150bc0544562ffe1fff04bf8e1f43e2d5e159128895a2dc2b1fad189f85aa439da1dc9230ad8b143e017a158fff9369413cd6a158bff87ffc3c1e1f1f052f8785c70fa0c76ae0ac21b42f4a08650bf785544121964158fd68312c12960b3304d9874cc2a56160b1af096512802b16a90b2085f44dfcb15093ef253f962e2220b2bbf2c5cc4bbca1ff3050582ccc2d661d330bb9875cc3e0247b916789f7963a121fb0aef2c5cc43f5a313f0b54873b43b9208e50aae8846c3e0208950e99822cc14ca15550eaa82ccc196640590a85823cc12161d91053487ec4d5cb1705057452b963f5a0bc1054a832542cca6ad9059987fcc2d521d5d04a08fb82c9cb08b521a287b04178235e10e9985ccc3d660b330f99826cc18960a2b0635821ac3e56158d0fff9d594a4ca08570f0782a3c2d1e178f05f3826dcbacb41650a7c91264101d75658fff8275c3e3e1cdf056f82f7c2a2e167738b2d059429f244990bf750596ccca1ceb05cd82dc445a22d211e6885eb2cccb0855050d8546c3d360bfb0ef08d8243f4152658bff87ffc98ca1e7f0b8b8bb742aed4c658fff95e9413ce1e170f8b92ce42bce1fff224c8285c2aa21d310f4d8566c39d609eb05cd87fec4b9957a58bff93694d74a097f176e875dad74b17ff3ed28297cdb4953a59fe482dc45b262408bed2cbb7418ee6da58f7a996929b4b17ff0f9b8bb743b2d65a58bff94224834a08f7224c8787c2aa214f91fe489022834b2edd0fbb912647cb27225305282fec2ff608070e7585bac3bd60b9b0e7d8321c2e3617870ef087eb410da6d2505b8831942cca1dcd0578873b42dea165d26dc88114123960a585d6824b48c497f258bb182fec2ff608070603873ac2dd61deb0bf582e6c168e0c870bc387eec16e216933ebc8321464a16d258fd682d8c162a17650e7682c8c3afa09530fb19189417f608070e75877ac1736171b05b8877842ee21ea104e699b228c4b176305d685eb42b9a734516905c8963f5a0a65058a85d9439da0c493ef05b09639da0b4305315d0962ffe1fff059787f9cd48a08aeac12c5ffc3ffe58c53de2824bc13ee1727059787f9c115e0aaf0a978322412b2153323225ef162ffe1fff0bcc90d1418ce17d70f8787d7c177e0abf0b4f85afc137e0b170adf8322412b2153329a29bd14c68a1763296287dbc190a0a853f7c82e6c18b61ceb0bf58221c2b0e0cc73ebc85a4c13a660d8a962d211416c562c58fd6874cc3d663e590599826cc3fe61f2b189f85aa4f18b155d0e7656316a18a179921a2904e42d7d50c58bff87ffc165e1fe705da822bade8b09772abc9a412ee8b35192ba2c2eb42f5a092d0bb1877342b9a7ef939a2c991c2d2553458b5094512c68b7b59196f50d163f5a08b511339c5141896094b0599826cc2a56160b2ca2cc4fc2d5249459bb0873b2e28b3f0b0f80545162ffe1fff2522824bc13ee0b2f0ff3822bc155e152f2322c22d444ce51793522d97e43b6d4a458bcc9b614a70a6445045a925e4a08a591904db99e142df217f6b222c2d8ceaf255790fbc87dbc908b20d30fb1959e2a08b08b524bc96464967267852bc2975e43ef217b6abc2c53e4f70967859972875f47d6d7b858bff955e4143e1e1f0a8f997e2a70b1f5f24bc955e42cee14f90bf75b616850a7f0504eb87c7c3ebe0adf0f6f822d492f255792c8c859dc2fde09af0426855442c8a16a50add82eec3f761ceb04f585fac1736))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcd04c290ee2afbb17630b499f5e42ba60aa305dc5af7610da0855057685a8cc3ba17b90fdc82d643f8a7f2505e697b7461a222f105d48c14c17b249dd8bd082fc2e3bb1e2d04018837ac3bb086d066e87b7413055edd86429fc942e920a910be1854e2cdbb176305d685eb4125a35a0b56ec21b412b6153b061c858e410ba1748be6ec5cc49aba5b5d0fd88994c8c2954dd843685d8c17361edb061d858ec16760a0705a382dc42cd209990adc824742c060b590b498321417861f7d2c3c56d763f5a1773047982ccc19661ff3045982cacb2895d5d8ef085e3466814d5d8b9887eb416c61f310bb8826842e0a1d090be887f443d221e110488853c42a22611d304e87fcc10160c0b059987ccc19661d330bb98782c1616152b0b55825ac3a161f6b0ec587c04af321f8124a6859041082749d0f7482ba43f120c490534873b4183215fd058c8597416ba1d850fa283114184608130bc98790cdd3a559d19b08587c2dde15870fbc873acd939559dad4e87fbc2ede1f79364e8c67c39d616a504438561cc1b27cd904968cbdadd3b0a1105ab8755c3ef26c9d0f1c873ac2a755a9d8bc68b4644b82092d0e7582dc417f615871b3c85eb2d93b0b5b059d98b62e93b1fad05b182df43afa08130e76827f416ba15530fa985f12c13b1fad05b185aa465be16410f80874cc2e6608b3055997b6416661f33065985acc2a1616730bf985f2c12161d6b04e5859443f920a690bda82b942aba0ae904fa82df4105a0812b08ed78742d521641230a578762ffe1fff0ff98202c18160b330f99832cc2a96178b0ba582b2c2f2a0cb5056a875f4d3d95c1d8b9885ffc3ffe09d529f687fcc10160c0b059987ccc19661d330bb98552c3a16178b0ba582b2c3e021795065a8994c3f6209a10b829a7b43afa0c490f7454fb62e621fad0b548c4fcc58a1f010ee4859044ca61ced0be882cac3a122ae8b4f6c5cc413421d090fe8853c42a221e65046a57bb63f5a1e730eb982ccc2d661d330a958282cb2895aed8bc68b6cad5db0c152576c5cc43f5a764d04ea91db43a020b010bf087f842b621db1049b822dc17a21e730eb982dcc166616b304d9854ac14161e4b0f3585aa4627e1ced0aae9a6d28edb17310fd696ab4134a15a50ed2853b43a3e08df04ef820fc2c021e6d0eb68225418960a4b0b258792c12960b330f99832cc2d6609b30bb982fcc3c160b0b0ad5825ac18e61d0b0ba585eac3b161d730b358582c2d521ea91003901b43ad20b690ab4829a42daa0a19243687ec43a12408ca436c2d8c2a1217c504c98966280db17310bff94eb4dd5a09a10bb487ec42a1279ad0be882ff410121591060497ab2a75b173105b182df43ed208133cd687ec43a121fd10a8882b0c656979ad8b9882d8c2a120a450be885f142b2208090ea997ab63a321fc8b756c2ba42daa0ac50b62946343fa20c75053156ab62e621fad39a692cb42d12098906078223c14020b6d0f5487fcc10160a0b0b0582ccc3e6616b304d985dcc3f161d0b0eb98252cb65a1fb123dc87b94192a08950aaa8755439d15b2d84d085c1411d14b2db1669f4b416c61fe3043f98ad2fa5b173105b19b0b42ff20b9f065887ac4c82a4ae53d16822542cca0a650aaa87554ad9a56f5059985aa43a6617730a9587c043b922940bd16d28b42d52313f2666528b63fe6080b059987cccd5b21d0b0ebe8a282d85b1fad05b198ad43f7a0a6d0a719ff34999a16a90ff982ccc3a66177324a687c02ff9b56cd0599874cc2ee61f012ce6825cc3ae60b730f9985acc13661d0b0bd58282c3c961e6b100383254112a1d55053282ba4158616c50531567362e6226530fd8826842e0a1d09057485f443a1616410f998202c2d5156cd8439879cc2a160c4b064a822543aaa0a6528c682ba2c59b17310fd682d8c100a0a7d315a533362e621fad05b1875741282361b0f80873b44c821d330b99822cc3f7a0a7d059987ccc19661e730a858212c11e61ee523dc87ec413426ae4b9a6c7eb416c61fff047682e0c2f061e9732a682ccc18d60862b2a6c74cc3e024e4d1ac387d8414dd494d8b9887904128216a9050585acc3ae6265330265393650620a0abb26c7eb416c66f8d0fb6823b4170617830af18778c116e1dbf045a85cc4ff1a0c9506258792c12960b330b59826cc3a6617730eb98582c802a1f00b026c7ec43a1217d0bfc6c7d94bf1b38bb04315be363f5a600d334697a343fe6080b05058582c16661f330b59826cc3a660c730e85875cc12967e8d045a9c514152a168904c482994a31a14e90baa823a2a31b0ac50a8285c14b3697e8d8b8794832bd1b1fad0b548801c627e1e892b8659a362e621fad04d2856943b4a1d1f046f85d7c112a08b506258292c3c960b330f9985acc2ee61f4b0ba5875ccfe1a1fb104d08742411aa408d8a7887f42fe1b17310a8485f4410120a09061a55c363f5a0b632906822d4868a64e90fde821f418fa0a7d05f18538ccc1a09410f80874cc11660b330659821cc3ce6150b0625828ac11e60a9505329383413424fe51ea053836f81a0ae90b8282732cc1b0c95062582ccc3a661f4b0f80831041469520d854f87afc197e7bc4be06c7eb416c61d5d04a087c046c361d330e7682ccc3f7a0c7d0f5f82d2c116a0ad4b006c5cc43f5a1d01058085f843fc2093705eb82f44116a1e730eb982ccc2d66152b05058792c2d52313f064a8757439d94df58b9885ffc3ffe62b5045082a842f620bc70b1382e9c3ece0801045885ac4a56a0bc120da90bd2edeb0b65064a55bd610160a0b0f9985acc18e61d0b0eb982ba4158a15052cda50bd63f5a5fb525ba854ac3a560b2b059987ccc196608730f3987fcc18960c6b0b398212c3ad616a910039d2d42aba6b7505e885c4414ca089510cf82a52d6eb1f390b2852dd63f5a1ced253a915d41896094b0599826cc12d6160b3a5a855742d5145758fd69a6d42aba152304ae85aa4a58a08950ff98202c14160a65059987ccc2d660a730639875cc2ca2171105e8529d63f5a0c6b0535859ac3cd6) (ReplayFast.packedGroup 6 0x1dd10f489a84cbc2660930b7382ffc8a260996b049c5ffc3ffe5d1304f382f9c3c2e15170f8b82a5c2d2e0a17040b854cc105216453f7487ee461a23cbf0b9d5744e2d4217ff228987cdc109e1fdf3c895144e2a667e12bc89c5ffcc22629010a999c564dab21e1eb089df84ce2b25d82bf09c2ed494255e138fff82bfc12ce1e3704c787b7c112e5583377898b22d4271d9939385284e3bc2151b0e8d82c6c2e361f1b0e7585bac13d61deb0bf582e6c2df60a0705a3874ec19b617bb040387e1c9f2a33612af199f8c15fe098f0f6f8e7c2cfc7086d0bb19520cbbe20b7136f18e7c42d2615890bc485fdc130a0a38b6f1c21b42ec60a433c415578e89061e36b2f1c5cc43f5a7de90e76820cc2eca1e5d053182c543a861e550b88820d414121dd0bb71c7eb416c617ff0fff9ac8ca6c6087d063e82f8c2fc60b670b7f827fc3efe0c970f5f85cbc2a660bb504ac822d4e1c64f23385e8773ae1c7173104d087c043a661733045982ccc3e660cb30f398232c11e61fb10a8485f44141208090b1a54d8e2e621fad05b185ffc3ffe59a30ec18578c3bc60ae7055b8593c12be0a3f05bf857fc2cda156d0471877fc39fe1e970edf832bc2a660bb504ac822d4f0861ddd0b1e9f2f4824609a10f80874cc2e6608b30f5982ccc3e660cb304d9879cc2a160c6b04798242c3e5674030fd887d142d8a1dc505e285f443d22159104048247c11f261432bc1825f413061efd3938829a414de14e904148300c2c8a1f8905d48d6a4a9b959a38bff87ffc81461f35045a8319c177e16bf054f832fc2a5e0b170adf825642a667f23395193c8ca17a7cbcb951c7eb416aa1d550f80874cc2e6608b31f2c82ccc3e660cb30625831ac2ed6084b0eb582254a06a095d0f725028ebe467f239b0d9a48abe47361b36e19dc8a9e47152924915dc8eb64642bd0fd682a54957a35a4ad91d52f4197d6b238b9887eb42fc21fe1049b822dc17ae0bd1045a879cc3ae60b330b59854ac3c9630673491cd6443f594923a091832bc2e5e74bd0a975048e3f5a0b632c4187ef412fa0b7d0ebe9ab0c3f121fad05b185ffc3ffe7dc30bc187e0c15ce0ab70b27828fc3bfe1cff0f4b854cc176a78430eee8560ce086158705c3823e439d609eb048f853ac19b630530f8085ea43a661733066482ccc3e660c6b04c59d00c3e8a0cb8bee1d970c9b866dc3aa5e82a7a9b871fad0f809790c5dc165c38bff87ffc3e6a08b5063382efc2d7e17d704df82a7c197e0b170f8787d7c2b7e153337a19c10c117a4cb936645ab0e2ffe1fff3d7e9ad0c3e6a08b5063382efc2d7e17d704df876fc197e0b170f8787d7c2b7e153337a19c10c3bba08bd265c9bbc4d9916f43847c8207c3e021fad0f599946413660bdd13645ad0e3f5a0b630f80874cc3d660b3304d98322c18d61f2b35219850c15f25e430e7682e0c3f06740304f79450e2d8a09d8b0a1c7eb4dc861ced2f21c2f74a8856e438bff82b9c156e164f051f877fc39fe153329215a90e3ffe1e97325e82c5aa4871fad0bff9510c3bba0bdd0e76877fc176a7042aa21de10cc97a0cbf3ef45e10e3f5a0b6305c185e0cbf1970438ac18561c170e1ceb04f5853ac19b6305317b85de0edde26028abc1c561c170e47838e75827ac29d60a07066d8c14c73e153838bff87ffc2f8e0bb504735760e2ffe1fff05ff8297c8d0555838fff8259c3c6e098f0f6f8225c2f5e0a1f0414859143f720b3b0b9d873ac2dd61f5b05758c14c3f51468384bf87bfc2d2e0c6f0f0f820a42c8a1fb93f7485cec7e223052b641c21b42b121d8905d45520e10da08653c415120e2c2278838ac687432b107780327d887eb416c64903053e9aec42dd20cc50e745bc0e3e0a3d3ea781c5ffc3ffe1f35045a8319c177e16bf0b4f82afc2fae09bf058b87c3c3ebe15bf040f854cc2b1a593d05b887e6c6212590384f587bac60a549038fd687c043a6608b30f5982ccc196609b30439879cc2a1608ab06358242c3ad61f2b1e9f85b14a31a0a653a0199cf439da0bdd3d9e9af52e8071fad05b182e0c2f061fa2bc01c5cc43f5a56fd065882ac43a1261fd2ffe829b4fdf95ffd8fd69dff42cda7efcbbfec5cc43f5a1f010e9985ccc11661eb3059987ccc196609b30f39831ac2ed65efd0435875ac3e561fd1041e8227429e23e59224c8cad4a06a0b22b0fec7eb418da7efd956997bf63ce609f30fe882444129156fdbbde9abf4173e7afd8b2f9d2f4153d6afd8fd682d8cb1fa0c7d05f18538c3d7e08b51cbe82ccc16960a2b066a82b5414ca09ccac7edecf43f5a0b630bff87ffcc4fa1d8305c185e0c15ce0ab70b278257c147e0b7f0aff877fc39fe1e970a9982ed4bf1a1ddd156985cc43ce6150b063587e8c3e8a16c50ee282f1415d217d10f8085ccc11661f330659823cc12161fb10534820242b227271048f87bf42b1a08f904c1964f45b81627d8b9887eb43e021d33045987acc16660cb304d9821cc3ce60c6b0479875ac3e561fb10e7685424107a16490fe89af542e2177bd8fd6825b42ada0c6d3a5e82a7c197e42bd05ee92af4db7a1f00a1dec79cc18d63c190fe85b6f63f5a0b630e99822cc3d663e590599832cc13660a2304ae821cc3ce609f3063585dac3ad61f2b044a9af541026095528c6820ccea321792a55ec7eb43e020c9504ae8f962857b2ad306255f2f62d9e0c570ee787f3ce97b08b52a5ec7c04c97b1fad0f598899c13660bdd041e89b22e17b163d285ec5e64d5d960bd8bea83352817b17330f805fcf64ca6150904c8879cc3c120b330b7959cf6107a0b43054e5ecf6197e08b538385acf6c8f2086ca59ec5d8cca7a08870e758281c168e15c70b4987914125a1ffd1349594f610da0855349e9b5e2b27b713d16305a4f62eba16fd0ac15c4f62ec60bfb0bfd87fec100e0c070e7585bac13d61deb0bf5853ac2c760b3b050382d1c2c36165b0aad874ec190e16c7066d85e1c3f76483d0b4285a943c8a169305e68a652907b503d0ea88d462a07b086d35ee824749fba7f2505ac95f729fbb)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b230a95874543c2a0b331bc882d2cf9a547ab8fd682d8c3f7a087d063e829f414da1dcf057782be47a12752b0ef087afc2ef21e8d0f5082184116a41ab3b7187854859634a1051a506ae3eca0a350fa582ccc13e6150b31e585ba2cd571f7905a79eaaed2461e8d0a9582cac3e560b330659826cc3ce608f30f599662c576617d13255d5e64f31544ab8b989cf2c2ef2083d349187a342a560b2b0f9582ccc196609b30f39827cc2a1608f3048587acca65609491e9f82684d2f1532b84be8560c2b0e1ceb0a758e82cfe454d2b8bbc954aaea572bf13239554ae2e62083d05ee9a48c3d1a152b059587cace9960b330659826cc2a1608f3048587acc3e020b9104c896b24b1721fb138218268412fa3d3eb115c5cc416c6154d05a6821fc18fe1ecf047782be4e0863d093491825f43bc2152b0f5082ccc169616d5048a82b52df9708cf2a25829daef97291905b155f2e3d9e544b0abb51f2e3dfa0982bde5c7eb416c61f6d04f19bd2ae79769231b708aecac7971fad0e8e82522fb97158715d08e782db97086d0bb18546c3e361ceb0bf59bb2af397173104d08cc02d397086d0bb18546c3e363d090e7585fac129e6ecb850382d1c3f0e2498ab65c549c164e46cb9e848c424b59739e10ef05ab2e3b322f61184882ba2a59728810b2285a92859715f30e85825242dd16ccb8b659932c3d9574cb8a9582cacc9970b330659879cc11e6598b0be85232e39d614eb10a95432e2ffe1fff065a85e543ea95f4b85be85e4ade971fad05b185ffc3ffe08ed0ec182e0c2f061f830af18778c29ce0ae7055b8593c12be0a3f05bf857fc2cda0ae30eff873fc3d2e1533064482564176a5c4b272587cfafc9717310bc88764466014e4b8bc69092ca1123ff9292582fec3ff61ceb04f5853ac48f1524b85d68b4842f59424b9f9a8854af89709c10f805712ec89614f72a25858f43f9d544b8490887a2c89717510bbc9862c116a5f8b0edf5212e60a61eeb05f5827ac2fd67f8b8fa39b2e2bf17163d29b987f3a9f17538b0479832cc1166163d3d3987f3c2fa208f91c1f8247aa717163d0fe7823e415f2091f04f79362e2e62598b0fe885f441222798b8ac887ec2b3176fe50b985a62e13f257832a5c8c14c7d65618b8b1e87f3cf4e6400b04f782be4af06704304c1825f43dfa440b2a85879cc12e60b73059987ccc13661d330f0587d2c2be61d0b0f3587c0412921fa30b6290c2c60a614eb0f7582fac39d609eb0bf582fec3e8e150712b48cecc3b7e0a6f0ac687d942cc20bad0fe6878d2861731091e84877843d4239e11e9f832baaa1717d12f0587c043f020b91048f85e043dd609eb0fcd82dc42b1a593caf05c5cc411660cb304799602c60a61eeb05f5827ac2fd61f470a83895a498160caf3b7195ecc4ca62518a605c5d8c617e14fd0ae985a4a88171ec115d99602e62123d090ef087a8473c257b306575002eabe66f730f608aecc3a661733059987ccc19160c6b38398262c3f4615050fa2857643ea20ab9048f823e4cf3275f38ac698292abe717310f39825cc16e64a73059987ccc1366091f0e9985dcc16160a8b0f35823e43e021fa32bc187e043e8a16c50ee28260c2bb209d90f7e824443f121fb10bc0853ac3dd60beb0e75827ac2fd61f5b0fa38541c175233b312b48332414de22cb0edf5bdce2fa256730599831ace0e61fa304b487d143b8a43733b7194dce83b2158d182050dce17222cf1132997ecc3c8208410b208247c3ee608f90f9995e0c2e1608cb04958260c2c5a1efd0f1a82c643b7e1e030537559ce3a6617732fd987c02f4e717310a8487424b0e54a738f3982dcc166609b30e9987a2c3cd61f010fd182e443e8a0ab8b239d5e0c13060a031834561ce178a1fb13eec9d00ae0e709f30645831ac3c9251430fd157ece2e6226530fe8824443f6157b38e999aecc166616c506359d00ad7671d33045982ccc196609f30a858242c12923d3eb6d9df54cf36649b30b6787b3cd2466d32bcd9c5efc2d7e69232059526ce3ffe6923385997acc2cce6b330b8b57ace89326bd51f2c9d74cb1727ab327998319af56717310fff9accc13ce0be70f0b8545c3e2e0a9704cb82c5c142e34193c1982dc42ee21fb10b888542410121dd0b859c5ffc3cfe15bf2059d1264d7aa3e593ae993cce9e7278333d9985994c17a0b14bd99df7a412926f02b599c54cc176a43330ebf9b4cc177d4333a699830dc2fae6d33a24c9e8ca9a6759d32099914cc89326632a299c5cc416c6154d0ea682d34151e1cdf274c832fa8267086d0bb182074183a167d0b769de0ce0856633a51987d7cf4676bd51f2c9d74cf8654a33b5ea8f964eba65c330f879f0ce10c27832ae19cf42454321de114d682184f0660abf29695e0ce2e621fad279c9fb249fa61f310b829e2647a7e32b5044e825229fa7173105b185c443f6215090ee88282487a616150bb2978c43ec60b22a1e9c7eb4162a1e350b328797439d975d385b18e65c10267de90ba18cad2b3a708f93f69877bc183e161f0bf78203c95a57ed38b9882d8c8932094d0aa687534169a099f0558826c4cca60cbea569d194c3bc252d38ac69434ca11230d0be69d5e0ce086098304be87bf410c21ed50f1a833343f9a1dad05fd8d4243ff550d38ac69829417f617fb0403873ac2dd61deb05cd831ec39f60c870bc382dc42b061dcd0578936e467ea16f4bea9c7a84134269230b9882d8c2ffe1fff2129825342a9a1d4d05a68599c186e099f0bdf879fc13621717251c832fc2a666653b0cc9194e2a36171b0e75877ac1736080705b88773487c142538b9885ffc3ffe1fb10a849ee4c2fce15cf0e93820bc14ae0bcf0be787d3c139e46390b67854cce96a449935ea9fb24cbc616650ac69b492f72717ff0fff9d2d489326bd506119c64c18ce0bbf0b5f904e42fae09bf058b87c3c3ebe15bf040f8778411f23d08b8c9c7eb416c617ff0fff93ce4fd9265e30636854742cca0b23058a8254c3ec632b5052282d4c3aca09cd0f2185d0c113a1f550b88962e42faa) (ReplayFast.packedGroup 6 0x24373b2350d1e2e621fd10be88790417227647044a8312c3c960b330b5985dcc2cd61fb10fb8853c42b1a4e87278185f5c91722dd0bb23c31942b1a5187274382bd49e0617d70f21992f4192a7f3906258298c1666096b3be55311e16c6163d05ee9a48c14ae152b0e9582cac3e5674cb059987ccc196609b30f398312c18d608cb0435823cc3ad61eb32cc59df2cbe0e1f010f2082e441082158d274393c0c2fae171506329461c15ea1e430fd182c8c16a6175312a05461e29f61cfb0e7585bac168e17fb337d53a1e3c5a41d905d655a1e3f5a0b630fff96c1c170617830af182b9c12be166d0f4b9e9cc990e1ddd37a55321e10c60c6b0535859ac3cd60b330f9985acc136617730af98282c16e66f070be857c1e59e21f00b783de10c2c825fb339bd87f3c155254990b5456c1e2ec61fff277d830143c0a15a704cf831c43c2e29ad0add876ec2f761ceb0b75877ac29d60b9b050385f6c2f0e46070fa7858f4ac0e3f8539ed925e4fdf15607a85e858bacc0f720724fd5181e60a62a18bd03d5e0cf00d5a078fd682d8c9a761cecb903c7eb429ca17911bb89d32cd99616650532873b42f6a09231ad8877d2f00f6b9b377d5601e2e621fad0fff952ecbbf62cf10f39875ccb7720b330b59856cc3f660bcb0f25822542cca0a650e7685ed43b9252350aa0858243ac15dfb8fd685714b3161773059987fcc189616a9044a877246b4949fb8f809c7ee3a665cb935ec8c9a283f71f012d5d85994de756efba4259d4aa9df71ef50b509ebeaadf71e2d0ed659bee2ec6158d11ec5ebeeedb670bb32bd87774f9f67f22a97dc7eb43fba0a3d0e765f3ee2e621fff0b1e9a48c2a561d2b05959d32c81360b330f99832cc13221e410420879cc119608f30fd89662c2ee21fd104789ec6c162e08b50ac68cb44a6f5737bb03d9b5eaa6f70bad0fe6897043c6a1ceb2f0d5b5ee2b1a17ad305287734f2f5657ba9dd965ec8f75797b9d528c14ab2f717310fd6961ece2f708b511339fce491721f6526c48312c3c960b330b5985dcc2a56096b0eb99662ce96a1fd1132985f443f621641042087dc429e266c92a3dc599439da0a230f2e98022b0f71fff0b6782c5cc0f6158d2ba2581ee17f647830ffd5feee3ce60c4b06358225414c61e4105e285f428f771fff2cd19ceecb3756bbb845996984d7a973bb845a8b3aaa77715292c1287ffc8b7654bb2cdd5b6eeef962653053182dcc13661e6aa2ddc7ffccd7659bb858b9a6ee2b1a57453a5d82fec100e1ceb0ef582e6c2e360b710ed0875043bc166bb845a8899c857a3864ad5dc7eb43e021d330b999bcec16661f3306368312c10961ee5044a5d2ee2b1a7744aa5dc22d444ce08b51c3290f643c9631bf13295c2ee3c5a63db0eee9e0ec2a5241db2c9d5bcee3f5a0b630e99822cc3d663e590599832cc136609f30ff9831ac3ad61f2b3be5873b414c64d3b851185574102616a905548750ca931593ba41d924ead2770c690e8c524eeddb6713ba0e4944ee10da176305fd85fec39d616eb0f6d8281c168e17db39ed85a743d061e030501879a42d261e851fc2508ee17326c3b2eed9dee2d8770b99321d530ee686a0b430aa19c0eac877494d1d6482252f0771fff30ec85f9c9077158d13425c0ee3f5a0b6323ed873b439ca089506258c66416660a2333edc25ac102547db8a959d32c16661e41062582252e7b7086d38ee82472c7b741db286c9f76e140e61daaeedc7eb43a6608b30599832cc3fe60c6b0eb58846c3d5277cb0e768227414c561db85a3895a283b751c90bc35fb6e3ffe163d0bf35bb6e3ffe50bd0ff35db6e2e620b630fff821542a9a1d4d05a682ac413621ee30b8b9766c13aa1e2d25cd9ee6c3d9e6e5b04b490d6caeb615870bc3873ac3bd614eb05cd82dec3ef60b47040387e5485b23780abadc21b42ec6158304c1853f411fa0a03040185a4cb1b2091ca1add00a49cb61f610ed796ee46b0e0b990b6487fcc16661e0b0585831a4e0b61efd048c854642e8a08410be85b96ea17a1d2ea72dc7ffc12d2361b0fb0876bcb7720b99382d87bf4b0b60b330fd9829cc3c160b0b0ab0831a42a321d19056485d142ca217d0ac2dc2ecc3fe60b4b3fcd5c16e10da1e830b4e9436441bd7f9b8fd687ffc42360b990e7687aa4193a171d1f2f5ee6eaf06439b35cdcafc461a14b9b8eee858f43d9e578321cddc10cc9360982aecdc32fc116a64bd0f8087eb43eca729b3f9c9362484720c4b0f2587b3c166616b32bc187d2c2a561d731f50820d4186a16650420873b42fa21e5d1e0c5ca6e3bba163d349187b3c3a5657830f998260c11961efd041a5926e2ec6752b0f1690764140630530ed687bac18a634f6a04dc54ac16560b330659879cc11e6598b2fd959c6e2f7e3e3f34915ec6e92d6581b0f609b86ca2360821182995e0c15d61eeb05f58260c2dd609eb0bf58246c3e8e150712b49246e676614e0b88dc5de4d645511b8ea085e042e427cb90a755786e2b0e47cab70dc31e4ac361ecf3bf55586e2e620af92c5c82bbc11de1557045387a34d24674cb0a9582cac3e5615910599832cc13661e73047987accc7b1581b8b98988acc7d65beb063c9dfac15f258b905778555c114e7aaabbf5c5cc418ae1dcf0a9399aac3a9d5bebb67595b2c18ae1dcf21f58753ac7d709692f3550fae129e69cb0ef09f72c3b42086104c18fba43dfa154f0bbc87a34d246152b0e9582cac3e560b330f99832cc13661e730b85823cc12161eb32cc5831a4576617d10f8087e042c8240d90ec285c62d9d73d092bc19d4ac8d961de104c1979ac3d4208610f7e82cbc2cae172f0593854bc2ef21e8d3491822d42a561d2b059587cac16661f330659826cc3ce608cb047987accb3162bb3249185f443eca0b910f1a830bc3f9a679920e4525ae10da17630b3e82f3c2dde0af93821579ae2e625c6b045082a842a4e1567045382be4e086097d041e82f74d2465ac90a9589f842dd15c6ba3d5912ac18ae16370aab82be47a12752b0ef082f5c2ef21e8d349187a84116a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6b0599826cc3a66177305b9959cc13de0af90fbc87f3c547e091ebbfbc7ffc10aa5cf7058b878b4b60e0825357b85f9cddb67ef70ac385e1c39d61deb05cd82dec3ef60b470ae38201c16e21f95336e97bdc14060bd305fa85cd2fdef493b2bad57bde2ec615870bc3873ac3bd60b47040385a4c179a1dacb57bc54a4d3b14af7b59e8780c123a1e691fc250bde2a5a1692be7bc73ac2b0d5cf78f7a9e3dc3f1a698b3b1a85b3cd3765824bc7bdf8dcd37676e30fc0926dae1ef39973f5c543de17360b47336e82dc2feef179926fa57dde2ffe159906528bac4db6e52772a5d919dcb6ef17ff0fff853fc12b20896a9bbc5ffc3ffe09a32f1b965dc11fe14ff057f87b7c3f7e089704ac958dab2ef17ff2f3b832942a660bff0fef825fc3dfe5636af3bc5ffccb6e159917589b6dca4ee4677b53b82ffc12fe5476b53bc7ffc12b21f173fdb549de2ffe1fff052f825643c2d5c778bff87ffc109e095905f3551de2ffe1fff3fdb87cdc3dfe1697062c822bcb6ba5eed13299155aff6f17310fff8256410b20a5904f382c5c102e1fe70f1685634b7725b5d05d68994c3f620bfb0bb88d702db6f17ff0fff85f1c12b208e6b2dbd26dc130215710bb385b9cac6d49b7bf5b828dc2d1e0adf1a8c977c2fd6f086d3b5b828742c3a7136bb5bc21b4f56e5637060e994daf56f086d0bb185ffc2f4a1fa504328275c3e3e1f5f05ef87f7c17da158d0f1682eb417f60c070e7585fac17361f7b0b7d8291c168e1fbb0b9a87834121a0a030f5187ae413720b713c3c85a4ad66f17310532930ec2d9a0acd381d82d0cff760b330bb9825acdb761fb0b29bc5ffce26e5637059b87bfce9d23360b89bc7ffc2d6e0997209bc2efcfc6f158d1b42578de2e62717b0fd6538de39d614eb1829558de2e621fad05b185ffcb6ae1f650e728790412820a413a65873b42cca40d70f39875cc16e65dd9059985acc136617730fd5825ac14161e6b3be59d2d414c60b230ba1822743ea6175305549fcf43f621771366b9375c124e098f042787c3c2a66158d2dca5375e2ffe1fff376b853fc12ce1e370ecf8225c2d7e15cf3d038a4043e8e09eb0f758da02ddaf17ff356b8a4042a660cc7047387cdc14be2088b56bc5ffc85ae4cd70b4095a1c11cd42d78bff8335cad0e0a5eb66bd62e4bb8d4cd78bff9e35c3e6e0a5729b985f5af1af17ff05b893bec173615bf0e75878b4c1b140d78be882f443a12598b0bb982ccc10e67fbb05a185d0c2e215b578bff9e95c11ce1f3704278297c29fe27bb3f2b8994c8aae177305998312cecad4557973085dc416e20b9b062d873ac2fd60bfb066399beafcaf17ff0eb985acc3c967657864a822d42b7e158d271a5e95e84ae29010a9987d1c12ce1e3704c78e1c284af639720738335c3b3e5b07242b855bcff2e5dd939b3877bc11f21f4ea42bc7de415f21def0fa793d1cf4cd7f9785b19371c178a598b27a385dcc29e61f4f0599826cc11f20c6b05b599a5c3bdd6397843682d8c2b121d890bc48249c131e72e70b7b91a5c15f208f90bfb8203cbbb27a6726c582f142ee614f30599826cc18d60b6b334bce65ce0cd46978fd682d8cea2e1e7304b9875cc16e60b330f9985acc13661e0b0a95825ac2be61d0b0f25879acef9674b5044a8325414c61665045a855543aaa1e430e7687c3c1446158d0f168204c175a1d430ec985fec2fee09490b758f4fc3a7609f70442828e2ea2f17310fd68994cf82e1665044a8312c14961e4b059987ccc2d6617730aa5825ac2e96166b2cc587ec4ef961fd10fb8853c414c60b1d0b6a87b54116a1794be0bc7eb416c665e70599821cc18960c6b044a8325414ca08b50f87856343c5a0bad05fd873ac167643e72af39026c9b8e39970e7682f14b3160c630a798288c13660b6b040950f9e877a0bd1061187a44172217b904075579ea1ce1710b2f3c5cc43f5a1d330bb9854ac12d6598b0fd8873b4ef9617d10bb8859041082158d2dca87c3c116a7f3906318288c3cba7008b973c5cc4a9764f470f879cd9c4ca61fd10be89371cdc4e16410b3298f1c1666158d0bb987ec4a1cf17712dca5839e110a0c38a073c7ffcd34e09670f1b8225ca0ce16bf35338573c55be4f470fac9259ce6cf1e730eb982dcc166616b304d9854ac12d61e4b0f359df2c112a0a63063185994cccd4967932987f442fa26e270b2085994c78e0b330bb98d404accf177113085999e3be6160b2d035e99e17225dd90be85a99e16c67a07047c82be4143e1cef2eec9362c81364dc70bb9853cc178a0b3304d9831ac16d634df3833ca80c18c550678b9887eb4116a64bd064a9fce418960a4b0f25922e416661f330b5985dcc2a56096b0ba5875ccb31674b5132987f442fa235010b20821043ee214f12a3d87b52d34f1fad05b19729c9a4e0bc52cc593d1c2ee608f30a7982ccc196609b30625831ac16560b6b044a9d2d414c616650e768548cb64d5ca78fd682d8c3ce609730eb982dccbbb20b330f9985acc1366152b04b5857cc14161e4b0f359df2c112a74b5053185994b40e1ced2d93c288c10261d432e93962e49df608110b0892d1aba4f0a572ee396c1a9a4f26530fe885f443c221e910b2082e44ed8e5b0726e3962e4bb8e54bb25e39809cdc4f17310fd691f6c112a0c4b05258792c12960b330f9985acc136617730aa5825ac2be6174b0b358582c3f6217953be59d2d414c61f710a7885b54163a5a06b013c5cc43f5a0c650b3298f1c1666158d0bb9854ac3f621ced0bb885974a78d4bc78b5387de4194d53c7a72a9d2eac78f1ff322ec85e642d515dc785a787de43a9d4dc78fd682d8cace65fb3204d82ccc29e60c4b0635826cc112a399705b585994102674b50511873b2ed8f1fff0b08859c410e209e705ab94b1c14ae08f921a354b1ea97617d70f169d31c8fb6423b0fb08255ae98f0c650ac69461c175a0bfb0403873ac3bd60b9b0b7d8281c168e1787048682f94d0a94f47acc58a3e4bbf557478f20825042fa215c52cc58c8e42d514b478fd6822542cca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c3f8a9582cac16660cb30f39823ccb31615d0ac1fc2bc42de9683f8bd699bec3b9a3646a81fda5e42e61603fb4479023a807f656f27259ab7abfbf4d0f35ea5bf7e2e620b633ce587ec42e0a0ae90f74873c414d2496f066687b341832165d0bd68204c17f609530e7587a1c120565df8b989662c3f6215910ae85a77e2e6208490a828801c65ca1ff3040597b64ef720b330f9987ec43c161d0b04d08f4fab5bf409b0f805ab7ea1a646530ef05cb7ebdda7cdca96fc5ffc3ffe1f7f047f853fc39fe1e6704b3858dc3c6e1e8f0acf85b7c2f7e0897332f85c943e120b0905bb82dc417361f9b062d9087c39d609eb0bf582cbc3eb61e7b0ac387bac3c0e0cc70bbc8560c1306256919d985ebc3b32565f0ae79b97c2a7e215323e75c57e2a7216390fc485d6411520cc90fdc5b97e182a163d0f469afbaacbf30532a275997ea43e1771292f9297c2ef20b76a52fd512c16f215cea92fdc67c16ee544b0ae79a67ccade681f060a9c17c761235610b7c873bc2c7a293f17f15c17e13064bef3dcf8d7843d6609b30f9594bec171a479f33cfc814c39dd479f8b7c98e7af73f559f064285be4c73e1f0d0b1e94d12c73f17632b5089aa43d3609d30e75857ec1659559f8e779667c3e1a163d10295667e2c7a39deb4cfc7f04dade33a0b8cfc5d44ae3e5f1f060a9627c2b9e1e8d338790a7c10423053264785afc116a40a329bb99c6cd246789f3d8d50a7ecade0b2f25f79668c3f025377338d9a48c9a56789f85628e1aab13f1529288d995bc97de1e8d0b1e96092813f0a0705a39e07abe3f153f247783084dade2152ab8fc7b04d03e0bc115d9857042b9e1d330b99822cc3d660b330f99832cc136608730f39827cc2a160c4b05a5831ac1196086b04798242c3ad61f2b0f469a48c89320a1f047c8bbc4ea5646cb0ef093c0c165e1ea13cd95c87eff5e153ea90fd75bc3a825d2ea10fc2e6c3f360c5b0e75827ac2fd615870f038331cf03f15833d278260ad03f48ef0a9f5207e191a7e0f297d90f62c03f086d04ee82052ffdf096b0eb582ccc19661ff3045982caca5f67d98bdf7c24e4bbde1538b5f7c2f04df194befa6478da02e7df0cc712b454fbe104a1e25395c50fbe3ef21fb8bef7c5fd415e95def8fbc85d62dbdf17632477828142c0a1ea70fab8283c2e3e1d9f0fa782934e45e17810ef2876542af609eb05c38260c10c21efd0fc082b042ec20b61046083304d09e1eaf0e7582e6416761e872174821e43bde0ac905c282c642e161f33205e523be9c9617632eb7877943b1a722f0eca879ec2af61ceb04f585bec2bf61e8705c38da044412098305b090ba4161a09d30596575be2f026d6fbe97853acf9ee4e6eaab7d36e4a2dd656fb6e5877843b425d2eacb7c21242a0a1dd8a4b7c7eb418923ee0a8b7c556c3a76416fad07854e2fcdf0a91049c579be2d4a153930e8539be2f020aeb0f7582fac991e16eb04f585fac12361f470a839246ac4df1df905ac821e2f8df176304498324c166e08ff19b0832242b0e17870fc3873ac3bd617eb05cd8201c3e365d5cbfd7c21b42ec61fff0a94826f4935e0c1d0b3e879f4166e16ed047f82a5c66c20c890e908561c170e496b0e75827ac3eb20b9b066d9a9842f520cc13e97526be3ffe68af2f978335c3c1e1d9f06388785c19121d21042a85e34e45e17810ef28765412f6157b0ebd85bac13d617eb0b0d82c6c170e16db0ef08560c3f420cc10af485ea2d15f1fff0b4787efc3e2e0c890e909a93cbbe15f2f8fff9ef3c3c6e098f044b87484a65e1725058482dc417364ecf0fcd54cbe985e0af90ec69b8bafa5f74e904c1574be10aa0b7105cd87e6c18b61ceb04f585fac1436151b0ac38781c198e1de10ac18260cf49e1fa0b717cffe4e45e0b711ad98f0b42af609eb05c38560c42e60982b917c53ac17d61ceb0bf5879ec2b0e150732a7530bee0863d093a9595e0c543231090ef08260c16e209f10b5287a64437e1fa90fad85b6c39d617eb0503875ec8f9f1d8d16d95ef3e10da1fff2ce7856243b12085705f3832243a4217a90fad8336c39d609eb05cd82c6c3ff65d5cace7c7ffcb59e09e7064487484d49e178d337d82d1cba9e1f46a767c73ac13d61f5b0ac38781cfe9d7acf8fad87ea2b59f44cf0b8485c9416e20b9b0fcd873ac13d61f5b0ac387bac3c0e15833dc79513a899f40cf3dc7853ac3dd61ceb04f582fec3f366f4ea067da93c969d7f4faa278560abe9f15113f255bd3e149a25cca7a7c7eb416c6152b04b5873b412860812ada7c5cc412223300a5a7c5e342f5a0bad0496943dc47425d4f8e75827ac3cf615870f039953e2b062db304c15e53e3a661e8b110c87c02929f173104508328415420b27045382a9c3e4e150505c29ab2aac9f0bc52cc59f76414c57a4f84368a2642ec56a4f85fd87fec100e1ceb04f5877ac140e157b0bc38560cb5da0982aa27c21b43f52086930ee85e741239684f8f3d829343b29704f843685d8c10aa169305a3873ac3cf608870ac3856542b060b9d0b7e5ee3e3c421780adc7c7ffc3a2e4efb3bfb9a48c11f20af90a9582cac142e0c170599832cc3ce608f326c55e63e149a598f8bd69a63e3b9a25c0a4c7c7cace99609b30bc88ef02831f1e2d0bc682eb2bd1f09910fd85ba3eed1e6e5b0f675da3e3f5a0b633e0782e0c2f0609e33a075aa3ee17a174ea547c743c15ee70bd0f7b58a3e119e1d5f0f1785e642c7a4aeca647c53ac3dd60beb0e75827ac2fd615873fc55a23e17f608070e75877ac2f0e7ddaa047d7c3cf61e56faaf87d5bec2b9a158d05d69143c861d670fbf079a48ccc0d7b0fabad8561c2f0e1ceb0ef582d1c100e430f8bb1857342d26152d20e45343e3f5a17dd061e873b2ca1f15cd217b5143e168e1ceb04438561c166a7d78b887c7ffc3a2e7a0f315a5043e2dd61d86bf07c54ac3e564a0f0599826cc3a121e730f5997c1af41f7bcb297d5683e10da179d0ba45283e2e620b2b3a65832cc3b2232e8be07ddfdc2e5e1dcf0bcc91db2e81f56873d398218c18d6) (ReplayFast.packedGroup 6 0xa6338fdad80416ae1e430f2b9461c2f320af50e7a825942b9ac12104a985a4ce09e1f470af2827ac3c0e091ce090c7eb416c6081305918e65c2cba155d0eab832a43ef21f8958406d8862e62168d6f0082b443da21e5728c3985fc2f3217d76a10832a5784217c5491087ec4b65a0a1905346488616c60a4504228204c14d20b7d0a746f0862e620b630ea287c142e0a08130fd8830b410c21e08ea10c2d8c3f12084924b7831243aae165d641087c1415860813051185e8b90431731043685f157b020b7d7be087ec4108a1785053482d5c15d21f790f50ac2043bc21fc360408546bef8309a10f66873c3af830b636f808755dc582163d268785f743bae152b0e9582cac3e560b330f99832cc136608730f3987fcc2a16158b063585dac10d608f30485875ac3d66598b3be5bfb042d1ade0105d18795ca30e17995ac087c055b02170504d085f15e38208130f6697d2be383176304a9831142d260a6905a399bfc15d181c18b82873c3fd83498f3a65a15056c0251870f2bad6042f320b630f8094634172216410be282d5c11521f790fc4b2b043c861fa30fa982c8b95831e39057aac2043a760965208792cf3c5831fad6920980fc2faed6415ca0a5d05028298c10f39825cc16e60b330f99826cc2a56096b0af9879acef9674b5053182274b40d98c18be887f4541820b330e9987c04a97616410eebbd9042d51a0c18b98821cc2e221f3121ec8775d6e821f010b20ad804c78e313f0f2b6dd06de76313f5b2065d07ea82b3410599879cc18d617d155a0859043e02361b35dd6ad06c78e16a905a18771414c5b3418e9985dcc2a56096b3be5a150412e60b730f99826cc2be61e6b3a5a8298c16865a06faa0c7fcc14160b330b59874cc2ee61d7342a0c7f442a22503edca0e05043d520aa90bcc8795dc2820b330f3985f442c8266bb4f00785063a661f012a5da780302831ff30599874cc3e0254bb0eebad8043cae1799396f7d9062f32b641db008795bac831fad05e285714b316564f0bb9823cc16660cb30ff9831ac16561ea90b548318c113a78c4e920c7a342d1ade010eeb8795ca30e17992f76bb104b6ba598af620d6d75d082313f0f5485aa482fe1f89754082d5c16661f790635b96056d0215d10b20925bbd0831fad0ff98202c18160a0b059987ccc196616b30e998782c2a96152b0b55825ac18e61d0b0bc585d2c2f561f6b0ec582b2c2cd61f013be5ab6042e0a09a10be2a56041892ea810e76879957b021ecd05be97d2ca1960ae90ad185b9414d2161905ae6f60616c60813056187d4c2f45ad818b9887ec42e2209910ae86d6062b9a17c30e7a65607010217c4f2c0c5cc43f5a8a81189f87aa42d521f890664baa04166608730a85831ac2e221f710478ada0439da496f05958d61c1966095704858591414d215b9057499bfc1675b6818fd6859743b92155d584087c043c8608b30bd1832cc3ad677caf540c7eb43a66152b24a262a062e621fad05b187fcc10160c0b050582ccc3e660cb30b59854ac12d60c730e8587dac3b16166b3be585c443ee208f10a7885f1501021f890624873b42cbab0810f2197d2c2f461f5304096c20610da0af50f1c825942a76c08191a78247301030b63189c8f61c3dd1df018b9887d64c5fe92017e80824451602de010b688795c2f3220070a828834cb6ba0c0b0fe987ec419660a450ec585f13160352c50f2b914fc2f5a15cd337dad804168e1ceb10067f407dc021e576f00a64043fa2598b2b2785dcc11e614f30ba182ccc196609b304f987fcc877a0b2b05b59681b32031fad05b1879cc16e60b3304d9854ac12d61e6b3be58e65ce96a0a637f00c204c144623d0ef00c7a353c03b6010eeb7b806400e08490a8287fcc42b6080adb00c21b48a7e66fb05a385d1c3e8e1ceb0b75827ac2b0e1efb0f038560c130608fd048e8579415ba55e2c900c5cc42c7a4d0f061e854ac3a560b2b0b9587cac16661f33065985acc13661e730ff98322c2b160b8b05a58332c14561eab0bb587bcc11e61d4b0eb58222c3d66598b3be587564effe4fff0fe882e8c2bb21d052f4787c029fff08d12d6f5dffe2e6217ff361f9d32c12221d1105d187c043cca1fb13cff833142a0a0b05056c85df4139a08a9286583104b5fd79ff85b1827648e7e1f290f2b85f148a7e0a450bd699bec10260ccd05a385e4ccdff1ceb04be8561c2b055aff85b187514160a1e0906168204ac5ff173133bf9343c187a152b0e9582cac3e560b330f99832cc13661e7304c5823cc3d664d8b0ed18e0fcd87e0911129c87ec42f0a16b8b3bfd35fcfafe4b7f05c88eb4c82fd4b7f8ae89662c2ee60b330ff9905fafaff1d730b598282c82fd4d7f8488905fc3fe645b9059987a342da208d1213f8775c2fae617fb4479063a82ff086d196f89edc3cae0957229f99bec168e1f470e75827ac2b0e1e070ac18260c11fa2904a13fc5cc43a6615b30bb985bcc3e021fb104e4829842f0a15410f04875943f9a0bad048682fec39d616faafdfc5e64400e08490a828c4e2af7f17ff05a587aac2efa1ed4addfc765cc6aa4bbfae5f899b2e77f17630bd68c684175943bfa7259b2fc3e1a55bf0ebc87a34f67d55bf8b989a6fc2b6215972cdfc2de470f969bfb8df82de4d17d71bf8b98954fc97de2ded05bc88af470fa229d065887ac4145e096f0f608ce84400e14eb0ff9873ac16660bfb0bb98ab82b97f09791c3e5b2fe16c640bf245f82de4d17e58bf0bf19c0d2b17f5b3f3b1f5a2fe10ee763ea45fc5cc42b62159705bc9c0d2817f17510ebc9ecfc1782763f339f95cfea236656eb39fdaa3c145d473f842482762f67f089f3b1f56cfe10ee553f051785e6497de0a9f2e9f9392c113d5d3f842688af4868a1ec1114e554fecade713f19d0514fe17f608070e75877ac2f0e409eb89fc53acf9ee7a3eb09fc5d8c2f5a0bad0a968ce02dc7f1db70bcc988faec7f70353e1f558fe2c7a7425231fc5e64c5697a3f8f7582fac13d617eb0fa38541cf03d623f8f3b858f4c5697c3fa01f9392ca235))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fab0bd5875cc2cd62a3f2cc597ecc1646854105618218be1a30c95045aa1d43a1a3158d2014944ecd07da0d1cda8a1d4413aa76e30ac69a0fc17f617fb0e7585bac1736165b0f80822cc196608f32cc5b8c443fa187518f5f9ba3c3c5a4029389d66d4655a61e72f5a8c5cc522a217e10ff0856c43b621537065b830057a221ddd62a88323417a21e7305b982ccc1366096b0f35ad543eaa308b53b7a6d54640a273673be5823949e9e0a62e2a8c7eb43d1a711b05e8827543ce60b7339b382ccc13661f8b04b5879acd96991518b1eb19442f3e1e5f0f46af943fca31799320a6f9462b1a3685054f822d4c97a386504a5826cc2c167d990b57b9946d07ea651984082feb8ca3173105b1b71442a9a1d4d05a6831fc3afe0ab104d887b8d7a221e8d372d825a504a21ef57e2860946116a4238fe28c32fc3c5a435aee28c5635d0a19c518b428a1fbd8a308250fbc989bb98a349793bfb6314611820ac136f16d14610aa0bfb0bfd873ac2dd60b9b063d873ec16e21dcd0ab2823d3d0a31e8d24bcac144efee368505df6c14666c215870bc3873ac3bd60b9b040389733ff2317ff0eff82ffc2e6e0c5f0bef879fc2dfe1eff0ac6a6e43af2308b5113365e4617360c5b0e7585fac17f60cc70bd69943c17599b91c14887a342c7ac9910e94b7c4416661e7304f98312c16964ae5045aa764412824f477f88676462e621fad0f80822cc3d660cb304d9823cc3a961f2b2cc585e542fa21fd1404887644b69e77e568488bc039323a1910fc085904128274cb36659601ca6eda1918fd685ffc3e021d330b99822cc15660b330f99832cc2d661e730ff985fcc2f9608f304e587aa4b3160b990be887f45012247b90fc897d3c903e1fc90bda856fc2aba1d5d04fa87f344d098291f78887a35be220b330f39827cc3fe60b4b0b1e85cc43f5a16a90bcc857143fa2ff110f80822cc196608f30ea5a02448f72481f0fd896d3c2f2ad0918a7887dc42a9216650b8e85b53012366bb20fd7fc463f022cf129bb77c463a66e3a0cf88cda042b7def118b1e87a35c5c20aa90ff98282c166616b30e9985dcc3ae617d116999155b76230aa90ff98282c166616b30e9985dcc3ae6598b1c1f8574326231665129c78c463c220b710ee685a143b420bf0de88c7ffda222f41105138789c172e1f970ef3832249c961d0f05bcbe4443e1a1e8d74887e44732222ee9648887adb3223a9117488dc6fc3d6da9118ba8b24461782b110c488c2aa479d20c94d888d5cfc951dd1118fd687ffc134a15a50ed28769c2f4e0ad70f6b8747c11be091706449392c3abe0b790b1eb184518221e8d5d08718463e1aba110426829db7423173105e0980fc112a175f06258292c3c9608b5059987ccc2d6617730fa585d2c3ae6598b3f8687f443f621f710a78823531823387d053b7d0462e621fff4008878043e420bb105e387f1c2ace14e706449392c10ce158d05bca80443d1aa0110ba8858f4ae7ec010d008ce1f4104dc011bfbb82c9b00231fad05b187ffd87c20b830bc18278c2bc61de30573822dc156e1e9706449392c3e7e8be10f869ef2c16f2abe10426853db57c3175105e09d03b17c3a3e10ba8875e417821e8d3de59d03b47c371bf0a7b70f863ffeb0a10f738279c2c2e1717064b85f1c16f21fff5cf087f9c843e453f62f0a97862e120b70e2f0c5634d07d85e184268579bf3c3360905b86e7863ffe09690bccb13841212cae10f86beb842bce86e1341f9461c17f617fb0403873ac2dd61deb05cd831ec190e17870ac1936e5cdc225df1ce685bd3cdc3086d042a82e742ac986e1c9d0af283f5c3598b04e8833442da26c3f268796d7395c39ce10fffbb385c5c215e749d0b9383c5c3598b0479832cc11660b2b3e259343dac819ce18bc6bb3863ffe1d177a709fb6ded41f4e18fff8745ce21e36e11af079386969e722f7250713863ffe08554fd087c35b2c23edd47b087b0579421d1705e08579cd07e0bfb0bfd873ac2dd60b9b0b0d8596c6bbe1e2529f787734112249dcc7b0c7ffd9ac2bca10e8b87a342bcefb610598822444071fb6185b187ffc3c4a53ef0a7c85be4fdb61dcd050b8305c65be17ad133a87fccd11e0953059982c5c12d66785040982df578c1cd61b41f8ebac17f5f5618ac385e1c39d61deb04039e63b4ac34d0f2f6c97bb4fb3277b97420765863ffe0a250a9285c94111217090af382dc41736179b0fcd8316c39d616eb04f585fac12b6153b0f3d8221c2b0e173b04c387bac3c761e07066387a342b06098312b48cecc3a2e097d26dc8b6cc102e42e90f609683d78c20c17051c85d642f020b410ba090fbb78c308490a82a11849a1e1ea934ef87fcc181608450599832cc12d61d8b3be585f1308c3152b059582ccc19661ff30a858562c3ad608a90a749df2c143217c4c830c7844d87e17812d0785a443d2217411b64828e33f431fff61d09fb6c9a1e1d170a9587cac149a0b3304d9879cc3d66dba10f60a12857941dba18fffb8e842e4a088978d08579c182e17d127ff87f4327433f35105a78e86d07e22e705fd70e863ffecaa12f76955e4142e52c5060b87de42b1af6a178d08fcd5794220b50af387f443c22683f0bfd9fc942dd615cd054285f0c2d8e516f0f297c6863ffe1525044485c242bce0b710fe882e6c3c221ceb04ad854ec110e15870ac1936e482ddf6a18fff8745c9bea7bc50b8482dc417361f9b062d873ac13d617eb0ac38781ce7ddcaa18fff87b0545420a4d0b268745c178215e6d150c7ffd0942bca126fa8745b7943722f4a507728617f61ffb0403873ac13d61deb0503855ec2f0e654eca50da0fdc9431ffb04f5855ec6db184a18fff822242e1215e705b882f0417361f9b2ea78745be14316f905986c28610da1763064485a84877e0be104088304414221611046b830dc3a6e5bbf0ebc856341346d7c10f6082f04f89609c10eeb874cc2e6608b30f5982ccc3e660cb304d9873cc3fe6150b0ac582eac18d61ef30435823cc12161d6b0f959662cef964d0f5b1091264e96a) (ReplayFast.packedGroup 6 0x16fb0b2d855ecd31e0ae172c487d74123a1e9d04b2823d4181a0994f2c4cd4643bca08c104ca82dc43a1a1d7505f86662753123fed10a96a626a11291f11ff69a0fc17f617fb0ffd8201c180e1ceb0b75827ac3bd617eb05cd858ec167616bb0b7d8556c3a7608bb0abd85c6c3f761de14e44821b54ca217810560823041982099505b88259415e209f10ed0824742e921f5d35a087434125a15752f376722610da08250f1285e04158208c106608265416e20965057887684123a17490fae989bc3a1a15753df76a2262ffe1d8f0fc78293c3a1e09597b586422610da17630bffa93c43d8209c158848760c10860c4305218590c196e1e5f061f875fc13fe0bff045f9f12c12b21d33045987acc16660cb304d9831ac3ad61f2b268791264e96a77cb0a8f8298c2f1ac9090af787de56a121ceb05cd82dc43b9a0a915eb86d42617f690f120c785eb42f364d050ee685bac2e763ee94c84d87c429c208c10bdc724263f5a0b631ccbbf803621317ff40848575c2a6e173704acb99c3021317ff0ac6ae02569e217ff4704b93c50662173ec704c5ffc3bba860961049422412b217df0f3fae8230c131e3f0eafae826f8961d33045987acc16660cb304d98562c17560c6b0479875ac3e568808e104c5ffc63021dff0bef879fc2dfe7c4b7170874cc11661eb30599832cc1366158b05d5831ac3ad61f2b4df86e0262ffe179f062f8227c12b250895338620262ffe598b4df885cfc3a7e1f3f059f82564a1122251224c8f9643fde0c23341fb3ec417f61ffb04608330439d609eb05cd858ec167608bb05b8bb144b2799bf18bffb33c43bfe16ff0f7f82d8c2ffe3fed7f7885664124a0b25062c87e64115e0c6f2fef9df2c14c6683f0f2182fec2ff61ceb0b7582e6c2ab61d3b05b885dc45e0208450be28764c2a0a0ac30f7785474152217490a9c647c783e2086cf0f8c281c6fda1e06e0f8c74f4197a091cff78c21b42ec608551f2c9df2c18460a63341f8790c17f617fb0ffd8201c39d616eb04f5877ac173616fb05a38321c2d8e157b0b8d8778559e21781056082304132a6b4105b882674125a09f10ed082bf49941acf18af88970399e3095928449f1bd4ce1b4f18f7f82cfc12b27c6ef278c2565eae1a4f18bffbe5c43bbad8f104acb23c3b1e317ff72b89ef2d9ee2c8f185ff87bfc2e7e178d4198743c741e21780c878c546c17f62b40d078c7fec13d6157b10487fdc67fda21530bc08ffe43bca2179292573dc610da17637ab88210c18861e5f061f875fc13fe4d0f7170854ac16561f2b3a6582ccc196609b30f48821cc3ce608f30f5987f450a821e112d6fbb5c37ae317ad0e7a897842ff5ed718f8085c44172217714ed87d5c77a220b3f3e37ab9c442a5e5718bff854dc2e6e0cb75e887e5c70d62095964b88575c2a6e0cb77b58725c7a2e215df061fbdac43abdd171e0b88760c2bfef6b10f9f705c7b8e2ee71044f878fc3a7eba70cf38d64f465a1ee71e338af6c35ce314eb05f5873ac2fd615870a838cd854ce1e671e358a99c66302bd10e338c797c3afe09ff5d38c7c043a6617330f5982ccc3e6609b3063585fcc3e561fad224c8f9655962155d0fe482e64bbb5dc718fc0b11c5e8e2d4710f2f827fd70e1f471844f874fd70e1d471f23885e7ded61e471dc3885ef5c361c471863f875fded621e3edc38efec42d92164104e4a41c5ac8217d14c80bbac42f325eecc838fbec53f62d6417b5885f453202feb0dfd8e3ec4117e9fb1859fb3ec3df6317992f76b66c39f63158d4e5863ec62e62a9b10ff98282c166616b30bb9825ac3ae6166b2cc585f443fa226532fd987a4417221e110fd885dc4ef9674b505318308c3c869db15ed8fdac42f1ab050ced8c21b42ec616430a8f857bc3ef20b7105cd85e6c39d616eb0a9d85cec2c721fc505dc766c612d217992e0e9f373536316a905548d61c2f3215c50ee29e99d4361e1b19962af4434363a2b17758bdac5fd63161f0b77821bdee621f2ef758c59bc155e151f7b98857bbed63bd1118c08541c2fd60beb10a9b1ac62f1a5088c358c5ffc3bfe0bff0b9b8317c2fbe1e7f0b7f87bfc2e7ed6414058bb2c43f02dcb0d158e6404ace61fd1059985b6457d1dcb18526a72c66a32683ef658ea2c559631fad0f80874cc2e6671fb1f2c9bcec16661f33063687fcc18d6086b059182aa4113a32b4d458c7eb48b7216a90554877143e021d3316dc82ccc113a2be8c058f5cc42f1acf3105cc87c043d6626e12eed73cc62ffee65106377dcc6110a1f79296575cc63f5a17ff0b64877242c827a6706379d32c2fa21e1f0fcc873b43ae699010b5987bbc14161f79189f822bc110a52cac198da0fc17f61ceb0a758854d2941ed318bff830541782e131062c87e6412b21dff05ff85cdc3f1e17df0b7f87bfc115e0c6f0f46858f4b7725ed93bdc88ccc8aadd131843689a5441bde1318fd685ffd4fa217010b4487a2413120b9706078223c2b1e1d8f0fc78313c149e0a0105b6af4443bba0aa90ff98282c2c160b330b59826cc3f661773058587e2c2b56096b0eb9859ac1296598b0f4685cc42ffe1fff0fe885f443c2290317aa891ee43f221fb10ab087fdc2ee2091105fb92a3c40a208850fbc82ff5e062319f0b527c0c63b0a16450b8c857db206377cb25478298c3c86d7d10f72822d4152a0c650ac69461cd07e16f505fdadf463b9a35c0ebe8e2444116ad0d10b8769f463f5aff9150e8826942b4a0ad70e8f8237c13be15df041f830fc2c021e6d0eb6b44443bba1e8d044a8312c14961e4b04a582ccc3e6616b304d985dcc17e6096b0af9875cc2cd6160b2cc587f442fa2628f04b49df2ce96a0a6370e882aa43d521f3905cc87f23c3a316d90aa4687463f5a0b634b688760c1706178304f18578c3bc608b70affaf4443bba1e8d3a0765b463f5a0b6375a885ef417c617e3049b827fc14da096d0a7185b8d7a221ddd0f7a87a3541a2ccd178688fc2cae8e1ebf0eb985acc3ec20a0b1ac387ebb99a30c4b05258792c16661f330b59874cc2ee6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3b059d82dec3ef61e8705a38596c2fb61d3b063d8321c2d8e081b0b8d85e1c3f761f955d74877756432c61905f4876844b81c6198b42897030c331763550c8540c2c0617e90f4285a4b543317630f418266429fa2f56d90cc27dc2f32dfe93ebc87a0cf9b21e930ae6825f49b7290190f87a50643bee32e504cc85fdc104a0a38ca0cc2d8cbdb277b92cc5b2064101e32df56f487fcc3bfa0b3333ed7206778c217f70fbc828e3603308a30e7c8258b20331e2d2dca85cd413ca172119fa960fc3bc1dfe98bb187bf42a06e5e9060c97b64ef72598b49f48280cb72a16930ee6826143ca617c30bfb8801c3fe60c0b0599832cc12d61d8b3be5a62a327d31763048190ba412a615d356f48203c3b721f79106985fdb5bd332df05c282b243fe60b330585821841631e5e985b185d8c3bee16030b4987a4c2b9af6e9196f87fcc18160a0b0599832cc2d66177304b58762c2cd6598b040987e143c4677cb0bd185f143c8609055f947dba64b8209850f2985f0c2feeee012fdf878443d420bf0dd74c5d8c2b06098304beb83a549d21df70b0185a4c14a61f930a7e827dc2f3294e90bfb85414109232e52687854ac16560b3306598542c12163f64ca74c24e4152225c0d274c5d8c10aa0c1905ccbc3a487924db90b7e827dc1826fae153b47c3a62ec614fd0b498280c29c1e0e98bb1b8b853ed214fd7fb4c5a4c1406df698b01853833ed31763042a90f249b7216fd04fb8304c2f32bb69060ca9da778c209030bfb9f9bcb729bb698efbbb5a4101e16450b5287de42fee946904249343c2fba152b0e959026c16661f330ff985fcc3f9208a8f6b4d55e49a1e17dd0a9582cace9960b33065982e442b22150b0485925bcf3960a690e74665a62b0673bf04c16a5a6168e0cc70e7585fac17f60c5b12e6645a62ffe1fff643482f8410221f97046b87b5c186e1d37059b87cdc156e16b704f3854cc176a09595e888563534d20bc10eebab1a54ce19a6984369461d58d231810eeba0b242fae1e2d05d682fec100e1ceb0ef582d1da262178705768267490a9ac6985038781c39d609eb05fd87d1ccdf59469f170a64042fa256735d3882ccc2c821ff30b5482aa43b8aa2b0e434c5ffc3ffef9c90f738779c2c2e09170b8b8325c152e16970f4b8265c2a66a7a90f6082f043a2e09b50bc68ffb5c3e231814a5069ea63ffef0a90eeeaa2a511521fff04dabd0447fdae1f10acc83094124a0b25042c82964102e1fe7043685d8c3ffe4d0f061e854ac3a560b2b0b9587cac16661f33065985acc13661e730ff98562c17560c6b04c5823cc3ad6088b0f599662cef96c629341fa528417f617fb0ffd873ac2dd609eb0b1d82cec168e15c7064d8556c3a7616c70abda62a4182e155941548768d45520a17771485a4c2f86bf290fbe9683c123a15390b5182a4520c1a2a985c282b24197182a9843685d8c2fa21fd10f488784549521fa306119c57c2f861fc30b498fc658851a4a98f2182b0cf7de0b7d0f8287e2508c198a985b1854156851a8a98fff85e3511537edb0e8b7c2a63ffe8629060b856343ffedf2904da904e505921d16df94c57343ca5df298fff8ffb5c3e2fb290e8ba0b243d1ad829042c82964102e1fe72f6c97ddc3e01fb29843685d8c3ffe0c1518c0a99c42b320c25049282c9410b20a59040b87f9cb7725ed93bdc9662d8c52683f4a5082fec2ff61ffb0e7585bac13d6163b059d82d1c2b8e0c9b0aad874ec2d8e157b73148285ddc5216930ae685f0c3ca61f7d2d07824742a7216a30f0882a4520c2a5610fe87b8a610da092d055182f4c3ffa091d04b289b643d29e62993dbba104cb71c6298b46a15030c531fff4a148745c136a0b630fff85e35c3e2a6710acc8216414b208170ff385414400e5ed90ff98302cef720b3306599662c12d61d8b3be5ad0a778c23d870be2650a6182ae8294164b60a38853176305a38571cd601b82985fd856b3b05341390f46b3143d0530b630fff8566410b20a59040b87f9cffde5bb90a828801c10925ed90ff98202c181677b9059987ccc1966598b0ad985bcc3c160b0b0f158742c3b16bdc9770082444498256730f80a4884191a08d10b64831842a8217c5058c878243eca1d5305166f72616c60b85056499d642f8abb1106468234543921f013ca7831845cbe1553051687823f39317ff5e64907c49472413905da82f043bfe17370fc78317c2fbe16ff41646872611a25b4f04e4adb23fd931da10fa482063bd93086d0b4e85674b2b2081904e3877ac1075b6c98b988244555921fb0f364c5bac130da6c985a38331c39d617eb05fd8316c739a15acf564c3064cf09aac98bb987dcc16661f330ff98262c2d520aa905a282364117182c98b1e87a3492f1bcc98bffa15242c4a1d250f9283294520209330a9982d1c2e8e1f470663877fc17fe17370fc78317c2fbe1e7f0b7f873ac2dd609eb0bf58546c2a761e7b0b8385cec3df61eeb0f1d8316dae921f0d0bc685ffc2e7e0bc10b1ebed23ae9317ff5da485cfc1782163d0f46bed2692f29f10dda4c854c3bc208611e168777410da17ff0bc082dc474121f81056082d8419820af104ca831bc133a0b990ede87d743a1a1fb90aba85d643c3e1639056482e14740a1eeec2a4c21b42ec617ff7698aa22521121f0d4e248210c18860a4305ff822fc12b28e4960a4ff924579a2152ff24cffe521e21ceb0a7582dc43b9ad0f10bd663927a4929a4905b8877342f5a17fb040385bac3bd61cfb0b8d8a44439e99a498bcd87e6c2dd609eb0f7d87bad18a21780e924c854c2d2a14eb0f75873ac13d614fb0fcd8e73411e99c498bffb9e242e7e0b3f04acb512568933fed1f29751267fda683f28c382fec2ff60807206a873ac2dd61deb05cd85bec3d0e0c7b0643ac1262e3617870ef08e7342f028f8905b082b0411821e83359e90ba4161a092d048163e2667ea0b710ed082bc49b7216f4f3c4c5ffdf7121eff04acac143f71383310436a6624124ae1f11ff68854cd07e518705fd85fec3ff61ceb0b75827ac1736) (ReplayFast.packedGroup 6 0xc2f90f6082f04f896153f0e99822cc3d66ecf90599832cc136629010635875ac3e5652df3be59343c63021f3d05038581c3c0e09070a83873ac2dd609eb0ef585fac2a36095b0a9d879ec3df61f9b049d82fac3bc21781056082304132a0b7104f882bc43b422ef30ba4873bcf7de1e430aba85e8c18461d0ce17cf8de42a7eecf9148094b7c3bbae4f8f67cc2d1c3e8e1ceb04f5879ec3dd61e0710a9888b3c9f352df18c087cf4140e16070f038241c2a0e1ceb0b75827ac3bd617eb0a8d8256c2a761e7b04438561c12361efb0fcd87d1c12760beb10a9877846d023f0149bc85d8c2f020ac104608265416e209f10578876842e927bef26dc85f0c2aea1e830b498274c12199379c1bc873bbc6f30c150b1e87a353af1837985b8853842ee21d411115675e6ce1efe795d386b5e63e1abe790ec6854fdc5c2163d416499c3c2d7ef9790fb085ebbf2f30b992ddc9bee4ceb217d144bcbf9e46c3589798b989776cfb321ff30599829cc5ca61f310b28bf9e63f025636df3cc2f043b1a153ecf3cc5d8c2ffe1fff403c825342e9a1f4d0466820dc146e0c8f0b4787a7c29be0adf053f859fc12fe0b7f0bbf87c5c2a660bb504ac977c417f617fb0e7585bac29d616fb0503873ede8f20bc1049f85e3540f1f4798ac6a81e4127e086d0f46b8b842c7a82c94a3482afc29de1f6105d796ee43fa217d10f0887a4439ea090d0fe18cd7b40f3215318c0b728300f3086d0bff87ffd11721ea505d285e9410ca1e1d0b6b8275c121e0b1f0f8f8737c3bbe0bdf0fef828fc2c7e0a8104f682fb42a2e153305da82565497283b90fc6b16e42f1a0b5ec1dce16e4d07e518705fd87fec100e1ceb04f5877ac1736081b0b8d85c85cb731de1128882dc38b7382c93d5b616e7c9721ddd0b5ebd5842ec6ed19341f9461cf56e0bfb0bfd87fec180e09d50e7585bac13d617eb054d85bec3d0e0b47064d8556c2d8e08bb0fddaaae43d06dab90b49824b43c1a090d055182d43b57317630ae687e4c11e9aab98bb18540d19721693048185735a97214f505b7878442d2216f17f64824bc3d32ee010b52874e43bf18cb98bb1824b415a61e0cea5cc2a142f86bf28f25cf62e43d29a4b98f6082f0416be178d04cab62e63cf6157b0e75827ac3ff650f6c45cc5d8c2ffe1fff7ccc82fe4180a16050f0287d5c19ae0a0f0f0785c7c133e1f9f042f8297c12be155f06388244c16261e17293b854cc176a158d0436a33643dfa93390f6082f04193e6def0baeb14e32673086d589c877742eba95390ab7b14e4193e1e8d416490b5c2d3e1f790f01877bccb721eaeca9ce51a43d1a0c9f629ccc604140e16070a83873ac2dd617eb05fd8261c17d6418f13e06c4e610daa3d92687858f42a561d2b059587cac193e0b330f99832cc13666def0f39873cc1696170b0465823cc12161eb310a983084b31614eb057582fac39d616eb0bf58226c12b60bdb0a9d856ec3cf614fb05fd8221c2b0e169b0f7d8261c2a0e29ad0bd682eb42b060ccd0fe6825f4166a169f5bec87d642d22afd9048e994f43e9216dd0601825a417d21e950f57831a43d420c6505cc85b543daa1dd50a8c85b243e01afd9843687674173a7def0f4a6df6610da156f27cab6b641806091d047e87674173a179d0430858bc3d2a09390eb2878443c6a093532ef829550381a3d9f16c9b7bc42a60c210a7582bac17d61ceb0b7585fac17b6153b0add82fec2b0e091b0a838560c12fa086d7d6c87abc63ca1e030601855bc9f2a091d047e876742f3a162f049c85e6465be5eed2abcbeb843c221ff304058574416661f3305c8856442ee61e0b04b582bcc3a166fdefd6cc3064831e14e0ed6cc21b42ade1f7905a89063c120642e90b6e874343cea1e94f16cc327c3d1a82c94a3490b5c2d3e156f0f0187de43bde67590f57633663dea939904b4bbe6532b21ddd18c0b2564140e16070f038541c3d827c4b0e7585bac13d617eb0e9985ccc11660ab30a8d854ec3cf60bfb0ac387bec3f360beb059987ccc196616b30ef085eb4831e1e83064582d2c2e16090b0445821843d4215e906669fbe412fa0c690bc08230415820b6104ca88b143d5e0c650f3a85dd417321ed50b6a87434127215d50611855bc5e321d190a8c8f9643ab21d45059487b443db1995984c19b7bc91961586e4acc7774630216bd049e8281c2c0e1e070a83873ac2dd609eb0bf58546c2a761e7b05fd8561c3df616470fcd82fac2f5a418f0f418854c199a7ef904be8778410c21ea10af485e043f0208c1056082d84132a22c50f57831943cea177505cc96ee43a1a09390f51855bc3a726fb92cc5b91646c36a858f22cc5cc43f625b4f0e82873c42ba21cf30b2882ccc14e5a8598b9887cc4108a1f010e9985ccc11660b330f99832ccb0b636930b858242c2baa693af7ccc327c1782bb990eee87a3505929469216bb8b842ade1f790ef79e99c83f5bb9984c18561c2f0e1ceb0ef582e6c100e0bad0f16a0b24fdf193998b1785e650b321ceb0a758281d4b320c9f05e0a5664130617870ef58201c175a1e2d372f656663bba1e8d2b036966642a6318136f761666110ee318fcccc21b42ffe1fff042aa45a4151215890ec482e242f121797042b8583c2a1e0a8f05c785e3c109e164f0f27832042bda17ed05f3971dc2a660bb5498c87b0417827c4b0587874cc11660b3306598542c2b1608f30eb59662c2f1add193052bd58417f617fb0403873ac2dd61deb05cd8586c3a76171b0ef087a8571321e831cf0827dc3f427cd90bcc82bc51631b899b052aa5a417f617fb04039341439d616eb0ef582e6c2c361d3b0b6385c6c3bc21ea11cf085cc42ec6085504fb87e842f32177104f882bc43f628b193be5bfda416c61e935f948204c2f860a450bfb854142f898b1984be936e46d9609390bfb64c662b1ab518f18cc5d8c17f615870bd687a0c18a66d78ee8cc221d9a320c86f68cc2f6c2fb6cd198e7585bac2ff650f6da8cc2154d07e518705fd85fec3ff608070603873ac2dd609eb0ef585fac3c36)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3944c2b2c5dc416f21ee105c6858f50a4a08250f12853e42df215f9050f873bdca4a08915d9282cbc3b42a5a55cd28220d2f4ae4657e32b999416660c4b4132759962f46173904ec799962ee63501172f87c030ccb1fad055487aa42b920cc50e7685d0c7f7217a3055585ce42d66168b04ec789962c1609b304a5a099679ae1f14fe32e4c443e021f816a3287e2415521ff3059985dcc5cbe3500ea32c206460520bdaf232c7eb43a661733045987acc16661f330659826cc3fe60c4b0455831ac131608f30eb587cac6a0277cb0bc2bde942cca93110e7682aa42a4617a3066c832e3ef4b1fad0f8a8fee45f4d97a58fd682d8c3ffe35e10a8a874cc11660b33065982ecc10e60c8b0515831ac3ad615a105889df2d5b4a08132f1882734af7e1e23058e8292469f1ada58ea182c142f4615d90eec8548c2e72172911c2696964c7ec5a59af0874ccd1b26518dcd2c7eb416c682a51af0854543a661733045987acc16661f330659826cc11560c6b04c5823cc3ad61f2b1a809df2c2f0ab2a5655285ebdee4adf25049882fc43d220ccd13a18da4c102615930abe890dc2f45caa585cc82b243cc22a58d952c25f444be36930e758333414b60bf0c152c21b42ec608551fcf85ebd7e4a1ceb0f4d8296c17b6087b0a7d8561c108e093105f8b77e416c20c530e81823f410461781057582fac631e16eb0bf58771c2a0e091d065182f4c101a3384df92c53ac4cbddf258b2d8796c2dd61deb0ec3820edbbf1f7258f4d8266c2b361ceb0b75827ac552e17db05c3b77e3764b17310bccb7494400e678537dc9ffbc3fe60c0b1a809df2c16660cb30f308762c7ede17f14c54774966bc21d33055982ccc2d6608730ff98322c11160b114062794967cea0a8d0566954630a4bd7c54d1295a84190a1f110f4d8266c2b36390f0e7585bac13d61e1b0f6d858ec140e0b0705a38556c3a760c870b6382eec2d4a086d0bb1bf7143a06556f17c7823f43da60945048e85384c3e2307ecd12c21b439def4250b42877c42de20b310f4d8266c39d616eb0f6d858ec168e1cfb0643a5715158a43c926dc82e742de9f425ca12a5715cf8a0b46ca12cd7843a6608b3055987acc16660cb30b59826cc10e61ff30645831ac3ad6088b0f95adf1416220891406282cc4165e1e9b0acd876845f1e1ceb04f587b6c44be332edbe2c2a34bfbdd7c58441b1f15cf8b1ceb0f4d887fb8f8b1edb0b1d82d1d158a95c52b50832143e22099b0acd8e43c2dd609eb0aad874ec2d8e0bbb0b52bf7162ec6d3450b49825143c8a1e690baca71442c720c390fe185d232b8b17310e778e77c5486089105988566c13d60bbb0b52876147e5e0b2f0bcc854141092200733c287fcc10160c0b37dc9ffbc16661f3306598d404ef961f0b047582a2c3b161e610be285fc43fe23f6f0eac8834c13b21dfd0ad18334b558b081305be8db2b158b35e10ee0874cc2e6608b3055987acc16661f33065985acc136608730ff98322c18d6098b0eb58222c3e5677cb49a282a341622089105988e43c1336159b0b75827ac2d8e0bbb47a2873bd018a0b2f0ed085a14665e2f8ec062c5e642a0a08492cb787b6419521743129c875631e8b17630fac832142ab216a569a285a4c128a1e450bd7879a4143e0b994e28a8aa4159215230597925bc1951d3458be1acfe3268b17631f2c8298c89321e4364848287c39de0c912b50832141336159b0b75827ac3a7616c705dd85a943c8a30133a507e516a5be1ddd05bca19143d828e450bb882e34cf3e16f92b5083214761226a90f4d8566c39d609eb0a75857ec17763681175485a931c8b53ef05b88ebd43f3609eb0f038c604727e153ec322f71142a7e152118c08281c3c0e15070e75827ac2fd6151b0f4d87e6c17d61de105b882bc44412293f049877116182aff8505c6a16142ee2679f0b7c87c44190ab0454422873ac29d615fb19d08ec25e14226a90acd8baa413d639a8c422c7a6d0f0a56a0d822c768446be14eb0e758546c3bc2d3f927027fe17bf0a2bf1112877e17f30a1f0d55c2a16142ee2089133cf85be4190a67090e7587a6c622287858a988ce842aa215eb356e877addbf1ab85c2c285dc42d0a08910ed0b8e1446be679ef1c2c21b410aa14eb057587bac631e1ceb0b75827ac14061d2d0b838561c11f6177b0f4187e5411fa3df10b9a61616a7de216cfcc2c98fc2df20b8d3384873ac3d36f1850648854c3e30b15510fb08287ccb7217aef0c2c21b42ec617ff0fff85d443af29a05048482a94144a15250452be815460a1f7f047f853fc39fe0aff0f33858dc3c6e1e8f04c78567c3b3e16df0f6f85efc3f7e0897058482dc41736179b0fcd8216c18b61ceb0b75827ac3bd617eb05ed8561c2eb6173b0ee38781c3bb60cc775fc94b7c3bba31810a9f82f043d1a82c9131f85afdfe0ac0850b49853f495ee1e82e042c280c3a5a2692ff82c7eb4165e1f610bcc97bb5fca263450bd798b143e0217d1050f9bee43f0235870f489b0ec3fe60a0b0b3282ccc2d66152b0b359a6d439da0c230b2e878a487dda3058bff87ffc191217090f738279c3bce0be70b0b8785c122e15170b8b87c5c192e0a970b4b87a5c132e0bc705b882e6c2f361f9b062d873ac2dd609eb0bf582fec2b0e1dc70f038331d3c0a09b5209cbcfe43a2d9e058bb187ffd4ce21d1705e0a0b24162e158d0f16826b42b9a1693050189a4bf40b1fff0be38322412cd9a058b5085cc42ffe1fff4002878041202150105d882f1c3f8e16270f5382e9c14ce1e670ab38759c3ece14e70e73825642a660bb57a08877742b1a8404e202f004410cd8405f4028219c6302ae7110a994223d00b0c150f46b00456892683f05fd8201c39d61deb05cd85c6cb59580058bff87ffd3cf21f7f047f853fc39fe0aff0b1b878dc3d1e098f0acf8767c2dbe1edf0bdf87efc112e5b7756fcbafe63b6a1eb50a9f85afde7f30bc141646cfe62f9a1e52e9fcc2d847dd217810548853ac631e1ceb04a29d813bbf31fe9054c85a0bdbf3093b0bac6b7e75af2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b533ec8246c2e76151f4c848591410521db8eb9af1cd466c24133271b8561b8e6b4cb918689e81cdde263c8ed9ac7a042ae209670bb385b9dcba98b358b50a0cd4146e168f0fdf859fc2efe607b2ef860cd7a86af2350ac082044182216110f1b82cdc156ec535301f99c3c988e17d7529aff9e4e775c5358f608aecc3a661733045987acc16661f330659826cc18960b4b0635821ac3ad61f2b3be59a48c18c69fd505319126418461e43648485634a30e4e870e7a82bd49e0617d7066683194162a48b90f6a875942eca1ea105918254c8a25f235ee1a8263c2f1e6c830fad8336c39d609eb05a387feccdf5dc35843685d8ca5be70430b3e981ecad0e1ec13af9750d610da17630b0e8210c148616b70f7682bfd506a98358ac6ad1444b99a8358fcd9640c49e18835ce6a9a48d3faaa03515d99acdc3e01a0358e99822cc16660cb30635875acd7a99fd5b3879c7ec5765afd5f0f8b625461a2a5d4fbeacaecc2b821d330b99822cc3d660b330f99832cc136608730f39827cc2a160c4b05a5828ac18d608cb0435823cc12161d6b0f959b6cbfbab1587744a85e1bbbab89d54ceabb7572baa151b0b8d873ac3bd60b47040399beb2baba5d572eaeb1a461a1a5d58ac68ffb4d07e3053229f9434c3bc199d5853f82afc29decd55060f627562ec61e2d736a823343a265df135e482fec100e1ceb0ef582a6c2df60a470bc38260c3a6a08030bb087a8c16a2170cf36adae6c97dda6d58bff87ffc3bfe1f67047385cdc3e6e1f8f04278317c14be17df0f3f825fc2dfe1697492a854a4a89608f70ac6b1353b9ab179d0f29673562a560b2b0f9582ccc196609b30f39823cc3d66598b15d9a150389ab17ff5eaa85cfc2ef2086d0bff87a35eeaa0bad05fd87fec39d609eb0a758786c19b630531b40856fc7e028f5561aa87774e2b2159d28f863d562ffee754fbaac5ffc6d0a15bf7daab9d5615f208f90f77b35543c3dfb559ff6824b460a6c3550eee9c5642a3ab3550ae0978db66ab17633ef487a4c2d268f1505a370d5649e2524b267487feb7aab0c150e9094225fee2ad55855e99fc39aab1e8d2bec9a48c2a560b2b0f9582ccc196609b30f39823cc3d662bb326c5665578b4a2f54f4aad392c63021507284485fac17d62152e8aac20bd22abe185702aaca5342ab177933879cf2ca7b1fe558fff82fec3ff608070e75827ac3bd614eb05038336c2f0e30d10ac19513c3d824ab93dc78579c3a2e17790f4693beb54ab1fff0bf3b861584a9f255d94a856db64ab088d0b1e9b96324ab17ff0be7a095584abd795594a609562ffee1850be76f15616c6096b0475972d3d8ab94550f4d8566c39d609eb05a387feccdb994559b0482cc4100e0af10ef585c6c3bc1b8558b9885dcc2de64130f42ac7734a30eb054e42ac5d8c2d26df6936bc6c156112214f4e82ac2cd43d320902f02ac5d8c2ffe1fff6bca85c4c3e2616e70b5b82ffc132e153304268e75416f28584ebcac5a842ffe1fff51ca87c945202153305a38331c3e6e0a5f04bf85a5c39d617eb375c8e82418b63c0905b868e562ffe1fff5acaae65417f20cd7052f8785c109a2ded1c3e825e42addb5958fff828dc3d3e1f172ef882134a22a0c791e766e6562ffe1fff6d4a8279c2d2e164d58ca626572f221762f8cac215493b9b195b41f82fec3ff61ceb04f582e6c2b360b7915758d77c3c4a357529f76ba56728a1530e74ac7a6c2b361ceb04f582e6c168e1ffb309f69a563fd61e9b059082d042a61ba95e202958fbb52b17ff0426a2a5411ae4bbf0f9b62a567fda33a1114e6ca562ffe1fff0f5b823dc3aee0c770b3b873dc14ee14f7043b8565c2eee0c270ecb8579c104e1533708a82ed4182abd110eee9446d6e2a8894ec4ac546c2e36e8958e75877ac100e50f6c44ad9355ba323fed30529461c13aa0bfb0bfd8201c39d616eb0ef582e6c2df61e87063dac1231e2b1ceb05fd9a0fb6e2b1f0d668a82de5d62a1da10ef08546c39d60a0705a3bcc555629eb15a31f876db562b1da10ef0947242e35f3158b96821b42ec6092d0b499b8fc3d0a1da10a7eb7b243bc2091d0f8d8ece4d679cd158bb182dc417361f9b062d873ac13d617eb0ac382b1c3c0e0cc705bc983642e5a092d0b499b8fc3d0a2994d88ac7ffc11120c890af3784562ffe1fff570a823dc39ee1e770af3854cc136af6b0d70ac5ffc3ffee2150b4b8265c3a2e153304da879352742a67105038781c39d609eb05bc87a6c17f61f9b0bd682eb5f3c23cb529f7788562ffe41f1720a85cfc2a421e4d7a0a87c9452022e4705a38e8245351f415ea0a94e93682b2c9d0bd67505618f23dd529f7790562a6636e95c0a831e473aa53eedc0acf3b42f5ac8151fe48b27416e1c8158a908227c117e59bed80ac5ffc3ffe1f7f0a7f873fc15fe1e6704b3858dc3c6e1e8f0acf8767c2dbe1edf0bdf87efc112e0b770f84bcf943e4a290105a387d1c39d609eb0f4d87bac67420b8d13867cf97f28a1f350eda87ad42a7e16bf42b2858f4171aed65063c820943c4a14f90b7c8287c39dee52552d2822343dc2d9e4d2f2c7fcc16661d334cf285995c4c9d9e5d0f282dc333cb0b630a95825ad23ca0812c4f2c7eb418da166514be87c5323cb1fad138c8ea5343cb176305cd87e6c18b61ceb04f585fac3d361eeb0f038331d1eca16930f49acb947869e6e585b1874cc2e6608b30f5982ccc3e660cb304d9831ac13161d6b0f95bbd9365cb17310f0885e043f02936504b4ae3946bc297a57db2874cc2e661eb30f9887e143fa60b330f99826cc18d6167304c587cac18a22742dc72c7c042e620b630e9985ccc11661eb3723282ccc3e660cb304d987cc418d6167304c5875ac3e560c5177b2c204cef961f8513a163d9612a639450498878442f021f8149b2bed945a9e3e9efdb2c2d8c6bc21d33045982ccc19660c8b0635875ac102677cb56d264d96165e179904308fba42f5e0b8505648f27c54b235e0f6b2c7b8416e20b9b0fcdbd59639d609eb0f4d87bac4c6de5658fcd827ac3dd6) (ReplayFast.packedGroup 6 0x41f1536a6af363ffebdcd69e68745c136a7faee9e6c322483e27faf76ea68f374baa158d6c4a60f36cade713f18296f7363ffe1f175ae6824fbdb9b17ff0fff8297c3c2e0c9f5ae6d07c4ff5dd5cd8bff87ffc29fe08970a9f876d4e43df9cd8fa39640cdab1d9cd8bff87ffd289a0bff0f9b8213c14be1fdf04bf85bfc2d2e82550644859642a52850d0f9a904e42d6a8f550bffa20d542aa158d7e66bcd3452020b470fa3873ac13d61f5b0f758c14c10d26d590f0f96ce550eacd5534918aecc3ddea2cdba6587524172276e2fe66c5cc43f5a086d0bff877759a1a57d90f608aecc2b8271590e9985ccc11663e591b0d8e2ec2a3a159d0f4e82ccc3e660cb3245c873b4fbd208730f398312c2ce608cb0435823cc144639972cc587bbdb69a1f310bb89e2642ca20b71286287744173608850f08873ac2a761538eda6c5cc43f62171132f18774410124fd2f9a6c21b42ffe08555f2687b04576615c10e99822cc3d66a8750599832cc13661e1f0635875ac3e5677cb34918298ceba61e430f7790d643eb608db0e7585bac1736163b0e9d831ec39f60b71054887734190a16f53df7831742ac9be4d8bffb3434c97a6923041e854ac3a560b2b3a6582ccc3e660cb30439879cc13e6150b06258232c11e6090b0eb5ad434b3161e1f0fe887844b5be1eef5586a713486b21f5b0e7582e6d1a199c4d98298278429d63aa518c7873ac3b9a092d5c14651363ffe15334d468279c17ce1e170a8b87c5c192e09976826b81342e4ad50d209ca1433a09b1fff70c285f9bc09b1fff0a9487965ed1a09090512854954bc20b9b0bcd87e6c18b61ceb0b75827ac2fd61f5b0a9d8221c2b0e173b0f7d8261c3dd61e3b0f038331c61a29e8d0ac6a8e3482722569058b68e363ffe09d5045ab3434c97a69230a9582cace9960b33065987a443ce608f30fe8ad4343c225adf050b8305c6832918d0ac18260cf03e33b326dc90ba4f7de09a90fdc64636155a1781043687d042e820b0d05d485a8c4f619e8d8fff87b0457663419543a8285bed1b850d0f9a904e4156a8a8cf346f86148c71a68d8bff87ffc3dfe08ff4d4682a5bb51b692326c466a3619120bb542866aa363efe6922e546c26145ae98a8d8b9887ffd106aa155778687b04576615c10e9985ccc11661eb3543a82ccc3e660cb304d98285c176608730f398312c16960a2b06358232c10d608f30eb587cac6832598b3491922e4eba674b505b885dc42e221fb10ee8bfc3610124fd30f509094c2b41ef0db25eb3434d246152b05959d32c16660cb30439879cc11e6598b0fe893ffc3e021f812b3385c43561b0b63048282214edc650c50fb282104129217110b8a826847a7e0b7d0b2a8204c146a08d3061a73436bc6e73bac686c2dc42ee21710da86d92ac2e61d50d8fff82be411f20c1766aa8285b0a1b1fad0bff87ffd6c1a176d0bde82d9c3a6e0b8f0fcf8777c14fe16ff04ff87dfc192e09590a99bd834d316737b057c823e5bba9ce0d8a8d938dc7a11f60df0c28773b6c1b17ff7afa874943e4a0ca5148082d1c3e8e08c70e75827ac3bd6151b0fad82f6c3dd61e070eeda0835b81a1edf0a9987f7b041b17ff05ff854cc15fddc0d8fffa90342a6609670f1b8263c112e940d6a06f86142b9d940d9829962445ee1a40d8bff87ffc3bfe08e70f9b8213c14be097f0f7f85a5d04aa152918298da043d1a1de10adf87a847e0208b550aa879a59feaa5350eee8bdc39feb086d0bff8aecc2b821d330b99822cc3d66a875059987ccc196609b30f0f821cc3ce609f30a858312c16960c6b0465821ac11e6090b0eb587cacdab2692338ac9c2cc2b3a169d0bf4822bbebeb17ff0fffb67d417fe1fdf0f7f853fc2d2e82550b2ca9b53b3eb1fff547ab8614139e1f4f052b8749c2fce0bcf06678bac42b9e082f0b7b87f3c3d1a09a34b7a93bec3d822bb3543a82d3c2b1a9e71305265bd7c5ea2bb30e99822cc3d66a8750599832cc13666cd70635875ac3e5677cb34918318d92120a62f17ad9c3c2b1a683f7eea82fec3ff61ceb04f5822edf1ea1d39366bb13d43bba692334479027c813659a2e27aff9e4e77677f6fc7ac77e4169e1f593bf595f64efeda8f58a948796413461e8d703a82be411f2af750fd382b7c3dbe0a3f0b1f85fbc16decd553d5b6bdd63f5a0b637d3aacdd43b060b830bc187e0c156e164f05bf857fc39fe091f2539bcdd42b8278430eee9ef2be6eb4f8b3a076cdd62d421fff6eba828dc2d1e1fbf0b3f85dfdbbaa1f16eebae95d42f1e1e4f040785fdd50ea2bb33387b95d4b5be6922f2baff9e43e01a5758fffaa5d42d6e0aff04cb8547c2bdecd55209b6a5d63ffe817504f38225c152e0c17050bb355550ea2bb32dc7605d71cea08ff0f1b9997c143e1cef35cdb35542d7d8e75e33a82cdc16ae1d570ac6b35549d0e17d6e33af77542b1ab050fd3ac21b42ec61fff0eb88569c19ae1e0f0ecf8217c12be155f05898785c2ade1def66aa85a7c2b1a1e2d05d682fec100e1ceb0ef582a6c2df60a0705239cf6c2f0e30d105768260c3d461d350bb082d44d681a8758e9987acc166609b3063587cacd2464498f03ac5d8daf6a1d710602828142b4e0cd70f0787c7c3b3e085f0aaf90b5c3d823a18ebdac7ffd976a09e705f38545c3e2e0897054b87a5c132e17c77f2ab1783976b086d6f5a82e9410ca1fa704eb82b7c3dbe0bdf051f858fc1502c9b53491854ac16561f2b0599832cc13661e73047987accb3162bb30fe8878442b1a683f28c382fed6fa214f4e4dae7f54f56e158d341f9461db12a0bfb0e7582e6d7d6a1ec172dc6fad6a6ee73baef5ac21b5166a1ddd045eb6cd5496a15890ec485e2410ae168f04c785e3c2c9e1e4f4fea85634d07e0bfb0ffd873ac13d60b3b066d876a43d82fe791b0d87c043a6608b31f2c82ccc19660c230f39831ac11e644992cc58203c2fa21e910bdc692d7096a177f35e4612d7316a1e37059b85addcba998b5843685d8dae6a1d8304218310c14861643057f85635306a36850bcd82efc2dd6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb330b59825ac2cd670f6e0aee4554119d815ded2e8740417c217970fab820dd74ba544b0acb87a342ef2e6d5359187b042b1a50891868a0f34d5bdba5dc8aa8315bb4bb086d0bb1a67b4151215890ec482e242f121627042b8783c151e168f05c78593c190215ed0bf6a84743e1aa49d0f87b2a7413eec19d702e82dc41736179b062d873ac2dd617eb0add82fed0b320987066385eb4175a09d3682a8b9b3c0bb17634bce873ac2b760bfb42cc85eb4175a09d305e6877c42d2616a50ba3b9b25a0a9979d8f0d85aec3d0e0b47336e85d8c10aa17fb0ffd8201c180e16eb04f5877ac2fd61d3b063d873ec190e1f070aa385e1c3f761565642a8304c130a0bcd0b52b56743d1a09b6eacefb1543d8209210b7ba2c75133a4db904e187a0c2b0617f70481877754339899d8eb1828e560321ddd0bfb85515433b097975647067610aa0c79498e87be42bf2dd197eea9461cd07e0bfb0bfd87fec39d616eb04f5831ec3e0e156505de8560c9b729e1d0b7a822444b81ca9dea4e82dc41736179b062d873ac2dd617eb05ed82fec2b0e091b051d8331d32d286190a70732762ec614fd0ef4892842d25d49d8ed085a15da320be8d24ef3a55413ad09d05b8876842d0a0be905ed85f6c39d616eb05a385fecc27dd09d85cd873ac17f63040d04ec5d8c10aae31d063c96e55ba32fdd50f16b4475123a0bad0e7585fec3ff60b470b75827ac2d260c7b0e7d87c1c179a1565498e87be42bf28b1d85de8560c9b7208910b7a64c77351a09b6f18ed6e542ec6d11d0e7582e6c2d760b47309f85fec100e0c070b75877ac2fd60c870bc387eed123a169304c285a943d1a09b7044887d842a6215510aa2624762ec60c1305019f5e3a23b0bfb42cc82cd41759a11dd6f685bddc30a09b7780e87b059c399e1d8bb18215418a616fce70ec268c16f2163d4e0e87c3cb04ad79138a28213418961e4b059985acc2a56096b0b359a0fcef960a630631932642ff6c909040785bac2fee14f90e9d83244c1cd9c1d8bb1aa07450820bfb0ffd873ac13d60b470f8382ef42b06098305018780c2d261df70a7e82e65bbd9a81d8bc3877ac100e2840f80ef7fb42b0e17870fc3873ac3bd617eb05cd8201c3e36f9eceff6c268c16f2163d4ef682ef42b06098345f687c3c109a60a56c4a82fec3bc21ceb05cd8bb4429f216f90407a65542fed8bed8bb18280c3c061df705cc8a10417f61ceb05a385a4c29faddedb15a827db3bdb17074af687c1b5bdbd9ed0f7c824843b521f5b066da57b639d609eb05cd82c6c3ff6f9ed8ef0821346681d9edc876826db33db8ced0fe387a9c14cecced39bd8789415f208f96376932e460a683cd0a7587bac17d61ceb04f585fac2b0e1f470a838560c1306097d0f7e8cecc929dc6edf2ea995bc97defced0ac38761c170e17870e7585bac13d61deb0a7582d1c2ab616c7066d8201dbf59fced8ac18260c12fa1efd24a782d849cddccedc8aa8549b19dbe0ed48aa8773c15ee1ecf04e787d3c14aed8ecc276cb7b470fa15790ea7763b7a1daa8ed063c9c0d351dbf0ed0426bb15475e9f0ed99d0821347fd9d0edf92aa43b62ef2d9f4f076c7eb42a52a16d0b4487a2413121f9705078323d3ada1ddd1868822f499720a070f038541c39d609eb0bf58546c3f360beb0ef08fc043d4208610afbb75b415f208f905fb87fdc170afd6d1cf087bdbfadb1d990a828b9a3badb6ef125f8675b7079a1ef752ea8546c3e36ce0d0e7585fac15f208f9050382d1c3f0e0bf70ffb8560c1306150504be87bf4676615f70ecc82e1429d23091048c685b78cda1f0d5736825c53cda1e8d0ecb679b64cda1f5919666b9b63d1ae66d0f7c824846d9a607b2ef88fd23ccdb0c770ebbabf538cdbea6d41368335c133e36cd5fd6831dbd4db094d051b829fcbbe2607b04d1831e43df20af9047cabdd43aed826d8b9882d8dff5a1d4d05a6830dc10fe157f2be59512c2ef2e6d5065f822d5cbaa83cd0e97aa1b4b346c86d0fc087bf4fa5da86d8f60bdf5390db64bd2cd187d94106a1f4b046582ccc3e660c4b0e95b6a33ff5ba7ad76ea6feb62ef2850cefd6cfc0410da17631ab0886fc3b5a17a90496823242d26085d6e6a69eb610220c110e9ba8eb43b2e1ef904908b2c43c621e9b0ecd873ac3bd60a07056d8c344fe9da3ad8ba885de56c1983ad843685ffc3ffee5ad040e85d9c3dfe08ff054b854cc176a7faf534682cfbcb5b17ff0fff85a85e35a1d810f1b87cdc13ce153305da9febdb39a1dd6f8d6c7bd5a359b1ad84da8745ba35b086d0bff87ffdcd5a0ba50bd287c7c15be1edf0fef8545c176a0c890a99b5ab5289a0b5eeb56c5e352d5b09bd725c79ab62ffe1fff45568263c109e0be705da832242a667faf428682c3b155b17ff0fffaa0b4182ad9cd0fbf853fc3b3e1fbf044ba20d5845af4ad7afa94b7c16123a3918687d2b63e6a1eb50b5fb68b4143e08f96596873bdd15a0b090af08d06416e1e8add59687b0460a609e16686853acd246083d0e75854ac3a560b2b3a65856ec16661f330659821cc3ce609f30a858312c119608f30485875acb3161fd10f08aac34754a16a50f228c63b565b3419769672cb7e65a671b66867ccb6576615c10e99822cc3d660b330659826cc18d61d6b0f95aaa34eba5ed2dc7168aecc2b821d330b99822cc3d660b330f99832cc13660bb30439879cc18960b4b0515831ac2ce608cb0435823cc3ad61f2b2cc59df2d551a0c63245ca78b51a1a1dd0cf16c5cc43ffe16510f98bfc331c5bcd0d3491854ac16560b330659821cc3ce608f32cc5a34343fa1da2dabecaa1d4d2462bb30a9582cace9960b330659856443ce608f31d5f708b63e4a0aa51480a1434168e1f470f5a82a0c39d609eb0b5fbe7343eb61eeb050f8c14d9aaa57d9543a821a439de692315d9a8b33505b1fff53e687c9452020b470fa3873ac13d61f5b0f3d87bac3c0eefcd0a99a7f37281a0896f7e6c5ffc3ffe14ff0b4b85cfc83e21d210bc6ab5546db1a7cd8bff87ffdab9aedcd55e685a5c1912) (ReplayFast.packedGroup 6 0xaa95e2a829ac2b8a0cc50fea87ccd70aa0a8b059c82763d1071763042a82cc43d36099b0acd873ac2dd609eb0f6d82d1c2c36165b0aad85f6c2d8e1ffb05f8856b43ba616930bd0853f5a68a1e530ee187d24a00217e8fd81c53f43ca608190ee187d23d6071d4317b26ac0e16e20b9b0fcd873ac13d61e9b0f758f94c4c6da3038aa8854c41922178105ac85d042b719d038f968203429e9ad038ad6825d412198d038ff98282c166616b304b5a67942cd677cb103c6140e55d61ceb0ff590013b20717ff0fff87bfc11fe0bb5054b6240e10da17630bff87ffde8061fed040e830742f7a089306498759c2ece1537059b8763c2f3e15df063f87bfc2bfe08ff054b854cc191233610ac387e1c39d617eb0a7587c6dd8060bcf70c287ddc6742229d0ef087c343c9a7dcb05bc82cfc2c7aba94f601d512cff5e1f776f5e82cfbe8071fff73fe82a95f40af003057f878dc131e1d9f0f6f87efc112eab7d296f9624416123a38f801c5ffc3ffe0c890444ac4543dce1de70b0b8245c2a2e17170b4b87a5c132e0bc768269febc3a2e1e8d0bbca5133cffb8f3d74beaadf572fae57d5abe854cd3bfaf3fd0f0787c7d22aa1f4ef9fec7ffd47fafdfd04ebb37f42a2da3fd8fff8215d9bfa0be6fefee455554aa0a5766fe677f62d1e0adf48aa8273b9bfb086d5bbea03f417020a890ac487624171216270bcb8583c2a1e0a8f05c78593c190216f7506ea15f43c9a15214ebe831e4104a14f90b7c8203c2feeeafd05b8a59f41736179b062d873ac2dd617eb05ed82fec2b0e091b051d8331d32d2861944ca85383d5fb2c6105fd85fec3ff608070e7585bac13d61deb061d82d1c39f60c870acd855ec2e3617870ef0876842be20af104fb824c42f3208490f48ba3f43bba15830eca936e4141a1cf4f47ec5d8c8b720ca90564827243bee09990b0185a4c3d26e6e50f80603f610daef7d05d282194109aebdcf7bee837522aab75d4276879350af9b77dc1bebc955c30a0ccf506ea15f49c9631810a8385fac17d6215365be6adf7a81aa57ce5beee5f5cafab57d792a854cdc30a0ccf506eaf5f50af9837d8b7bb8614136dbd7db6f7b1ac463019d7d8ba8a95f572fae57d0a99b69f56afb1e8104c0a45543a4de57d8bffb15f34afb098f481e715f6109eb7dcc2bec2c3d22aa0acedcbec21b4143a161d68aa7a5f62ffe1fff0a94bc9f43d4a0ba70fd385b5c13ae090f058f87c7c39be0adf0f6f87f7c147e163f0a8b854cd54faea7d0490b69f32cfb085505b882e6c39d60a1b0a8d87e843bc1da7d981c82135d8a9ea7de79e859db54fb0c790f7ca0eb42cedf27d8b5085ffc3ffe8cbd455eb96f43dce09e70ef382f9c2c2e1e17048b85c5c3e2e0c970b4b87a5c132e0bc73fd78745deb7acdbd69de92ae5c0fa30d105038781dfcaa1ceb04f587a6c3f36084d7cf0781f7ef7a207f0ac1a3ef439d61f5b05fd9513c3c0e09eb0fa3ab6f31f7b0b4773de7def7577a1ceb05a3a9ef5cf7bfe5575de69ef6170e09eb0acd8336c3f5217810b6088d23d77b164d4cb46aef610da1f5b0ac3821a42f3a1582e9dec53ac3dd60beb0e75827ac2fd60bfb0ac387d1c2a0e30d156dec213532d1cdbd8fffb7af42bcdf5bd8fff831e43df2d9f50af3796f610da17630bffa3af42c3a17130f898739c196e16b705278797c187e1d7f04ff82ffd3d7a81bd0bc6822fb037b0c156f5e8213439eddebd8ba8a43b33d7bd23d0e7bbc8f4182a90ecc75ee9b54ff5ea0dd0f1f8219c3a1e089f0aeb87cfc3abe1dd7049f8327c161e544b679e879db157b1fff0e7f82bfc3cce16370f1b87a3c131e159f0ecf85b7c2f7e1fbf044b9512d9e7a0b76c65ec7ffc3e4a2901410682d1c3e8e1ceb04f587d6c3dd61e07545e878dc131e9fccd45ec5ffc3ffe15330eff87d9c2e6e1f370fc78213c18be0a5f0bef879fc12fe16972a25823dd9e7b177978d663cf62ffe1fff0f86bc0f5f87a9b3d05c08249c109e1e4f05f3854cd04799b3d8bff87ffd6a7a0bff047387cdc14be1fdf04bf85a5d4daa544b1480823dc168e1f470f46873ac13d61e7b0f758781ddf99b53d843687ffc2a66e13d05d285e943f4e09d70f8f82b7c2c7e1517449ea5ab416bd893dd89e87a342cedb13d8f7c82485d8aa2038f09ec5a843ffefa3d0f738279c3bce16170f0b8245c3e2e0c970f4b8265c178e7faf0e8b87a342bce1ef97f2a9a0fbf47b1763411e85c4c3e2616b7691e873dc3d1af23d845f826f58291d23d8f7c8248479da3fc95a0a82dc3047ba0dd786e7f0f62ffe1fff0a7f82bfc3cce09670b1b878dc3d1e098f0acf8767c2dbe1edf0bdf87efc112e544b05bba20f45202ecf95fd6854fb107b1e8d6ae67c0f7e7bae03d6a06a40f7602a15cef01ec7ffd6fba153357ee87e9c13ae1f1f056fb9f742a2dafdd8fffa45542fce1d2755ee6df762ffe0bff0fefa4953cfbb086d55ee82e9410ca163f0667b86142ceeebddf42a880e357bb91550417a837531b9f3dd843685ffc3ffe0b810544856243b120b890b138249c2f2e08570b078783c2a1e0a8f0b478263c171e084f0b278793c19020be70b7b854cd41bae1850587826dc2a429edd762a82dc417361ceb0f4d82fecccca0b3105d6b2a742a6a22c4cf6ec31e429f216f9040785fdc3dead8950ef087a8410eabadd04c69343c75d21fcadd6ec2d8c10ea683f04c682fec3ff61fcb0415830ac39d609eb059987ccc13660b9b0acd85dcc3d16152b04b58742c3cd60b713be585dc411221da11f90824c413ee17850f4885e644e86aac4cc6ee4554139e1f4f05678295dd2a9f0ddbfd7bb7357b9a1dd70587abf5341bb173105b183055c6ba0bf90bfc87fe4100a08d70b0787a7daebab75dc8aa85d3baebb158d1ff6b6255c3e2fdd518298c3442b0609830ef0a0f3412fa1efd0f5082184145e6acb1f8085abbc6bb1fad40ae826942b4a1ed70a8785c7c11be14df04ef820fd82ba152937e585de43d1ae6d50baf822d4e6f60af9047c875bc17dec95d0eeea8f3392bb0b63058a8312c3c96)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a50644a240c152eabe2f5f1f0d8c3dbdabe38bff87ffdfbc6a56306448222494721ee70ef38585c122eb962fef1c7ffc39fe0aff0f33858dc3d1e159f0b6f85efc112eab7d6ae687c242a52ece2e2f1c5ffc3ffec4e30fbf823fc29fe1cff057f8799c12ce16370f1b87a3c131e159f0ecf85b7c3dbe17bf0fdf8225cb6eeab7d6ae6a240c2a521eb50b5fa338dd9c6092155718ea94d2321d317571b5f0c6b821f5af571ce8e4b121aae3d97187774b12208bd6eb66cb8ff9c61ceb0a75898dc3b361deb056d8bdc3f9c71e9b0598874c42de2e962f671c2ddc2ef21e8d41d66338e18f21ef9047c82be416ee0a1f66aa873bb89c717ff7021a5f0d4ac6c3636eb1831e4164a89036c81928e48272a0e36821825fd4ec5a0e38bff87ffc3dce1de70b0b8245c192e16970f4b82f1c136a1d1773b18579daa1ae68cf3b1c5d453b45a7638bffb410c83e21dff0fb385cdc3f1e084f062f8297c2fbe16ff51b1823dc3df2c1630be768d8f1eaa8254e1b1c5ffc3ffe1fdf68218545bbac71fff7ab182f9c3c2e1f17054ba1f0beac717ff68218213c14be1eff5fe16958e2ffe1fff05ffb410c132db9638b4b87a5c178ee2c2f4b1c7d6c2b761fa90b52823042d323ebee8b1c5ffd82c60a7919ce8787b82c70c150b1e85ffd5cc61eef0b7ca598d7f85ae638bff821d50cc61e1f0a7ca1f0d2cc72901375c82d1deaca1f46c331e498c3e4a0ca514809bae512060b470fa3904e439d609eb3f48a655324c717ff5fe182c943c4a89030f9a904e42d6ab1c34caaa3e8d28c61f811d6989edc16c20c6eca31f618c1062b86372b282dc57546c2a2dc31c77344c21d8639d08a018d20c60a310bc0853ac39d60bfb7211856b320c720290e7587a6c3dc20930c031c7cb416e20891181487a6c14b6093104f082fc31f4717311af0877043a661733045987acc16661f330659826cc10e60c8b063585dac2ce61d6b0f959df2d0746e6e5062887cc5ba4a97a4c1d1c7eb43a860b054b51ab6933b4717ff0fff87b9c3bce0be70b0b8785c122e15170b8b87c5c192e0a970b4b87a5c132e0bc70a99a1f0c18f20b250f1287be429f216f94481918e4142e0c170f9a904e4156a09b5708a858f532aae5257e51820c412a286a2cb51c5e8c162215230f668d8d30d47b2a30f96aea8e101a302904368215410f614fb4e818dbd439e9b2a3e15182dc42f3616eb048d8238385471dcd1a8c856b3f947c7230bb8877341122cca34281824c39947086d0bb1821543d36099b0acd873ac2dd609eb0a758281c168e161b0b2d85b1c3ff60bf10ad687f34125a16930f4985e042f421f8104b4853f52f4a1e5352f28790c3b86091d0b2eb4a0c3d520b450662b0a0c16668022e391fc08d624635e10e9982acc166616b30ff98322c1116cd230bb182dc54d920b9b0e7587a6c17f609310ad6878442b9afb6504a985a4b9a471763042a87cb4125a0b7105cd8316c39d617eb050d87a6c12b60bdb05638331c126216930f08a03156045b1238bb187ffc10aa0b7105cd85e6c3f360c5b0e7585bac13d617eb050d87a6c12b60bdb05fd8561c158e1efb0f758781c198e09310bc082e8524461f2d049685a4c3d26fb0352f28801c3fcd9223843685d8c2b5aad0306668573412ea1fe5481185a4c2a1a091d286282b4c11fa08190ace85a0bc84714eb0575873ac2dd61e9b0b3d87bec1262ad0304ba82b04c03e150cf811cea947ca5b023a86282e85f6059023996f854154bca083375816008e19160c6b49416ff0e2ffed04304bfa1f0bdf87086d6be187774e2b2159d129f876a3af87253f0fd465f0e2ffe1fff0f9bb410c13cd87c38bffafb0da0861dff0fb385cdc3f1e0c5f0bef879fdbb8608f7412a85de42a52165941d6a240c3d1a41f0eee1c5d8d13861e9b04cd8566c39d616eb04f582e6c168e165b0ffd9663c16e21dcd0448856b4125a169304c285b8417e189c3f0e18ce844c6db1c38f9a904e564aa41f0f0e1c7bac13d61f9b1ff687b846bbdbec38bff87ffc3dce1de70b0b8245c2e2e0c970b4b87a5c178ee2c35661bed0c3cb230d144818781c2a0e0b030441827ac2fd659e90fcd82fac957235def161c7ffc2bced04d0bbc854a43cb283ad448187a356359acc3c3a187965120609b55c6187a6c3b361ceb0ef5853ac15b64ab917b86e30f61864ab90e988d77c173617810e7585b04f59db0c38a7587bac39d609eb043d853ec17f61f9b0fa382dc43b9a08910ad6854c4125a1763042a85a4d3a06080d0ab28770c39e987438fffbed0e2fce0b7979a1bd00c124a0a597c21877344071f3438fff87cd4827209b50e8b9fb6d00860c2504928216414b21703040bb650c3b9a08917ca1873ac29d6ae9504cd85bac2c36165b58217e50e14360a5b78ca7650e2ec61fff4b21824b416e20b9b0bcd87e6c18b61ceb0b75827ac2fd61e9b0b9d87bac3c760cc7131ba8c0c2d261ec1050b87a4d4bca27b6cb21e510c754a0b71043687ffc1736179b0fcd873ac2dd609eb0f4d854ec2e761dc70f1d8781c4c6e0bd3518187b0418460ca3050b85d64123a27b70a8ea340c182e1fc30648858e328871763536485a4c2b9a32d10ad67e10e2f5a0bfb0bfd873ac2dd60b9b0b0d8596c16e2b0438448bc653a087095905daa240bc0876db729c1a240b8087538304b36010e2ec67edb05bcaac0c2ee21dcd0448a4e0d8f060b310f4d8566c39d609eb05a3a2e0b8f071763534ab760c39d60b4105a3854c42b3609eb45c1c2eec3ff616a56546856b327071d850fe2ba20c3d829d830a9882545bb073029534a6760e10da17630fff821543d36099b0acd8766c39d616eb04f5877ac2c760b3b050382d1c2c36165b063d873ec2d8e0bbb0ffd8306c17e2f1950ad682c85993a1fcd0ee987e042d261e9369a28794c182e0b590f218770c123a15650b2eac1543fea5db9050ba979585060b330645831ada5061ea90662a4a0ba50734ab0fd664a0e3d520aa90ee2b599385070b630a95825ad33ca77cb0409a27942cca0a490f11a19943d52) (ReplayFast.packedGroup 4 0x1fff4d4982294194a2eb12dbbb178c2a52e18542f085ffd352608a506528bac4b6eec5e30a94b8615a0867958cd49fb44d1206d9036021b7c4c18f217250f92b178c3e1a82934d89aadf30527ad130a9487be529261cff0f33858dc3d1e159f0b6f85efd075a0b76ca49c5ffc82724a395849907c5a0861dff0fb385cdc3f1e0c5f0bef85bfd46c608f6d849c7ffd5a261ee70ef38585c122e1e9705e3a0eb42bcddf138bff87ffd5a269d13758987b9c3bce1617048b85c5c112e16970f4b82f1d4fc6dc130426b8b0b3627e68d51097ac4f5a26ed134e89b8c4d56faa7e36821b884db825e313f5f1ab44dda269d130a94b344c154aabe2ce89e5f0c3c6ded13e1098263b5a27a563057f7344ff426d0430eda873fc3cce16370f478567c3b3e16df0bdf87efc2a7eece30490baf8d2c2681130eee96244117a0a073778873ac3eb637bec089f584c3eb60adb0e75877ac17361d9b05b8baf8c2f02095117df7584fd7c62f70cb09c7bac13d61f47148082e358bc5fa138bff877fc3ece17370fc78317c2fbe1e7f0a7f907c5b826084d47f17884f04aaa2138b26bc953842717ff0fff8213da0860be6ee09c5ffc3ffeebe362f187c94194a29010a99a240c168e1f470eff87d9c2e6e1f8f04278317c14be17df0f3f825fc2dfe1eff0b4b873ac13d641f10f4d87d6c3dd68fe30ba88ce84d2021d3168b1bbf0c2f9d8fe38bff823ddcd1a17790f46854a50759a7e38fffbaf8c154a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.upC 0 0 [16, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 5, 23] (by decide)), ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)), (m.upC 11 1 [10, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 27] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 4] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩, ⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [8, 4] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [17, 23, 3] (by decide)), (m.upC 19 0 [17, 23, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.upC 25 0 [24, 17, 57] (by decide))⟩, ⟨(m.upC 25 0 [29, 17, 9] (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [27, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩, ⟨(m.upC 31 1 [30, 15] (by decide)), ⟨(m.upC 31 1 [30, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 43] (by decide)), ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [33, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 5] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [39, 36, 54] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩⟩, ⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩, ⟨(m.upC 38 1 [46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 41 (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.upC 41 1 [40, 43, 45] (by decide)), (m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)), ⟨(m.upC 41 1 [40, 33, 57] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [40, 57, 9] (by decide)), ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.upC 42 1 [43, 34, 58] (by decide)), ⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [40, 34, 10] (by decide)), ⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 41, 11] (by decide)), ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩⟩, ⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 15] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 40] (by decide)), ⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 49] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩⟩, ⟨(m.upC 57 1 [61, 49, 25] (by decide)), ⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩⟩, ⟨(m.upC 59 0 [57, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 56] (by decide)), ⟨(m.upC 60 0 [62, 52] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 44] (by decide))⟩⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩, ⟨(m.upC 60 1 [44, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 53, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩, ⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩, ⟨(m.bitC 10 0 0 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩, ⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩, ⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩, ⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 43 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 43 0 1 (by decide)), (m.bitC 43 0 4 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 46 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 49 0 3 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 54 0 1 (by decide))⟩⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 3 1 2 (by decide)), (m.bitC 3 1 3 (by decide))⟩, ⟨(m.bitC 5 1 0 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩, ⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 17 1 2 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 1 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 21 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 2 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩, ⟨(m.bitC 33 1 2 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 1 1 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩, ⟨(m.bitC 41 1 2 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 2 (by decide)), ⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 0 (by decide))⟩⟩, ⟨(m.bitC 50 1 0 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩, ⟨(m.bitC 53 1 2 (by decide)), ⟨(m.bitC 53 1 3 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩, ⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 61 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 3 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 1 25 0 (by decide))⟩, ⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 1 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 44 1 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 52 1 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩, ⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 52 1 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 52 1 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b48 : f 48 = false) (b60 : f 60 = true) (b65 : f 65 = true) (b66 : f 66 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 96, 121, 131, 132, 143, 155, 158, 193, 213, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 96 ||| 2 ^ 121 ||| 2 ^ 131 ||| 2 ^ 132 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 158 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h96 : (2 ^ 96 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h158 : (2 ^ 158 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h4, h65, h77, h96, h121, h131, h132, h143, h155, h158, h193, h213, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : assign p 65 = true := by
    rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : assign p 106 = true := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b1 b2 b32 b38 b48 b60 b65 b66 b71 b77 b79 b96 b106 b107
