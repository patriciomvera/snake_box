import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583))) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 120294539230241169366663302) (leaf 1187857))))) (.fork (.fork (.fork (leaf 44532435656719) (leaf 44532435656713)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))) (.fork (leaf 97316511015053) (.fork (leaf 88520417992841) (leaf 97316511015049)))))) (.fork (.fork (.fork (.fork (leaf 97316510998665) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136348821) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48930482233365)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 119307280490633)) (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 34636696870927) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 56628540137479))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 59927477723179))) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 34637770743847) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063)))) (.fork (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 130572843752768134553338000) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 33538661834789) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573461) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307581975) (leaf 65425170161703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135802505322647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (leaf 48933703852103) (.fork (leaf 44535120453641) (leaf 48933166964745))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933703852101) (leaf 44535120437257)) (.fork (leaf 57730333810761) (.fork (leaf 48933703852041) (leaf 57729796874249)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 44535388872717)))))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61028331806791) (leaf 52232238784527)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 61028197523471) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 113813078204559)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 134705007206611) (leaf 134704470319253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 65426915254343) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 142057860602721072089546950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 48934106505241) (leaf 103972048137830297449857048)))) (.fork (.fork (leaf 123709622509781) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 69825364418639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 144476007398866557538582686) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930162520133))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147497805479605312215908520) (leaf 1925227)))) (.fork (.fork (leaf 61030211084387) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))))) (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (leaf 62129856913489) (.fork (leaf 70926084202577) (leaf 62129722695761))))) (.fork (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 2023543))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554793) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4260177) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4325717) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4276581) (.fork (leaf 4309349) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4260199) (leaf 4276583)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4424093) (leaf 4440477)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4506033) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4440531) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4473303))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4522495) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))))) (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 13690953804) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dc305714d32646121e809264c322c2e5538c98bdd8a3263f7630c9866e8af4241930b0b0af54fd265e6215e297a4c31ec2ccd37498aa8825024e931f5d1d244ed26197a32910f594cd263c7a08bc91a4c56ec182d3d498569832ac2a760cb91ca4c2c8c1a6529499720826aa62932c890b3e82b8c7e120c5a9b24c34cc1a460ab49d24c5c742d6a3b889924c322c2e5608b89e24c25cc3d652c498b5487f9410a9244984008c2443d01284984dd85eec2b761fbb04338585c79412789865c8bc0277130c9915e887eec194e09a70ed682db26b130c991b844962613160c3a9cc4c2c2c7a1129898b568788c4313088d1b988578a5d1316ad0446889043bd62a898f858786a651315f90efc87e8c18612c89856985e8c77c23a9106994a2263b560c5b1df085fe27e130b0b05ed4bc2616a215709b84caf4411da1fbb04d34ac262f7609409984c2c2c1a5523098bac822e27a130d2b045c4b42610020aa10f50857e272130ca10efc4a42615420c309884cbbc415f208549f04c76e419721f23065582c2c15b52a098569828ac3a760d3305b2855943eb124098fdd85eea70131feb04c5822ac117120098be482fe43bf20be9061849fc616160d0a9df8cbbc43a912bf18ef48215267e31e810f8485aa27be30b0b0a9d4b7c63d020c890af885aa273e30d3304c587cea63e30b0b0ed5487c63f460cad04f14bbc62f9209190b0c85aa275e308010eb0833843d0122f185718f3c62f460d329678c322c2cb534f18b5e85c0c61e138f1856585a2c2fd530f18f81825ca41e30801044585cac4c221e8093b8c26b44ae13b71862d859f256e316bd04da82634151a2c71042182ff24ae320e11f7088f8462e3164b0ea582c2c13160c5b0a9d830ec52212a7184a589cc43e1922718b3e8f1c616160c5a9638c5af4131a0a8d0f01830b43e993071858c85b84135a09b097d8c322c129537b18b698258c79213bb18551825ca57630c8b19d8c5cac3e7123b18b33832f27b6316dd15e8832f43f760c670b3385eec2bf60bbb063d87fec19f60ce90404825043bc20a710bd08772269630cbd056e8d4c271631fbb0afd4a2c62d7a1f830bc182fca7e6315a104b84bcc63e1a37318fed89cc619160bea9d98c59f43c4615e29998c22e42bc63d318b958322c3fb535318f1e87aca4a631e730f594e4c614de1751053f4c4c63af20cbd1f18ce844190d2e318fdd8d8c6168e09d49318c7c3474631f390ff58262c11552231865c85fe278633dd10fdd8af42686316bd041a828d417be16dd1018c32f44322174c97e8c7704128137d18ef987aca4fa31fbb05334ef463eba2ed095e8c299c2c2e2601065e4f7462d7a1d670bf382ff473a31f530fc18334a63a30a0504438fb462b761e869768c242c6da316bd065e8219c18ce0a670add82eec3f7609670f5385f9c19a61f530fc182ff4106a16350eb649d46100217c90f4085aa415421e1904d84b546157a1fff0601834d45ca21d5d0b2882d9410e52e518be4879a412d208729d28c2b4c2c8a0b130ed988e4278a30abd1fc88a144161a0a03045c4a1462dda0aed0679481461a6a094c9fc8c2af43ffe167d0ec182c34143a0b5d11c8c553415693d91840085f2412220d110b584e64615a6302113f08578a43233a1105134fa462a760b0b069585ce24d230b910b544ea462cb60c8b059d4ca46182e22918add8219a79230c730b514b24613b20b829a48c78f418c61f2c9c48c2c2c51230d2b0f9c4c246157a0ad306858cc447dc13711855e82b4c2d9620e11988c2c2c2b861dc31e404b4462d7a1e0305818334a722308150efc4a44660423c109888c2004680217c89f08c322c11152e11840082584728126118f6c87ce274230bbb06334a846177608469908c56ec137609409e08c2af415a630110ee18ef8470420d329808c2af415a616e304f18570c4fc3080b06994ef86157a0ad30ee18858247c308010be4893843d0209d104b0826c463420d190b544fb86157a0ad306858222c3d160b0b06458262c17b60b3b04ad8d58249c317c90fb08fa84634216a89070c2af415a616cb04e58772c16160c8b04c582f6c2cb61f3b1ab0cc0841a66080b1c108278c42c31da30b3e4f9862f92175f05bf85aa24cc317c90fff8557c12fe16a89130c56c4198208b89630c28f4117934618b6e832f248c317c9055e82b4c6f4216a90ebf8574c674137a1855e82b4c16be1dd319d0c59f43b4616e304f187e542b6209910ac887c8a63431e190ee8826c27d430d190f48856c26d431efb0afd856ec3f760c1705338f2864c0208bc9650c5a4c17f934a1840085f24157a0ad3149087a0413a2096104d8878641a321f950af18278c13861da30b3e830cc146616a89490c20042f920abd048883444146e0d370f58859f43f2a1da304f14f0862f920ad30f94822a41a65382184058588c2bc530218ff985e8c13c53fc184008296c12b61f0b04c587a6c3d1629410f404f706157a1f6104c88b3046a82167d062d82c2c2c961eab05ed85ac42b621f9504ca8278c2df223009660c2af42bd60beb05858322c18b6094b0fed859f42b6209230fca8578a56831dc905e4821243c12094096a0c7d74197935418fb0822d4111939418fb087a02528308010aba827b416421f0c9720c7c2c2fb53641841887a024c83167d1d20c7a0412b6098b0f45489063c46164c9e20c550453021fbb0bdd857ec12821dc905e485e8412e2177b067d856ec18f60c170b33898045b030b69065e4d6063c4616e292c0c250410921dc894c0c585c4c02268090c0c5eec2bf609410fc4877224d0308fb05338aa062ae232818fb4832f2450315bb04dd4f20617b616e29640c5594124a08549240c5eec2bf61dc905e487e242c1209409780c5c142bf13701840a85e8c3ff13b01859182d942cf133018491859e246031f050fdc4f4062da6080705a38585c4c0209d5058a87acc3aa20c090f6e833a24c0330010b694e8062f760b870623825042f0a160905a24d0063d0216a904458322c1395300185058782c3d65) (ReplayFast.packedGroup 6 0x37e5840082b8459893be5855b87a142c9d33e5864b87a142f2d3de5840082af43baa0bd504ef87b84778931e58655876ac4f113ee58bd185d941a6536e5845b87a1415ed3ae58edb87a142d5d32e58400879842ec21e809672ccbe4798934e59c3c8b1e249cb1efb0afd82fec2b761fbb0b3d8259c182e0a67040b8efe256cb08010be48342c2d962d659eac87a026acb0abd163c822e452b209e30f9c8f99610062e658f41859f26ccb17e50699499963d8e15c70ee3856ec3f760c7b04b38305c14ce1fe71dfc4a19611860b0c9832c26b413bd20658b658272c16160c8b06958596c58f208b899d2c2c8c10f123a5840087a0462223ff906854969671220d0a9cd2c568c2cf929a58ad88764449b121a5859d8c7a27d4b164b0aa582c2c2d16153b06758c7a410a922a584318588c15c52ca58f418278a694b0abd06858222c3d160b0b06458262c1a560bdb059d8256c117231e90b3e8200c2bc52d2586858222c3d160b0b06458262c17b60b3b04ad8c7a476612625855e8592c52b20b0b0f118edc2784b22610f404b0963b8616e29a12c256413223059045c4a0962d7a0a7b1b22859ec15860cc313e2c2d9c17f93bc58461826b474620b0c91e2c556410f13dc58be482af415a61fff069985aa4164608790af182b8c14f215590428859f42b4615ac9162c7c2c3ad53cc59a6289312598b0b610f404d316133a2c189262cb514133a3a0510828e7e2418b080106858c61416421e8093a2c2af41a562685163c859f42ab20b3896a2c2504133a254584dd85eec2b761fbb0f7d8f91657a22e4585b482f226c8b09bb0bdd8a1242b761fbb0ef38585c4f522bd09a22ca1143d6e0a8504db4a1162d0a1e850557481162ad61d6b058587c2c1a560a5b163c87ce2670b0d0b044582c2c191608cb04e58efc2730b1f3919848c6163f56156b0ac2827125d0b15591df04da162c7a36289342c9c1410013a8585698342c11160b0b064587dac17b609cb059d8bbc463d222f89042c25dc2d0a0aee9782cd3e41001370598f8834aa4e0b0a5b0f2d8256c3e16168b04c5875ac18d61e8b0ac287a042b1209c49082c5b4c3df636a10add8305c53d13a0595e8832f43f760c6705c382eec2f0a1ffb1f548342419d1300584658f1c456f13ff98585876447d3137f98f5087a024ff328e90f954efe62d7a169d065e822f44f522df9866182b0c17f925f98f4982ff273f3099d0b0482f2263f316bd0b6987e6410b20a590ba28309415263fe8997cc7c746e3122f9842a82b8c16ca3cf09a7cc342c53921e809c7cc5f2456f232b9107cc5b2c13960b0b0645834ac1116257895bcc232c15960b0b0b458342c3e5625798f9c8e5e610020abd04ec898446992167c973cc554c17f936798b3e8ef842fb21ff8953cc21b414da1db30bae4f1e61246167c963cc2af416862518923cc256c2cf9387984c58256a50f30ad3062d8596c16160c8b05ed82cec604239491cc84cee612b21e8091dcc2af456b231e9044687c342bc61ffd1dac4c6e61006167c90dcc27543a8e17471b5cc56ec18f639a9067d855c2657316a91778832243a912cb98aba87a0269731f0b0f4d857b271730801044687c347eb21f350aba8e9026e7308010be482c6458720b0b0b2582d2c119615eb1838856c4111a1f0d055082b043d0231110f45857a41316154904ad8fd643fe12c398be482af41a1616cb062d854ec2d5231e918ec8252c3a96295906458262c17d60c3b044687c3413c639d98ffe8a7662d06167c98ecc20042f9230710ad887b442bd21e81056082304111a38f10aa44b3664ae22a5915ac49366136215b118d082744132231109facc2af4111a1f0d0b9a8ed6612ea167c95acc2af42e861d430b3e4f5663da216a896acc5e443dc215b10fca88ba252b3164b0ea582c2c1316153b061d8c4624cb30a9304b94e96617a209b0952cc316c2cb6095b05858322c1316164b04e587a2c47c130598b958bec42b613f998b5e8258c2aa62e9905fe82a4c12ce0cd30add85d9c2d853599859587c2c135539998f9c834cc7be20d2a90ccc2c2c7d33164b0ad84ba662d7a16d30f298554c55331eb305fe8585c3f761d66964cc5b4c137617bb0add87eec122e16171e244fc662ad20b78978cc28f42e793719960c85af452320835061a875f411fa3918968ccada457a1351991a487b1a4a331f430b3e4e46644d23368948cc33744231311998f48578a423325c915e84f8662da62bd1065e87eec10ce3dd10add82a4c78330c170f594b06618120bc91af48e066542209fa940cc585c3d660a6719a44ffa63ca61eb297f4c2b4c70520ae304ec82f6c161623e98ed5854ec6e020d329af4c5af43f320a5905a24a7a63dba353098f4c2b4c3fe627e09f74c54ec16760b0b0645834ac41e20959045c48ba62d5a1723049a8862269d31f530be287d1271d31f5d05a64a3a62d160aca9874c79d43d0120e997a4833ea7ed30963051382b9c4b51276994c082a3456d31fbb0ae34cda6133a38691eb4c258c3df615fb0efd82fec6d4215bb0fdd831ec2cf60c1715e88239c102e16c313d4489a63d3a0a8d0ee3831ec3bf63869860482f2250d317230af14c1a6696208bc9034c5c8c3fb615e297d4c24247b5137a98570891224f5316d306698234c14e623a98b7987aca7b53089d16d4c2f247162298092d4c5a8c169939a984dd8a6a63ca2094098d4c26ec2b761f869f54c76ec108e0941041087f0416892aa9851c87bd414c122a98ac98228c12e52ca98ab885dec3ef60cfb0add82eec18f609bb060b87fec2e8e166704a0898042da608091894823a43dba09d5048a87aca625316d3067487cf413ca35309b14c7b743d65262986728275274533f090af14a8a62c06155b0ead82c2c3e16153b0bed88bc270533149055e4a0a62da60c5d052e830fc153e0c1f059e822944fa2248099e4c7eec479316dd15e84f7262f920d190f0c85aa24b931fbb12404e7266d421dc894e4c2004157a0ad30ed58316c2cfa3be105e18e4242ff132c9855e82b4c2b86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a3d855e8e0f42bc60bdb058585a6c18b62c1d0b3e4e0f6157a28dd1eee8cf743a760b3b0f858322c3d36165b1e6e4cf7615a631dd06994f776157a0ad304d185dcc2cfa34b9052d4c7761a46170f0fae8f05457a21fbb0bdd857ec2b8e2cdd0ee44f376715a167c966ec5ad43c120a8d1c6ec2184128128dd855e82b4c15061d730b3e8596c19160b3b06998348c2e1e1f5d16aec28247829355d855e82b4c1216211d0b3e8316c14b6165b058587c2c19160b8b0b25829ac15d615eb044d82f6c3d36085b049d82cec2bc609e30f5287c74633a1d930eb98314c1a661fb30ad9887b42bee09250b224c67615a61fff104e876544a3a0d33069182c8c723a1651055a8243468ea08b70f5885734613b0c3d0af64827615a6371d06918c2b26e3b0ad30b87894741a661fb30ad9859142bee1f5d10e649476415a0ad29c8ec2b4c2f6615b30636484763d4a20ed0af182f6c2fb60b0b0f8585a6c2a76166b1a0e4b0762d06374c9a0ec2b4c133a097504f68d5b43bda17dd06998764c43da15f70ab28d7b43ea609130592859126bdb17e70fdd8e7b614ce29ed866e85cf263db1d9310f6c264c12121f5305e48205c2cf60bfa9576c20743b9215a71e76c56ec3df52ced8f70822da69db0a3d1ce48212471a928ed8b7082c642a9120ed85698a9b472da09e305ed82c2c2d36153b1ab6834ca7adb1fff0bae8a2b26adb0b9304ba877b272db0abd05698268c2d060a830699874ec3e161e9b0ef64a9b615a609b3069185ecc2b66170f1dd68ab3413c617db0f8585bac19360c6d055a8fcb2775b1ea30ed187bdc2da6099d0b6e8951457a23c15065e87eec101208670afd825042b761dc9059887a1c124e0c171e2a821846fa21f2c9c56c5a0c3bd928ad863682ad2615b0d331056c5dcc2bd93f2d84ba824325e5b0b3b06994dcb610020abd15668973413c6088d0f8682f6c3cea0b0b0f408316c116a167c9096c20047b922e950560856c24c5b17511ed84e8b61916088b1bf24c8b65cea0cbc9116c54ec16760b0b0645857ac17b6165b1816c9d3413c5202d86858222c16160c8b05ed8b732779b2e110fb08222c5d2a0c8b16e6c86942bc535cd973a822f24b9b0d0b1f668222a539b0b9305c14c73676b21f0c90e6c242478293ecd85858322c17b60b3b12664eb3612ea1f0c9566c57ac17d60b0b0645854ec3fb624cd98f48278a719b0d210f404a33616160d0b1bf2483362cfa3c710af54bd365aa23b009ba6c2a0c3bd9274d855e8223473b21f0c99a6c2af42c960aeb0af5856c4111a1ffd062682ad2629b080104468913415822199062d499362cfa09a306994a936157a088d0f8682ad42d06227105754913610020abd044687c346a820ac10b3e856c42d061d4b12c48278a671b358d04f148e3614ce0cbc9ec6c59f4134609e29ac6c2af415a60ba30ad1834cc7042167c9f46c77642cf92e8d8f62821526d1b1f5d0fda82db2751b086105964aa362d7a308d0b6948a362d7a16d3066987d4c3f060a130b7982d4a611b0c13050987d4a7e1b3c0d06994bc3616a61f529b86c5b945a1a1d79064382eec13f60c67190a4b4362ad21f6905e4832f4521b27d10afd4c4363d4a3e0c9086c28842e993e0d8485826744d021fbb0afd8a836441a0bc89906cc1543b91220d8ab4891d2781b0d230af14b03619460bfc9a06c775417aa090c9c06c2754437217470b18831ec54e92ff5860b856ec2ef6086715404afd62da60b15057985bcc140a08bd114887a1a73eb0b0b06458316c3fb615e304f18788c734926f58b8e876fa75eb171d04ef4abd6182e16170add87eec2ef617bb122a493d63cb21f229c7ac5ad471d128f58f1e8598c2e5920f58f4482fb27eeb37e505ac822e26eeb1d590f4049dd615a61dab0a9d834cc2f4608150bfc4b5d64c023575865e822f472eb08dd1a984a5d6100217c905b887dc42c892e758b338f1d418f61e31153ac33ec12e13275851e8247411793c7584338dae42ccd347585048b6a248eb0b6919ca855c250eb2a2905694c1d62ae22ca90bbd87e243c6215bb04bd8aaa2576b09670add85d9a476b23e905694f6d663720ae296dacb6a453021fbb10c0826043f822ca890dac305c2c2e15bb0fdd85dec2f763d94955ac5f2415a60ba50ec24f2d62f9216e915f84d2d6117a3685065e4e2d62f9a0862945ac2214167130b58b698305c2e2e37d4979ac9a0448122034939ac30542d513b358fdd8acd6170e1e4705c2830927a6b16d30ea387d1c2b76167b060b8799c426b1eb3046e832f25c6b1d7304f14d8d615a61dab0a9d89e52546b153b06994c8d62e463434911ac54ec786b3f0904f14b0d66f2a153a9a1ac578c529208789c1ac2c2c2c9609b0981ac78c46e91203584b8888542c6209409beac2fcc3d6527d5983485b4a77ab0ad31df282ce41a560b2b058587c2c3b56153b04d58ee541a660b6519d24bb5617b615e29b6ac26ec2f7615bb0fdd8751c57a23cd584748275259ab09ab17208578a49ab0a0905e44e3562da60b1d1a0a8250410120bc91e0a87bec6d421edd0add858f478313d558f7a830e416620a6092aacd454128139558fc48250252ab16bd0b69878142c0a0c55058a830e43d660bfd056e88aa244ab1f0b0b354f1563f4217a104824d15611d60854922ac25c42ae2163114d44c15612e215710bd087f04128137958585829aa4f2b0d331dcac5e8c72212b958ba8855c2672b0cfb17a4832f27b2b09710ab8878c4535125958569821547dca1df898cac7acc11ba173c9f4ac2a0c2cf92e95840082f6c3fb60c3b05858322c13160d0b0b6582fac3a962f149c4ac34cc512b3a910b3e4c256194209b0904acf72413613f158ffe859f25e2b1e8117088f724762b1f0d0550826c2662b1d6b102287c2c2e1632e49a8ac7824179125158b5e82a341086098c988ac5f242d9631e50ee885aa26c2b09bb0add87bec10ce321596c082f22442b09510ab84f056179238b115e84d0562da617bb142487eec2c7a20158b0b8ff966c522bd097f2cef8415c5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16bd057a8330c3d1a1ec70ee3856ec18f6092705d3877ec3fce1dc90469821242f420a430a9e87cb2745716bd157e8b9e44457089305618334a585716d30fff855cc122a0b150f7985a7c19de2afd04928fb843d7e37e50b6c87ce41a56172b1ae5c2c2c19160c5b0a9d87f6c782121cb8be485b4c3ffe1f851da582a4c3d660915058a87bcc2d3e0cef157e8dc447dc21ebf0b54834946fca16d904c48e61276971f451a7485e12669717230af18a52c2a992d4b840287ae26a97302d0af14952e2bc6094d14a5caa242fb5314b85ee833a242971fff0f56879dc2ae209710f188e6a254970ad11925c577419d1224b841e833ca78971fff0b56826b410fe384b9784879da5097084d0af14c12e2c0609450bad85a2c12d5378b8f85832ea4f171d690b7282f242d721efb0add85c1a5b173f0b1ac5cd22c13aa3e8b126a4a62e2d8608d298c5c2c542e61218b864987aca7d17268b0b694ba2e179238190fa249a2e3df615fb1b50856ec3f761df3060b8ff9269170b470fa387eec2cf615fb0f338c8527e171d6904748f0526e170abd0b5e82b4c2da61fff0ec987a944afa3eb30f7e85f0c1846163705bf827fc4d06267304cf87e4c1a66099d04858dbcc5de637f30472829bc164615e305ed82c2c18b630029bf9c787c2f9208690b72829bc164615e305ed820ec1616168b0b65833ac2d520be517394bbce55e609d49b79c2d1c4de71fbb0afd8935255e70abd0af28214c2cfa0c5b0b2d88c0c16160c8b0b2587dac17b609cb0af182c8c14de237317398787a46e73e730fdd82a1c3af216911c98855dc7b9232e50ad84f9ce2bf638689739cb2047b9225b29339c2af4198a099d04858f60c1506158304f182f6c161616cb0ed58e6cc3f760b4718d9827542bca16150b77821a43ff23e610ee8896ce7c1a15769cd9c57ec6a2a218098d9c299c11d20cbc9f59c7ffc4ba62dd319598242c12fd2ab39f1982f2265671fff13418d2cc1216157e9a59c7ffc5166090b0b174a2ce153a090b0fff820dc2da61fff0b058302c3d660c170b0b856ec3f76177b0f7d82f245c6608530b4f8f8ce101221809719c2af415a61fff0b3e8f60c18b6165b0fc988c0c16160c8b0699821fc1a561f6b05ed8272c2bc61fb30591821bc1a4a2b951089879da5ba71fff0485877fa4ba70abd0b5e82b4c3ffe31530afe833fc3bfe099d13a9859f418b60b0b05ed8578c13c61d7306998348c3cfe20d395468fd4e2fce2f538fdd8dd4e2dba238c93a9caa343bce08170add859ec13760bfb05e48772410a630e30acf4c54e153a16d30fff8ea4c3b3a0c5d052e82f5c185e157f134185cf410ce0a670add87eec137615fb05e48ee4c7b060c83129e4ee4e10020abd129e8eef4190616bf0b3e8782418b60941069282c2c12420d2b0af58970c3d013a93855e85af43ffe2163042c829642b2e082f0b1785e044d0622130ba787e4c5c261dc90afd87eec1a4a29810b5b89df42cfa0a830ac18a44e13c63d311f5e4844e7b922e8d1f5e4b84e3d520ced118182924179e33c90b7d4884e2f920abd0569833147b060a830ac182e4c13c60d3305ed820ec13660b0b0b4585b2c3b560ceb1171830942bca0c550b0a8b0642a9e08690ea787fe42d5215650f7482c9410a922e385238791c2b761fbb0f7d8838c179128e386728b06261c71f8910de4838e2da60b470b0b8a58c3d65276384008faf465ca0b250ad885ce413620cc115b2876443eb12963848a875a413a921638be482af415a61fff1e418c28c173a179d0fce821743bae097f0ae982afc7b460c8305418260c688609e30ee482f6c2e120b0b0b4d827b27b470abd0b3e8316c2cb60b0b064587aac2bd6161b056d82f6c155621ed1fe08578c103e22bd055c832e4788215b91ee0829da61471fff13418bd0c3f263ec31991820dc621a0c969991c2af43ffe3c2305e48d10c1906167d062d88c0c16160d2b0af582f6c13c6322311e187afa6447302316d4821da7847242314118883410ed24238fff87afc504708531811c2af42cfa0c5b118182c2c1a5615eb05ed8278c47870d251bf28970c71722a4c92e1c200415c2088d0f60822e243873cc30b6b4fb0e157a24c30b6b8214c2cfa0c5b05858592c79871ee11ec84b30e179221030ee44930e49aa0abd1a218320c2cfa0d2513be4bd0e157a3d83064182a0c1306253d156687eec11f62f831a2182f243b922a430404825043f12089f0f2b8b8443e192a4392aa85e843f1215b70ab4831c2688716bd0f7d82fec2b76167b04b38205c62792f838b5e826ec14f615bb0b3d8779c16ce313c9ec1c2af415a6167d062d8296c16161f0b05ed824ec13c61d73062949a0e157a1e8b12e68262c150624789e41c7ffc777a3a7d0fdd823ec168e0a670b0b8abf417921dc9133e820dc7c0630550f3b48c0e157a0ad30fc98214c1a66167d06918e8a418b521038424886f27c0726fd1901886f43ffe1f89133e85a7a64070abd056985b4c3f260d3304d987acc400630038429859f2400717c90b6987ffc18b6165b05858322c3ed609cb1ee4821a418120b690eb485aa413aa0be50ef98b2042e7a0a1e937ec7ffc4cfa097e957ec2fec69fa167b06618205c11a534fd8b5e87bec17f615bb0b3d8259c102e0bfd05618234a4efb0c5b0b2d82c2c19161f6b05ed8272c70fa15e292bec2af42a760b3b05858322c17b6165b1f4a8278a4cfb24e51f224e9f62d7a09bb053d856ec2cf61de705b38b7e411a5387d8be482b4c1a663dc90fd9821546f7b0be5043485aa2777b17e7129e8330c11a523bd8ef287fe27b7b0c170b0b856ec3f761efb0bdd82f24437b080904a04faf665ca1f38975ec574413a20862935ec26ec2b761efb126a4caf613221fb8915ec2004517a088d0ea085d043c9a2f3c945ec200415821ec1059a8bcf63e461e650fdc49cf6613a3b3d85ba877b2567b084904a04ccf616d22bd0919ec27b42fba253d13e8822f24a7b16bd0eb385f9c627b0bfd04698240c3ea52e3d85fe8d8f62b760966931ec33d41281) (ReplayFast.packedGroup 6 0x15e30b6685dd26b6f16bd0f1a832d44a2a170f175b82ff27d6f1ea513324bade67921d669b5bc343c3dc21735045b88cdc766e1fbb0f528e4dc7ba20a9b048985a2c2eb637371b728f8326e6f155904918580a766f26811f1b8248c6dc9233798f4854ec3d4a0b0b044d8e4de10da0a6d04ae8244c78613e3785338af44117a095d0bee821b411360c9b058587c2c2d3617db04f685fd42bc530378b5e82ff461ae25150f46878d418ea086d194d827b247af0b751d9e8b75e3b26233c9aebcc35c3d1925d78591829e273af0bfd05da898f263af15d90f404875e504a3ed785f082044128136d78eac82d6475af1e8105ec859f265af16bd186b8eef459af0cd30f46826343c861f0305fe4c35e5bf216bc906bc20042ac208e10f404dd5e17fa08930f594ed5e10ee16ad063b4cd5e57621fda91abc2d043d013d57975e826c25aaf08011f5e8cb942bb23c2494abc2c2c19160d2b04458596c774d36578fec82e0a4caf25cd14894e95e44aa0b2a952bc7aa410d226270b4a82e542f2a29e716c58de5a50af2e111d2c4c15e2b1e15f714ba8b0d4784137978fff87bfc2bfe08370f47828bc2abe0a3f04bf8c7a42a760b3b05858322c1a56088b0b2d8e05c143e0a091e4b4ca5e10023917055e4f25e10020abd0fff82f243df615fb05fd856ec3f76167b04dd8251c12ce08fb05a38205c774e1e771b0b87afc722f3f751bf2859f43e7208b905ec8ddd26c2f2afd0b69855c448aa17690f28827544fd61ef31d1587c52702f0c09067282f243df609fb0afd82fec2b760bbb0fdd859ec3b0e0c17042382d1c102e21cb04ea4a79e2da61fff16c587bfc2bfe08370f47828bc2abe0a3f04bf8c7a42a760b3b05858322c1a56088b0b2d8ec9c3d7e3c6706048339417921efb04fd857ec17f62afd0add82eec3f76167b0ec38305c108e0b47040b827543de63b4b054987aca78cf1fff050f8969c17921efb0afd856ec3f7608fb10a5821fc70963ba7855e8896c7d7a32e505ec822e416b2167c92d3c7ffc10120b690eb4855a4614e15710f3b8b29c13aa281b05b3859ec14f638a69653c751c2b7609bb1c53c25041242225a9853c5dec19f615bb063d8259c2e8e36269d93cf12c2ef608fb067d856ec3f760c7b04b3857ec2e8e0bc9040482da43ad23627940d827524c4f16d31683831543ad208e90b72827942ed2278b05e487bec13f615fb0efd82fec2b760bbb0fdd831ec2cf609bb0f4387c9c12ce0c170f3d87a9c11f60a670ee38205c3d661573106385af455fa0a5305fe82b0c19a61f03044185a343c42263c9063c33b43ffe1dad134387bfc2bfe08370f47828bc2abe0a3f04bf821bc3d7e1f051e2585af43ffe3047050e85db42d260bfd05298234c188617830502833bc750e15710f3b4c11e157a16bd0fff82db42eda16930f1a82ff419060a5306318234c18860a0506778c24450f237e50b3e8248c4311368786818334a4d0f1e3d0b9e4ea1e3ffe228712b887872450f099b1ae58566a590f17c9122487f442d5138878569834cc591222349043c58543c7216049783c305c7b7a15bb042487bec3b9133078ad1859d417993d078ada82ff25a0f16bd0b6987ffc6b161eff0aff820dc3d1e0a2f0aaf828fc12fe0885191d894ec41f62cfb10fd8f7ec2ca608d30fa98240c17fa36f30421827543be626bd04a08212455d93dfb8b5e8ba6c55f608d30fa98240c5ab60bfc90fdc779c102e15bb0b3d826ec17f62580957dc5af412a6361b135d82ff259f7096705b3856ec2cf61efb053d8b30a41f722bb174d8f56c4ef5377b8ec6822b24ef716bd0b6987ffc557626bb05fe8259c2ace0b670add82eec2cf6177b0f7d8781c110e09e7053d82f243b92094104f8830242ad209210bd087e24143e0c7105a985a7c124a1e770fa98244c18e60cd90bbc821bc3cb21e6504a28a6ee14d6166b058587c2c1a160b2b112d49aee1126389b0fa94aaee6c363443126a48aee72b61fff185d8294c767608d306618ffaa617724d50b69857ec68861fbb0f798d8c276771fff05298dbcc13aa0a0910f68a8ec1791253b85b482f243df615fb0add87eec182e08fb05a388b6c13a92a3b96158287a64771541040482f243df609fb0afd856ec17761fbb060b87fec11f60b4704ea87ffc45b60ce90b48823443ca21f51043f879dc10de214b0b918578c52b2202d05ed8cb9416162b650b5848b6e2da61fff0fb4855c43cee375b0f7982c5455fa0cef13b887afa6eb716d30eee87aca76b70bc51162874ea66b72e3d0f7d48d6e5a4a0abc9eadce56c5ab73d9b10cd4d56e3e160c4a92adc7eec4301395b840b859ec17f624d490adc2004157a32e50f408896c4612091f0b0f859f244b70801197287a043ab208b8922dc5f2415a60b9d042e85efc669617ae97cdc224c5a22097293cdc5af42aa608d306218289247370a9304624f66e19262e9a96cdc592c1a5608b90eac8c4443c323a5890cdce7442d793e9b9148826ea5d3716d30f5989a6e14120c171e7682f226537169b05858226a79370801055e82d643ab226409c4dcd86c5a220973164c8245c1a2e0b170add82eec3f761ee704fd8aacc7c360bc89a8dc7bcc16a5251b85698222c4b9a0c8b05d18bcb27c371dc9108182d4a6c371de7040b856ec2cf609bb0f7382fec12821dc9042487e2416a5281b8fff8f5ac4fd63feb8f5f8f12c6fd726f3047d49fae2d7a16d31cf58330c41d61ef30f2187acc6a321e8c9cf5c5af42da60bfd0561883ac3de61eb3060b8285c2c2e15bb05dd87eec3df609e70bdd886043b922b3d05a9483ae55fa08d31d3e877243fce09410430831ec3b8e1e8c9eb5c5af42da61fff05998f1ac3d7e2eab048b8345c2b760bbb04dd82f9c1282222b1b9582ff278d71fff04d68f12c3cee177b047d856ec3f7609bb04a38249c174e1ee70afd8860412821dc90f8a878c4109208610a9e87cb414c60b53129e4baae2d7a38ab05fe8330c6e56094104dd8e9f42b761e430f6387a3271570ac311158d3c43fce098d063d8771a6e57)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010f9c88c2463ad7cc18b659090416161e23176a5d3061a4a78c1059c5930660423f092b205e30615a60d2b0b9582c2c1916156b0fed8b8d42b897f418bc885c8c4a956f4185d782a142edd77418bd08ea32ae830abd05ed87f6c16160c8b06858316c2e5637e50b3e877643e717d418b958ee9aba8316d905e25b5064d362600a6a0ca3242bf575418ea589894131609a3061d8278ab28330211f8489dd292830ab70b428253aa28308011f5e8cb94612a0838af20c9bcc61916e41b220820029c8315990ecc82ce2ac830801055e8766417323634ad20c57ec55656a418b698b9d4436a380d1298832f284830abd0b658272c16160c8b05ed8596c7b19644185c18a424476978418400856c43d620d2105185c1063aa6253ca820c20042f920c81054082dc42ee21f71047885ca43eee160f0b008340410521e293ec087e4c17263d82a1c0c2c6412917d81855e82b4cd50209e3181082e8c2ee609a30b3e8316c14b60b0b0f85834ac12561d6b04f587a6c8e0208393340859843e71668193bf85fb42eea1ff50f9c5aa06157a0bdb0bed87f6c18760b0b0f858322c1316084b0ab585a6c18b61f5b0b35858ec2e560beb0acd8752c2cfa0c8304d191c04ee016f019864899946ced77018b249ec044cbe277ea380c5f943b897b0185fb9a0042bee560105d6924041a1e09750b8982e0c2c8a16650f3282bdc13b21ef70b0a82a147a6a09d4a480ce3247ded71018b698299c2c2e1eb3046e8bc62bc0330c91c64938063f7676018afd8c5baac030bad0fff85c4c3c3a1e450b22825d4132a1e650bf682e0c15ee17dd0fee8276412721ef7051882a14136235cd045b5a0065efe16611c7f8abfc1a1e097504848264c2fda0b0d0bee878d46bfe1fbb1effc329c134e3afe9affc5b4c14ce16171b1485cf263ff1efb04fd856ec17761f270f538ebfe3b5a1f6c957fcef7c7dee1e930561826ec19a624ff8add8779a71ff0c490ea98d10c181209c89fbfcde2c10e52f7f86728dc626eff088513bfc242c7d7e323f1b8f82c941a4a15f705fb892043f761617173f8aefc4d1e0d0e973fc2af415a616d30b3e8f60c18b60a5b0b2d82c2c3e160c8b05ed87a6c167609e3128e834cc13661eb30f29887b2577f0c8312ef82c2c2d360975176f8d10c5f061dc91cfc8e552437f15b90efc4fafe2ffa34be975fc232c19960acb05858322c2d160c5b0fed85fac6a9534bf919f8dc7c164a0d250afb82fdc4e7e0d0f1def89a3a4e7f3c2f0b56892046792170e919fcc8fc6e3e0b250692857dc17ee2a3f1f1f4c4fe2b760a470b124f8fe2d7a090910f682f242aa6335a951fc5984447d323f85ca8cb7a447f371f0592834942bee0bf71def8343c7fbe298917ef4ff7e1a6a2fdf8b8787d74132636d09defc5af47dee0a7b1d3e859ec2aa627c49aefcabf449a925df855e82f6c13c63a3d0b418db7c1a1d2edf8ec9877b26dbf15eb05ed87c34431e2cec996fc2af43ffe1ff3040585a542b2a31e90a9d874ec16760b0b0f858322c1a560a6b0af5828ec3ad61e9b042d8596c54be167d132f82eb42e26305710f68764c4e79265f855e85984491d2a5f8bfe8da7c7b3e0c450afb8242443da0bc90ec987bec17f61dc50add859ec17ee0967040b8ba6474563f989ecfc596416b215590afb82bdc12120993047282f24703208c49b4fc2af42cc208b90b2c8280c16b215590446857dc15ee0d0f04848264c11ca3ef718d4823126e3f0abd1dd78cdbc2d3230c90fdd85eec2bf6261f18f482cec3d4a0c8b126a8596c2cc230ef0b3e4987e3d4a281e9d0fc5af461ae3c1f1e8382632783f2515186b876d43d1a381f857a82502503f0abd05698d1bc1a1e24d50b308f0bc61de167d062d8296c2cb60b0b0f858322c1a560aeb0af582f6c12561d6b059d87ce4111a15e304f182ad41a463c211644875cc3ee61dc5041c4c3be2ffa3dd104898264c2bee0b590f228e95c1171336f864185a6448de30c90fdd85eec2bf61ea510b74c5be7dee24d490b7cd1bc1a1e2e4f0585834ac17b624d5055e85984785e3b2e9637cc35c19a5346f9f7b89a3a48df0abd0fff87fcc63d21d3b0f5287c2c3d36085b15574eebe157a1fff184785a64795e1ff318f4874ec16761ea50f858322c3d36085b0b2d859f419062aaf932788f5c1306309c9e57c2af47f9e16610f528acbc190631f71e178b93c16160d2b05ed8ecbe594a1f389597c2af42cfa0c5b0585834ac15d615eb044d8766c15b60bdb051d822e463ee3c2f0af182234723a093511c74f0be135a16ad045b85c3c705f1fe10ef082504405f33c90bdd4ff3e157a0ad30fff87a944d1e0d0f18a7859f418b60a5b0b2d82c2c3e160c8b0b25829ac11361d9b05ed87a6c10b60b3b1fa7832b42d5a24cf0efa8a9e2499f0ad30fff877b413da0b73061e4fd3e15a6355d04f18578c723a2c891e1087bdc3ae6168505428dc74116e2d59057b4c53e19063a4f05858b93e2d3609751327cb75c3bd93a4f855e834ac15d615eb044d8766c15b60bdb051d8f63c3e7208b90f418760c15c609e30b868e4742d5a238f9a478f5b27b1f0ad30fff87b84116e218f060685ab454f1218f9aae8278c2d0a1da30f7b49a3e49ca2665133b82f243f76333c9e47c2ff4176a09409a47c93d43e25248f8f9c8560c3b061dec9847c2af43d7a17fd055e85af45aee16991c078280c2e6a0c03065a822e41a1e170f05958badc3e160bfd0b358326c3c8a0c6d0afb82574154a2bd11f0c87eec14a63bbc9c07c2af4466e1ea5197b8e4dc19361f0b059585f6c11720b590401855642bee15e3057b823946dee31f786878a0947def17e10608825026def16ad04d685c3c4c5a08b6997bc2af43d4a3937064d87c2c165617db045c82d64100615590afb8578c7aee0d0f04d6822dc6dca310c9ebbc939470d12d778b3085a646d6e15f51f5b8d6dc3d4a2337153b8d9de3f7626778eb385f9c65ad2a7785338af44117a095d0bee821b4606e089b064d8badc16161f0b0b8787bac2d3617db0f11827b415c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33e5058687c34556a1e570f4c85854114a7c092690855cc1a662a09050a8e94410aa17ad0f2485fc2f8130ad33a04834cc2ae64d20ba04c2b4c3f6615b30691859142f5a0ab4b404c2af415a616830f418268c3e720d2b059585cac11560b0b0f858322c1316153b0b7587f6c3fd60d330af182c341a464ce0bef8c2af42cfa0c5b05858592c43860c9719f29e7c63d3238c93e688c43293e309b904ce99dc412aa16d513008285c3c2e0bbb063d8261c3e0e16b92c7882f6c3fb60c3b05858322c13160c5b0b958752cbf421f3910e18215c15b20c97069883012b1e30abd0af18278cae220b230f518b2242cfa0857062d8281416160ad9144859dc6157a0ad3293890dc4d6e315e304f195c44164617731c4a50dc6157a0ad30fff82f6c2fb61fdb058587c2c1916091b0fcd8316c2d7616eb0f0d82e6c2e560beb0b3e87ce43b061e830f8682c343f9a0c3d0f69823cc99c217231e28549c6ec226bb126388755c2c6e0b373e58531c6b322687130a88578c13c60b230b91941c2d0e31de30b6f85ffcd0615071b3e89dec4ae2209a5066785d7c15be7ed0bbd8c2004157a167d062d8256cd7226460b5d8c2004157a16d30fff8317414ba1e5d05eb8323c3cbe157f057f985442bc609e32b888288c164617231644859f4694a1fbf062d8296c16161f0b0695857ac12561f392ea8820e43d420b0d0f1a874f443220b4cbe58c20042f920abd056987ffcd0621701048885c4419520d370500824041852092927188578c13c6571105918b2242cfa0c5b052d8596c3cb60b0b0f858322c2d16164b0fe5834ac3ed6092b0eb582cec18d621c30f9c822e41a6608390f2c82ee43ae61f730ac2821543b8a16890b8c538c6157a1fff05ed85f6c3fb60b0b0f858322c18b616eb05cd85cac17d6167d0f9c8760c161a4ce105c68cd2c126a4ca105b282d72d0631fff2cc8980c42bfe7fd0b018dff44115e7ed0bfe8d85442bc609e3059185c8cd7a267d1840082af43ffe155f31e85af4610020abd3f688333cc7a3571116448d2942cfa0c5b052d9918416161f0b069582bac2bd6092b0f9c822e4baa209593ac8820e2fda30abd056985a64b322555105f185f8c3fc6081329a88247c91a21f39045c82564b9a27f50be68c7784e6a15cd1840085c8c2bc60bdb05858342c2d361e810b5087a842fd948d18b958322c3fb615e30b919fd462cfe16a537a8c264c3eba09092ba8cbb442f6a3588a3a8c22343c6a09930fae824246b1173518ff082502a6a31e590f32822e474ae0a44aea8c20043e7208b90aec8cee2aaa30abd30a88578c13c65e513230859f44e9a1e831d1858546157a0bdb3a70889c2bca317c9055e82b4c2bc609e30b9195e44ae221e830b41856942f4a0a29069487ce41a560b2b0b95822ac16161f0b06458262c18b609ab0b75820ac3fd66311058687ffc2c3a1719050e82ad412b232bcabc8c2004157a167d062d8256cd7230b0b04c5834ac15d615eb0f4587ce4117209590f409d6463d420b0d050e82ad28b230ca50b52827bab32308010be482b4c2ee21f71047887ca43f1e0d0122488316c14b6165b143c82c2c3e160c8b069582f6c12561d6b059d87ce42bc609e32b8882c8c10723c210eb991c0289230abd0b3e95c4417b61fdb05858322c2d36172b0f9c8560c3b0617eca788cf0842ae65040ab88c2af415a615e304f182c8c3d0609a31ccc5cc4618860993159a58c46157a167d3a708578c13c60b230be482af415a6167d04d187a0c3e720d2b0b9582c2c1916153b0475834cc2b4a1da5042a5d8462f920abd056987ffc3b3a0b9d042e824cc3bae17d7044782a3c105e095f041f825fc16fe08ff067f82ca42ba617d3307097e842cfa1f6f3a708578c13c617230f5187a0c2b4616830bdf87ce41a560b2b0b95822ac16161f0b06458262c10960cab04d585bac2db6094b0ff582ae4161a1699175b8b50410ce0c670add82eec137617070f438305c1a2e16b926708200418021541145e82b0414620941040f85ac416620a770b428a55299c30bad055a5d38610020bdb0fed82c2c19160d0b0b9587ce411720bd919dc5838610020abd062d8296c12b60b0b0f858262c1a56161b056d82f6c1a3615db0f4587ce4117215e304f187a0ccac21e8104ac9a5843e4565618400832843d421ed91c5a5a58610021ec1066087932a2c32eb735d0585862e56230910785f9861246155919985b9863dc237e5053b8342c3d161e850b4282c2c131617af0fb782f6c12b642618af18278c12463be0b630c59d4660e1f0d10648246ac8c30801062d8256c1616098b0695857ac3d161f392030c7c344b8637f8afd0c2af477c2167d04f18276466ad67a1845e91e863c7a79c0bdd0c234cb74345a106695ae865a8230c9043387eec2b7617e7060b9768611a66da1a4d08334a9b431fbb05338585c4fa965a18b91859328b4316bd0b698594c12a63756a4d0c5af42da6169306499068617fa0a530f5957a8619263bb0b750c5af43ace17e704698334c12a62ca0bd50c5b4c619232750fdd8219c2fce15bb04698334c182e165310c553286100217c904408244416220a37069b85e5c13ae1723053c87aac13560b0b0f858316c2fb62b590af155c8617b61fdb05858322c18b6172b194b52c862f920c5b0b2d82c2c19161f6b04e58bbc458914d21bc9082754aa4316d304f2823a4769179218b698751c3e8e15bb0b3d8305c3cce1eb30f6e832f2bc436621044282d3cc982161504a75988610020abd0acc876642f3208853a605c8862f920ad30f7082c342bd61deb05f587fac559a0b0b0f858322c13161d730b65855ac16d6094b0475822ac2d523dc904d882154117215e90fb2821148e017bc18b6983374197a08670633856ec17760c17068b87acc13ca0c9317cd8f742ab830a3d0b7a87fb28b8330650bdb5e706402a16d2ace0c5b2c13960b0b0645834ac1116165b2d605fb06192608dd0eb65bb063bce08170add859ec13760bfb16615eb062a821e80ad60c2af441ae4ac18f9c8fa34a583) (ReplayFast.packedGroup 6 0x39790f418776412de16e3068f85c8c2d5e08e51e8087eec2f767cd11240582e610020abd0f5e8788c1a6a56390446857ac3bd60beb0ff582c2c3e160c8b04c58342c3c56169b062d8276c3c76178b0f0d87f6c115616e30f9c94b04117223091cbc8314c1072155932ac8218c2d421ea104e682fb2ac730801321c822343f2a15eb05f582c2c19160d0b04ed8252c3fb615b104d885b8c2b222ebd0f40590e61a6a2988a21cc2af4c0b215eb1cfa82faa90730d3126ec5c0e6113a377ea81cc5634fa32167ca01cd17642da57fd98add87eec18f609bb0afd833eccfb3320d05e451f66121a0abd053a825d42b1a65590b3e54f662b761fbb04dd9b762fbb3089d126a577664692177ab6ecc57ec56814dd984dd856ec2ef61d510f385176651ea2134bcecc299ccf4159d9a8ec829bad3b316d30fd28219413a951d9854385b943aa21d78bf6cc752416926ed9840085f243be20bf119f859b6611ba0c9304765eb66100217c905448b7c295b30b35396cc59f43aea1e80b16cc2004190a7799170896364ab324959044687c34166a78d9855087a02b1b31f9518f4854ec3e760b0b04c58592c2bd61dcb0ad887c341722159113a859d6618560d2b05ed85ce42bc617230fac5cd66100217c905b885dc43ee208f10680820a43c527658aaacc24d4111965598be48788c4482205104b48314292b36a591ee485b2c13960b0b0645857ac17b6165b1aa55d966133a3ebf191f94a24445a0d2327885a966ce3209b0a52cd89646fca5858a92cdf164c4b3251b0b11880b2f8b33af12c2c571662bd60beb156682c2c19160c5b0a9d87f6c6b1958598400822343e1a08b5187454166cb126798b02cc2004157a088d0f86834d4166a6e98bbccc80b41a465b98b3ccc2af4dd1264610b3e56e6615a6088b11ad89734191609a3179650e66157a088d04868df9446b6168312e655666157a0ad30af582fac559a0b0b06458316c2a761fdb20ccc578c3c460d2313265ba663cea4e998b3a89902ed3308010be487ffc2e021f0104408784412220d11058885c44195216970acb8755c11ae0bd7041b858dc166e0a010480830a412520885368c542662ea25d18b04cc2af415a6167d0b418268c6c920b0cbb8cc348cea820d32b38cc592c12961d4b14ac82c2c1916098b062d82fac1876302cbe8cc788c12995d198698879c2da337ce90b30940642d32099d390c85fcc2d2a15950fca8c7a42a761d3b058587c2c2c961eab05d587ac4192e61e919f285a143f720857049c857e2e4331ea52e0c87b84192e6c191a3a57066bc0216d6b60cc7cc42d0a33e5042b9a064b2823886bc0cc571c3ace3a1eb40cc2d944bae0b23166a54066cfd20c970f7085b5c2d321e9d2bf483354da8157e98f5289a3acfd31f310f4c82674ddd275e90af185f6c3e1609ab26f48cf94c3d221b51300537a62ab20c78baf4c5fcc2b2a31e930f4854ec67ca0b0b0f55829e2e3d30b0b0a9d8c7a2c3d31ea52f749e7242dad5ee984f08a95addd309230f1185e5c67ca09d70ba8855c42ef60cfb0add831ec182e166713008d182f9d30abd35d487894172a0c950f4a83494164a0a57048585a64133a51690f5e975a47b220c9721b485e5c67ca08e523b48788cc6d147698af185f6c3e161e1b245485b5c40a2636993168275a86d309230aac8d0d2bad30abd0b258252c52b20b0b06458200c2c461e2b0b9585ce44eea0838a8b4c2af415a64469064b8f6442c961e4b04a58752c52b20b0b0f858322c13160c5b0a9d828ac2e560c3b0b3e8278c13461e83069985ce416461f58a234c7cc4cf5233e50b428215c50f228891df08f0d280d30abd05ed87f6c16160c8b062d82fac639967a998648bea4f7531fbb0bdd9f342d7530abd299485fcc63d2153b059d82c2c1916164b0615834ac15d615eb0b0d82f6c2cb63d910f9c822e4192e0ad90b2c87a64e152167d04ec87a0c3b061dd9042b85b8c3cae16850b0a83294915216d7058687c34183a54a90bcb85c8c99c154a984dc87d643f0a4d210f298ecd4619148a98b4e9e722e1530abd0aac8200c14060b590bcb8cf94129a0a5704eb823942d4a17512464830742d3a088d0b6b54ca6ec9216d724e48f644192e1e9937149f9842f2e33e50b8e8242ce69215e30fed8322c2e5608b905ac8295c2d4a79c8b714c2af415a66ac90485960a41a56172b316482c2c19161797062d854ec3fb6169d0b3e97e842bc609e304d18215c1a6664c93b64560a6157a1f39045c82b642d3a79c9052a85a94194a0a570f2b879642db21dd90bcb8215c2cfa0c5b058582f6c13c61ea30698824143d0e09870add82eec2ef61dbb1f6b8bcd2f39321d713328d9dc4d0149c98b258252c3a960b0b06458262c18b6172b061d8d592ed930d3106918275c2ea227d51074879c2d59333e50b428215c50f25fa0b164c2af41a56172b05858322c18b61fdb2b88859f2c9931617157a87eec10220be11584523262dba0cbd04338319c2cce1e670add82eec18f6167b0b838321c19f61f470f3c879c45a9609d4b9a4c2af42c4608030f11822e413ae0d2b0b9582c2c1916277504a58215c7b220a85064b87a642ea20d310f388242cbc930cfb3724c31ec2dba23b0bb24c2af42bea7e893f3085e5ccb120c1d2c248588c100608b9069585cac16160c8b13ba8252c10ae21c305429e7c4192d58498af18a5642fb61fdb10e187c2c19160c9719f28786c2e561e991028822e413ae0b590ba88295c11ca0aa51ed889804182e16170add87eec2ef617bb3e68855c2cb130abd38c48578c43121fdb05018c922e3130abd0ffe8200c7012088cbf44d27c43e3a7888b744c2af4cd1216830f41898c2cd130abd04f18ab343fb61f0d06458760c67615289855e8578c7e920bdb0fed82c2c19160c5b0b95859f43b061f38bc44c2af415a6090b3ef89a02413c62acd05ed85f6c3fb6083b061d82c2c3e160c8b0b458262c3f56176b062d854ec2e960a2b0b3585bac3c36172b06758752cbf421f39045c8870c10ae1d830eec87d64192e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2aff13475a95655fa3868a52aca0642da57255be2a949562d960b0b0af595152f8ab0acd222a8252c19160beb2a2aca194fa2a09dea22ac5f2415a609b10ad8946542f220b910b5482fa4fa2a09df1ef28230c161a15eb156682c2c3c5609db0a9d820e410c631e90f699c882872b17bb142487eec8f416d958f52936562d327d14bacac299cab2b1fbb0afd9f7628b2b08010be4826c42b62159105c88b592a32b17c918d089a442b617e9593328875c4cee4e958fdd9e762ed2b0801055e9b254117232e50b9087a043e821d413e4a82764ce2a5038be4ac2ae43f723444b64ac24e4f42a3979248a8d112c92b16990f5285cf410ce5f15053352256922a08b8b84ac835c3e724e15045c502563a8e0b472f8ac56ec3f7609bb0ae38fbdc4ced6715855e827643f4635810b3e5ac563ff215f91df0855641971631584ae832f2862b24e504e45f45668de09bb0bdd829ec2b761fbb0b3d8219c3bce161705b38efe2922b0801055e856c45aae3ba728a0833043d7a1f58a70ac20043a920b490b5085b043d017a15855e85c8c2ab22e650b715c85610020abd2c7285984e02a0b950bca8c7a42a760b0b0695857acd02a340d3a125a05610024e41055e5c05610020abd30f29d094133215990ecc82e643b2e08f7046785b3c3f9e092f0f97822143dc209e1055b87a648bca1e250f4a8c8d477ca090b32f2c267454ad45e5859c85cac19161fdb0af185c8c77ca310cb0f2c2004157a0ad30eea82f543faa090d0442857ac17d62acd05858322c2d36153b0fed92d942bc542e58fff87d3c3b3e74250aaf533963ffe1e8f0517828fc6fca08853bcc5639610020abd36b28775417aa1fd50ecf85f7c111a15eb058585a6c2a7631e9044282b4c7e922acd25b2c348c1a6617730eb987bb286cb0d250592820e490896d65840082af43ffe68a504cc856643b320b990ecb85ddc11ee1f4f046785b3c2f9e1fcf0517824bc3e5e087d2e3282c14e4ca0b952bd28ef54928172658b9c85cac88ca0c8b10348ef92b8cb51a5055b83214af4a44650b9c591962bd20a30a232c34ac2e5608ab05858322c131616cb04a587f6c3fd63dc90ad88578c189a088cabd2c5f243fe61f9518f4854ec3a761f3b058587c2c1316164b0af582f6c2bb61dcb0ad8826c4111a0b91062685aa42dc60bd118d08218aa34b1e990f529ba942f2a3e9118f45ba9615a608850b9c834ac2e560b0b0645854ec3fb615e304f185c8c1a46164f2b20834cc129e15730fb99788412161f1d3520920e4f9a168a58fff9d0943d1e155f04bf91c941a6a088d0af582c2c2a7631e90442990e28e4b7d2504429f894ab320b0b04469349417b6284b33125f4963fe6080b0bca9fee29a4b0abd044687c34c0b24e250bc68563416160c1b05ed8322c19c6165b14ec5f8962a7631e92acc93896111a1f0d059a9e3e2cc4b0801044294f14ef320b95059295664111a1f0d059a9e3e43d020b0b0f5099d62e84b17c9056994a143b3a0b9d0bce87e7410ba09330beb8223c151e082f04af820fc16fe0cff0b1482ca4898a17f305ca85e54998a41c529e2c2004157a64610b3e9e1e42bd61deb0ff582c2c3e16098b06858786c11561f39045c82f64d2c21e80a0e2c5984dd8a16993e625bb163dc20a770f4285a142f5e1f6f1bf285c8c1a161e8b05858262c17b6095b375c5f31613c2099d0f528a95a998b0d35174488904519a161aa262c5a64110a7f450f11834d45d1215e31bf289fc417b57f45855e9b5142cc26e611bf28342c2e161e8b1b8582c2c3e16098b05ed87a6c12b609e30b3e85a0c3dd96d45ab429a6143c4a1d95069282c94193e090b04ce9b614137270452322829dc5b6a5e45be689b916137617bb0add87eec10ce67a0a322c2004bf0a15eb0ef582fac3fd65785058587c2c1916098b0425828ac129608ab3c20826c42b220a310650921163eb21738b822c7a14150a0a770fb795e14bf0b314d044687c34126a7a84abc2c57ac3bd60beb058587c2c19160d0b0b658316c2db6094b0fed8918469416d858bd78916c2e461f910af18fd2417b60b0b3c7c5a616157a08853230859f4f0f20beb0ff58322c13161fdb04558ecbaad0b0abd363088334c0b17a85bc7c82c2c17b6334d0af15ca163df67dd8a942c2214850962858bc98d95a850b08010be49e4143ae20b710bb887dc411e21f290f4b87ddc3fee160f06478763c109e16010680820a43c521699228285984d60a17f305ca87a94e6b16b05b21c9566480d20ad30af18278c1a46222d13a68f08414b617730eb98d2e28a0b1ea5381c5e4162f920ad336fc85984d80a4c050f11834d46fca1ee1057090e641a16088b0f45856942f4a0b0b06458262c17161eab0b0d8306c12b623c523ec5b016519a15eaa602c5f24157a0ad32efc826943b4a17a50f2f85d7c15be0d291bf287b8416c2170b0f45876dc3e16098b0f4c8312c1756095b0b3e90fe42d0a096f04ec8ca2287f3099d3efcc7a9468e95df9bbcc8df92dbf3080130bc990e4887271f93bcc95664111a1f0d059a8b2e2e3f308010be482af415a61da50bd2834a43fa670f9044687c34166a78f9058582f6c2bc609e313a685a0c14b6095b0f858262c175615db0f458218c5a121e80bc7cc2004157a0d0b062d9cb62e1f30801055e87ffc2bd61deb05f587fac16161f0b06458262c3e96169b0fcd8316c14561fdb0455830f42cfa15e304f185c8c2d060a830f4187ce42e721f25069282c943eb20c010ec482fb2c2f30801055e87fcc10160b950fca982e4ff7264610b3e9e1e42bd60beb0ff582c2c1916098b06858252c11561f39045c82f643d020cc10ad894ee2f0f30801055e822343e1a0b350eba8760c4b4a1e80bfdcc2004157a0ad306999de642a760b3b05858322c2bd6165b044692b643e1953b9855e8269416ae080f066782e7c3cbe175f056f876dcc8c21e9904ce87a942cfa4eb90b428eb9412de17233a709bae677c216e2a75cceb34157a15eb05f587fac16160c8b04c58342c3fb608ab194b87ce42bde) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31a104e89ca3458f237113d4658db62c2a0c052f3682092badb164b0ea582c2c13160c5b0a9d830ec58f209e3148887a8c2a9e1615050282094df5a5e6d8eaa85d246bd14e6d85698cb942ec20d0b044587a2c16160c8b04c582e2c2c960bdb04e582cec12b63dc918f48b1e46122202d12e68553c3d467fad0b6887ac410d216512036d353472917fad8b02859541a096fad85928a38c3a9d77adb3268784416ae0cd70aeb85f5c3c6e17370f5290eb42cc2462ca1d6d7ab41a4a0b2504ab8595c9b4269acaad6c2b4c2c962959058582c8c546969ad8b5e8759c2fce3bbd186b8554c4bf20cd2af56c2af4ce5a1f951ee485b2c3d9609cb0ee58819416161f0b06458262c1a560bdb0aed8222c2cb61f3b163c883e47d7a15e304f18200c6b1a1e8321208218aa15b16d3062e829743fae168f0617830fc3efe16ff324a59cb62d324d2d2496878442b2e1d57046b858dc166e769904eb94dd42a86670ca696c29042c820cf10578876a42f1e0a4f0f5290c52925b73cd0420831043e220891064882a442f5215d7049b87cdc3d4a7a2ca316d368496a97a2daa2693134bd1a1f97062b82a14d85a0aa3056e87b9462616c2d8b5e929543f761d670bf38eef461ae0cd327e682ff43e0608830651855e43e9a16870b3d8789a9f9b16bd0b698294c148608f50f5982cb4142e0bbb06935cf36fb9a4c4d31e6c56c42d223430bee6d37343cfe6dcd8f528834a9b9b61cd05678237c3d4a409534ec92734a89a1eaea4e6c2a142ade4c4d2f46587363d4a16bd326687e6410b20c59059782f3ca89a4c4d2f468793c2b6209b10aa785a442da20a85266683014162a638ca666c7a1ce99b15bb04338d182c99b16bd0b699f4542f861fc3061185df4a69a3ef70bf0876ec1776544d262697a34160e09870537826c42dde16d105428821c3c09534da6269513414de5e8d0b779b536150a370ca6a6c2af413c615e304d18f1e28a9b0b3b0f9d8322c1316088b0ee594632a29b08e50ebc8221c190e15bb05dd826ec13f63ef73406599363d4a7d14a326c54ec3a760b3b058587c2c19160c2b0695824ac1116165b163c92252989b164b38f492722a89b6f8d18f4854ec16761f3b05858322c1316164b04458772cff1b15b128c6826c2df1b49c90ad8826c4f71a2c793f3098c42f71b165b04ad8322c131609cb0f4594632c71b16dd2a90832f47c621e78b6c6c20043e720ca1112d556362a760b3b05858322c1a56088b0b2d8b1e4774d518d840085f243b22099116b257a3613626e8d8be48c68413a2728d163c883e4f51b24491f5085aa2d51b08f9042a52a3640ca16a8b946c20042f92165b04ad8322c131609cb0f4585aa47d421e80b246c26444749448d8ad8826c43b22099115b2522361002430d055e542362d7a16d30b498324c55315f0d8fae85ad4197a098d15b48299ace1b2eb711e4880bc3f7615c72bfa52c362da60cd304698324c4751430d8eea82f542faa1fd50f0082c043f7a73f4b286c5ed43ad9450d84dd85eec14f62f830add87eec2cf61de70b0b82d9cb7415e0d8fae85ad43ad94e0d8b698582c18161eb2b306c3334d41a0c2711a489802d41b0cbd10c883332e41b080105a487524ddb208a11c1a85b2ad81b1e65042a53036114a2ab2ba06c5ad4191a1f75067a8bf444e91580da40695fd2d01b0aa51c34520362d7a1f5d0b5a82a344a2a1f7505fe876b412061d6cbbfac796410f157f58b5e826343d1a1eb504da8e07c17f94bf5a1ca8fbdae7eb63f5292a8f722c7eb4b7505c694dd413be62f505ca8230c50ca15eb0ef582fac3fd62acd058587c2c1916098b042585b2c3c56176b0b4d878ec2f160a2b04a5823ac3fb608ab0ad8826c4a8ea15e2b17ad1dd4118628650af5877ac17d61feb156682c2c3e160c8b04c58212c2d961e2b0bc5828ac2cd6094b047587f6c115615b104d89cdd42bc5477598f4854ec161615eb143252dd6ca6a1ddeb9bad69d4af69537590178fbdac6eb09df0586857ac3bd60beb0ff58ab3416161f0b06458262c109616cb0f15854ec2f160a2b0b358252c11d61fdb04558c7a42b6209b10af19bed4b4eb17c90569887c417a27ad50b5485d942b660b23053490d94d36a1f38aa3ac5f24df6a21f105d182f44f5aa16a90bb282c8ce76a436506298ba343e716fb5abda82c94dea20beeabdac5f243e7208b904fc85ee414621fc90b285ced62f9221f105d182f443b9a7ad50b5485d9416464365042a87ce4142a16c50bf65a6d610aa08b9041c82b142c8a1f58a0dac7cc4a96a1661255a907545de216cb0585857acf39209df0b0e83432956b1e8504d785c8cabaa15e30fed8322c17d60b0d05088277aa96b55d53b9a907545de209190b6582c2c1716161b05ed8578c2e460c51173a98c543c9977358be487a14135e172312a58578c2d220c6905ed85f6c16161f0b0b658786c2d5265a1057482574f7a965358be487ffce3aa69d5351a8202c63d2153b05858586c3b365a350f42826bc2e4665a104a6825a4175a0b5cad1ad1d542f6d6a358be4917543d0a09af0b91957542bc6254b05ed85f6c3fb61691042882c2c3e160c8b0b658786c17d616a932d082ba412ba2bd10fdd85eecf7aa16611f6b82c3413bd7bd5865e8af4469da16670fdd831ec2df615fb067d8772455660a710f1882922abab08c33f4a8277a8bab17b731aa9780413bd69d5860e91b5475e971d5b86a85edcedaa41d584ce9e72413be08c32f228a95aedab6cd504ef858748dab08c3390a5eb5615a608c31432857ac559a0b0b05d18a8d285ab16d305338585c63296cd58afa85b4cf1aa21b5173a8ebd46ae978d5840882f8412823af521ca5c356113a4754a86ac5f242d961ecb058587c2c2c9608cb0625826c4c8ca1d48a3aad4d54e6aa79d90fdd92d562b8e2676b9aac5984faa9535584ef98d563dc27d54a1aac557410e57d55b92a82e541a4a0b250b8f82fbcb4aa09df04618a194fe8215eb0ef582fac3fd60b0b0f858322c131616cb0f15828ac129608ab28ca90d92b4ab) (ReplayFast.packedGroup 6 0x6b438b42952f2968762030b5e85b4c3aaa1f551fa98aa34aa864d438be18208c8205554385a88f6c2ca870acf0fcf826743d4a45030b4287a142ade1eaf20a1cb50410ce0a670b33856ec3f760c7b04dd857ec19f67cd10ee482f242e1209090f04877bc430209410f3287964163e1e31045c85b643bca0a71069582cac408a0bc50b4882c2c3e161f93227e826ac7a921678abc1c7ce41172261104ec933f2b7075c8321015ae0e405e23c91a30967b43f76086706338599c2fce15bb05dd831ec2dce1ffb0573833ec3eba51bd30c185544d505618395469ea0ca37a15510538878c4128216dd067482884cc197a8396888dec47ba16a839546946f42f821dc135068d6245a2237b0ae41c7d742d7a0963305e855443f6a1dc13506879c42e9a3589336c82c0c145a162d24d08c2d42d460c5515255dc0e10020abd0656971648efa5259274c87c32960708010be482dc42ee21f7104788763c109e16010680820a43c52371ea281da76492061d473481c8a04f9a14903b4ec8751c168e7fd90ba35040e3eba0cbd063382eec144e0b5104665580e2d7a0835051a858d43afa0b4d0ba6875b42ea237b0b101df344840716dd19165f00eed3216ad04eb5b00e2d7a16d322fe8bc245cea21b50bbd87dec19f615bb05dd831ec1376097b04a38259c3ff60a27068b85d1c2dba1f3d257e878f4127a0bfd0f598279416a24efd0fa482b241012307504ea825047aaa1f14a2fedf344199209bb0bdd856ec3f76177b0bfd8219c2c2e733d0ed893bf62dba5b7d067455bf62cfa3be104ec82b8c401215b9145a52bf62da61f3d0f1e87acc16a25b7d2bbe573f612e230350ab8533f610020abd04ac855644c8144fd8f3287964117235990fdc523f615ca239ab87edc1f496f950fd85c6932f2c1fb16950bb187fe2fefb16ad294257df62c2a0c24b7bec78f42cc61f2cbbbec2eec17cd577d9a788228c1999477d865697164c6795b7d8b6e875a462514b7d8be482af441e2300506458272c11d61fdb17788752416920c893d6c85aa41a161e8b0b3482c2c1316085506958256c3e7208b904ec87be47b69567d86028fb44c4f9467d8b6a89804bbb21e70b53ed89f42b760927147a93482c4fb177b04338ca043ce15c7d8698825c42ef60cfb0add831ec178e0927060b8599c3b1a4038b83ed92f4132a091925908e3e2ff7b177b047d856ec3f7609bb04b38571c743d47bd8fca8c7a42a760b3b05858322c11960d2b04459c252fb7b2ff5331e576f62d3a35d6b6decc35cafe94dbda2de8e3d2eb7b3ed7186b99c32cb7b0b511a18516f6144e79bd9d08832f2b37b09930fa25a6f62e5a0d2d0f7a8798aa37b516104a0878c4cd7a76bd0f96878f4f78176bd85d095af616a20a70b35ec5af42da609630bc19d2f44a794abd840082af4461208b90f9c859f43d821d830b86532f62d5a58e4ba5ec2bcc3cc554bd86989ccf2c97b08010be48c0143a920b49064485b042be24a8cb05ec7d743e3a202f065e825042cce1e31359e55cf62f061e62b39ec32f48e7b1667063d833ec5e116b3d863d833ece67b0b510f3854cf6927a16bcb19ec32b43cea1f0cbe9ec200414f20cc1043c534f62ea208e50f3c554f61a3a2c60b29ec5b4c1a3a34b4bc9ec25044502157ab49ec590c13e9493d8fcc831642a9e1e4f0ba8942643ef60bbb06439d8f62dca1e78ab1ec237494a9663daa1e85b4a8c7b16d30f88822442f521fa90f9b829c4113a177b067d856ec18f60c170b338b5d2a87b322d1cba8d732887b09ad0f56832fab07b1de52ea05a0f6157a0d0b0f4582c2c13160d2b04ad822e43e720b591f465df763cca1e5904a259f763bca16d912ca8c452b7bb39791f5e5af76131a1e8d04da898f2a7bb0b0b06458316c2a761fdb20cc8278a9bbb08010b6c82ce4477a17411b205e7763e7215d9112d5a7767b926f8ca4eecc5c46e226f5d37468825283bb3ee918f49f984bf416edd9ba987eec2f767600ab6ec299c5a8166dd862d854ec6b197add8660832843d016add8b658272c3b960b0b06458262c1a560bdb04458596c3e7664dcaa6ec570c584964dd98f48278c2bc60abd10328f9947d7970dd8fdd9437614ce1617130089f52febb0a8d19e48571adebb32e50f458d3946121575d8b698242ca15a7b9d04d287e9410ca1d570bab8303c159e179f0fcf8257c3ebe08df0b6f87b7c2d321ea5204a82754e4ba32e506858222c3d160b0b06458262c17b60b3b04ad8c7a458f229110af1855bc993a685cb92ed7ab43b2a0b95242e8592c3a960b0b04c58316c18762c7918b897bb42ade685d854287aba90bb15b104d89edb42ade0a850f5791234f71a454d05858b1e417b6479da64e8578af73b4b9d0f3f85a64db994b9d8b5e85b4cf43a16fd0f7e87b0c2f8608230611858dc126e178f0baf824fc16fe17ff053f85a643d4a749d0b308cb943cc2176106858222c3d160b0b06458262c17b60b3b04ad8c7a458f22449101685bbc993a6d4d05375327680da0ad2ba4edec74f13a3ef7224edd3341375789da84e8787ce13a0b2526e65c2763b2a5eaca84ed7ab41a4a1d9504cf856c4490216910fdd8589c2dba08cca38ec550cbe197b1d8b258752c1616098b0b658316c2a760c3b1ee48c7a49b9a2c7918b885bbcbdda0a6f054282c94c23a1e1f0bf08b434a299611d869282c94133e1e1f0b0a82394a29a09d506688c8443a8d7a1d8be485af4ddda15d5041a830d4146a08d705cf820fc2a7e1f3f05ef85a643d4a23c90fdd857ec2b8e0a8d0646859842a865ead0eca82e54192a0b250bf798f342c961d4b05858262c2d960bcb061d8278c3d4659ed0596824b42da217dd0434830242d5209c90b8485fa2b3db09270693856ec17760867050b89f5283db31713db6826c2bddb4d4d2ad65bbb62d3216bd26969deb410b20c59052c8565c172e0ccf0f67820bc1a5e08af05e788f24999a1ea50fdd8311c3c8e4e6d2f5687654172a0d25059285d3c3a9e5d6d04d885b44f6da154f0b0a83014c6da1d55197c5edb62f92))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f4318f482d44f9a209bb0edd85eec10f60a7b0add82eec3f760c7b0b3d85dec2ff60c270ef38245c2c8e15470b0b85e1c16ce1e710f54821a42da216bd0b69909cc17fa0c8335b987acc3e2a0bdd0674833241812174905c289e6ad6e708010be482af415a61fff0ab9824541a66169f0b6c87ce41a560b2b0b9582c2c3e160c8b0b65832ac3b560c5b18f285e2c13561d5b047585aa4d62a167d059182d9476023cb5052882b04630a0d130b01509ce2d7a16d30f3e991cc3d661ef3054e8be0ac8e70bdd2bbe511ce3c861f2cbc39c7894a7660c550f2a85b4c3ffe7cd104dd85eec164a0d250add87eec143e169f0bfd8585c122a1eb305a883024629553b38fff926cc2f620b25050f9f344137617bb0add87eec3a8e16172706898a2d3670d3124d9c2a64f9a209bb0add85dece6797eb38b3e834ccdd67097514e653ace2ef60cfb0add831ec182e17472d59d383413a96ab38be487ffc2bca16150b4f967045de270b3044485aa43aca08550fb5823ac16160c8b068585cacbaa170b399c2875244ff25d50a059c5b4c2ea21e710bbd87dec19f615bb05dd831ec182e1ffb04838321c144e0d170ba39c4cc18aa0955058a87acc17ba0aa304b9833a4aefa177906108751419b17133a706944ce2dca09d4b099c7a64d7a647d33be99f00cfefa0bdf0f3f82f3c2cbe0a7f0fdf8575c94674c330faa83354b86621b5044e998f2b8677cd10b649b912986778330b6a910cc133a5e40a219c2274bc897833b0199ff4ab06735750b695a0ce182e15bb0433940ce19ba0cbcb019df344113a4394bfe9c242cdfa55fd38b2499792dfa71f1d3ede53f4e11f63d94bbe9c775c2f7e16ad3a1251f4e2d2e0a8f3fbe87c3ad7a70b8d2c4987894d5a60a410b20833c415e216f10ed482ea42f1e0a4f0b69834942fee090b04ce827243df615fb05fd856ec3f76167b05238305c57a2081713cd82b747fd23442b569d034c2eae0acf0fcf9534c12167cd104dd856ec10ce099d16a05534e12160b250692877bc163e099d12409c34e3f7656dca869c32b4b8b27352a069c5af4baa616fd0f7e824dcc6a6090b0592834943c3e099f04ce8bd4c49017353b391859d43e196353848582674893a7cd0aea9dd54c1216099d10695d54e121616d33b298317414ba1fd70617830fc3e7a08670add826ecf9a20b2506928267450517653859283494a4a67993044e88f243f7615fb322989352a4a708410b2b826743eba090904c98bb442f6a3708aa29c7554aa8564538ef087f842d7a16d304b19ce4c16fa0cfd0ea785d3c133a23c90fdd87d9c2fce16c306698234c15261e530f599d334182d739384a0826ec2f76202f0add87eec199217fb04338585c8bfa0871277e5e64e133a65bcacc9c768c59123be1267e8316c16160d2b0f5585ce419f233a4a749cdcdc2cf97693845d821caad273749053859a4e2b421da10b125ea4e3aa655c138205aa4e2f423f30a549c78442d2e15970eab8235c17ae1637059b8242c89261d5504ce9550a89276c0310179880ab1276f130f0885a5c2b2e1d57046b82f5c2c6e0b3736715bc4eaa266813067882bc43b520ba90bc78293ce6256b138b7b85d44ba25731384ce943743f7615fb3e89c7a9413915d1386989b44ecc261e70a689c2724e1ba15faaa89c210418821f11044882a442f521fa9049b87cdc8cfa4c130faa87a143e3a4e13a86e87eec2fce7212b309c5dec19f615bb063d8305c2cce27d4b909d084c17760c6716a05084e144e0ae73d4187d7411994c138f3885dec19f615bb063d8305c2cce4f62b409c22149fc548138add82eec124e0967051385cb4119a0a63160653f8e2da672e3062e829743cba0c2f061f87dfc2e661f33337187cf487c708670633856ec177609bb049385b9c144e0ae734f19f344aec569e38b5e8258c2d0a1e85377185d34119a17030b515bb8e12c6155105d89a6f4128166e38b6a96b8caec66ae2ad71d2b8cd5c7089d059e52b8ed2060866b971ddd8c134a0ccf05cf85d7c15be6ce3ac719238a99c716bd0b1e8594c3fda08d30421894f2b1c77cd1044e880ba91c77f630b6a875543eaa089d2aa15fd8e8e7a4b63130093d8e113a27d4bbb1c242cc6c5576384338599c2b760c7b04dd833ecb9f94b63860b856ec2ef62f08b1b1d158c105e095f041f82dfc19fe089d10179c28cc4054563a05185984113a4fa30ffb82b3c3f3e08df0f6f9fe8c16c237e5068585c2c11161e8b058587c2c1916098b06958556c17b60c4b05d582cec12b631e90f529140c2d0a1e850ab787abc61220c0d203185ff46e6e09131de85018eadfa0abcbfd1c32b4b8b277a3055e53e8ecb7a67a2bbd1cdf9494b25ba2b3d1c5af42da64d4329d156e8e3d1625cd25d1c262c2b462478a9d1c2af42d7a096330519e28c195e0b7d067e88f243f761f670bf38df942d860d0b0b8587a2c16161f0b04c58556c11b6095b1a3087a942cce0cd30469831ec12261d93067d8bc24d6861e850aa78793c612217f506068dcdc2cfa3be116485e28e914642030faa8834a914742033851c75543eaa5542b051c7ddc960540a3bb9187ddc3fee160f04ce92c0aee47164932a19cc8ace470abd0fd18c2446e5a5859144a8c7a2e647089d224e996f42d7a096325a187e6418b20b2f065785e0416fa0cfd2cf688f2468c21ea50fdd8219c18ce16670f338f5a42d8e1f670bf3856ec17760c7b0b3d85b0c182e0c87067d87d1c19a608d304898764cd686154f37a18c7a4a7861e850f2795e0c2da60b2b0f85859ac13264b0d3d508324c3a9e09f50f59879943cb209450579827c43e5a1fb105e454f0e2da668c3069582cac2e560b0b0f858322c19561dab0ab58316c1356082b04759c70e838609d50f798862a838717c9056985b4c3ffe16650b3987acc2ae61e3d05798594c3ca60d3304fa85d3c3e5a16d90ef285b44178a085518f29ac5413121719063482c8c2cf168c38f9c822e44c2209d9267e8f26c3c9e4d3d0ea75bd0e2a760b3b05858322c1a5615eb0b2d92af441e1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x346111e48219c3f7615bb06238791c182e31f8b89dc7cc49c36679b0f2087ddc199e082f0697822bc2f0215cf351d87894b4770a1137d65a8ee110a164905089f7e410021d550faa85a143d0a154f0f279696cc7b6169518f4854ec3a760b3b0b9d8fba416161f0b064585a2c1a560a6b05d58222c10d6165b0b559216c2db228b539edc2564719a6b14b1edc2004157a7a5b0f2c8799492b64261326d9fb6c16161d8b069587aac516a08b90f6c82764b9b615e0bf6dc2004157a0d0b0fd58aad4d9b6166b0f3587c2c19160b2b0ad58a2d411721ed904ec87a04b9b7688b0b3e5b36e188a09f105e488414782964db855e877942db228b5069582cac2e560b0b0f858322c10961dab0fad854ec2d7609ab0ead823ac3e3608553aad87e8c15c623bd0efc8248c7a921ecd0b3e85e4c19e5755b8fff856b4f31617232c8d82b8c1a263be0a4adc316c3cb6095b058585a2c13160d2b0535831ac3d1628b5045c85b6490b57a5b96728753ab4b70bdb0bed87f6c16161f0b06458342c3f560c5b0b3585cac4af2485b0ef285b64516a09590f2c8831290b708010ba78aad4ef361e590f328a2d4188a1ed911ab5de6e65f21d4eabcdc34c4acf9679b8b5e9566c106a0c3535cdc577c97370a11054689da42b8e1dc70faa87eec18f62bd10efd8b912ab371ea53e0d5966e95820abca2cdc5af411ea39d6accdc7ce4117215d90eec8f26aa33716bd2ede8c35c11ea0cf51e47826329d37095322865da6e1a56088b334dc596c4af1469b86858222c3d163a8505858322c131608950ff282be43d5609cb059d8256c7b89549b85ed87f6c16160c8b062d85cac4af1489b8400834843e42082cb04ddf984c2a1409b840087d043a821d4cb78dc5eec3f7679c1058a8db52ce370b1b358d87c6af6370bdb0fed9ac6e16160c8b06858316c2e56431b906b895e2fa370abd056985c8c1a461e23065c834cc2cfa09d91dca5646e15a61723057185e8c77c20d331b9b8556416ca1f8d0b3c5386e3ffe15f53ff58778c2e6e0c4f045785b7c3e7e0aff0bff857fc3d324a32be0dd7914bc815c1b9ed888f242aa2255aba0dc5ab4aab1541b848a9ef02c83708010b658272c16160c8b0695857ac111625c3319e87a02ffd70abd056987ffc92d61ec30ae18770c178616330f19828dc3c6e158f05c7834bc3ebe153f0bbf82ffc137a0bbd0f7f87a64110a6eeb1042987aad3d70cd513008305c2b767284b0f5c242c3d4a099d2f75d7914bfa56eebb7b585fcc2d2a0b95347594bac133a6ceb0b56831fce5d75453224954bae194a1e9f0b6c87ce46e0a1df8b675c5b8c17b61fdb05858322c5e0a172b05f58970ad1d716610f52826746fca30910b5697f4ca8a60c7eb7b5ccb2417b617db0fed82c2c3e160c8b0685826ac2e5637e52ab5831bc3d0a090b04ce87a94ead54d6b92e1883c2ead75e451f06555aef2d620f1064a8bc12f2d709593e9e87a541171496b8fff984cc13fe1dff041b830dc3d1e098f0b178557c3abe163f04bf855fc110a588b056a85b542caa1d550faa85a143d0a4f0b0677821bc171a6acb316585984f9a21de12869826ec3b7617bb053d856ec17761fbb0b3d8779c122e0b070b2387c5c2c2e0b670be482af415a65bcb36558fba4153a6151395587ce41a56172b05858322c10960c5b0fad85aec11d63be10b3e82b8c19060b2317c1834cc6c6a1d93040a8f82419e66e4104f482152e5570abd04ec87b642cfa4cfd1cc48316ad9570abd056985b4c3ffe0c950f4a83494164a169f050f9c4aca65609d90b3e8316c2cb60b0b064582f6c16760ae3051182c8c1a6615730f59827744cb1532bbfe585ce412b24c2b05ed82c2c3eb62f053c7c8320c170616390ec98589411922f82b895c5b4c3d4617a30ed18ef8459125993052d8596c13661f0b064587acc3d36093b04e58794c17e60c530bee821a42aea20f51330530ae157a0ad305718278c164658cb05d585eac3e160c8b052d874ec19b67eb2bfe5c2af41a56172b05858322c3b560c5b0fad87f6ce9955bcb8b5e87ffc2ffa09230aac82ff4eb960b25050f82a741326219abae5c2b4c7dd208b930b082a7416560c8b10cd87c2c3f1615ab0bcd87f6c157609130ead82b8c2c0617a3045a85cd45e9a0d32b565c2e5463d20b3b1d169bd0ac5971fff24659f32e1a4a0b250b4f9a32c143d74cb9df0859f415c61df937598f522b1971d6310df5a32e153a764aa465c2b4ce29637e505b08342c2e16088b0f458fb8416161f0b06458262c195a0c0d069587aac2ab60bdb062582eac1676095b20318248c2ab2373705718a2d42f460cf9069982ecc10f1714b9f749434c3ffe0a9d3a258287c9496169f3b25c24247c7e099310f682f242f6a1d5318ff5292e3bca16d90f9c881141a560b0b0fd58561463da15c4ba25c20042f921fff0f328796411720d2b059585cac16161f0b06458212c3f560c5b0fad85e2c1356166b047587f6cad16169f0ef285b6410aa798b05918ec0415c60c691df082944116a0d1304608c12af31708010be482af415a6363511da834cc3dd20c310b7c82a8415c662851e3c55a2e2d7a0cc5155a94d44188a091304f882f243df60bfb0add859ec12ce081710cd87d4c19a60bfd0ea99e22e1a0631feac45d242ce115688b8ea08cc0291170a0919255c22e9a161ea53b8582a64d2164e0d25b193c2e3ffe650abb85c7ffc3e4a47bd04f0943f410fe0899178493acce1fa1fff0677834c4d56640b304375342e2aaa0b550baa9642aca17087f265e85ab499c9590b8b249a42e153a2a56a485c7ffc2cc250fd043f9a6cc19de787324f982a64f9a209bb0edd85eec10f60a7b0add82eec3f760c7b0b3d85dec3a8e0c270b538339c3bce1f170b0b82a9c16ce4e0d0f5285b4c13aa6bf3054e9bfcc2ca609e50f595bfce2d7a1dad24d08866c17fa17b50eb682da43ed96bf3854e92fce2d7a16d317c18234c3ea61e7d0b3987acc51620b510b72823a43ce237b1051682332d3e70bc10462527ce2bca0c55052a8795412aa) (ReplayFast.packedGroup 6 0xc15041e85fa2b12f1ea5126a5a25ea42e1f950eca8f7242d9609cb05858322c1a560bdb04458596c65924a170f529f45c11721f391cbc99aec774e1659368b5f45e887a0bdf3e8a5b45e2d7a16d3270b830d4146a17ef0eb7967b468c208670add8305c181248fd3f0bc7acc3c7a166304965385e68de089f1a30930348c2f0c6705dd87fec15ce5ea6a50bc7a94774e46e6a90bc7a94842d62179f7b96032842f16bd26f3820d4146a1dfd0a9f876043afa0bdf1a308319c17761ffb39f39005cc02f15691a185005e15a608690b6e92e9c2b5e08d91fb4826cc91fa17ef2ac68c7a4aace0d32b9f3c2c942fde0c090b6e92e9c11b248fd1fb45379e2d7a63a70fcc8216418b20a5906978573c179e346126668219c18ce15bb05dd8305c3ff60c872d7399b9e164a46e78ea783024a74d5ae7a5339699c63d272e7abb385d3c2f920ad30b69821a4181215690eb48753cd07a79dd335d85cac2d520c8b05f2823ac590208550699879942ae61e4f3ab387acaaecf0ad30b69830243a9e08690ab4875a4c2ce0c250f2987acc13660d332ab38793ceacf0aa305bc5559e2f921e650f2c822e440ca172b0b548322c182a3454b0b3c57942caa763d0f27879943cb20855045c8932411d546678bc48785410495a67aac69a99e18121d4ea533c27242e125c6718f495634a74e1d4eae33c5b4ce74e174f20338753c6bd248fd0eaa831543d665d3b0aa7877942db23984a033da0f4f3ba66bb0b958322c11d617c9043492e9c2d521e4f05f29b032974f0ad125e35ce9e18922748a9d3c33946bd163a7bed397804137d7da7be8a832fcb3da346104338319c2b760bbb060b87fec190e0ae7068b89354bd4e089f069292a9abd4f56a70ae085f04b78e7726ab53c25043f1209c9060482e14a8365b7aa553c5e14113e602718f49c29c1a16683d058587fbc1a5608b90f9c859642bb21dd9267e91f1c3b5d70a7a393827242b4216110ae085f04ce4e09b93b93dea0c2dba6a0cb393d2f1c3b5d4727840085b4c3b82094104908268417421e812313876bca24e0b6f37be82a143d660add055187b945f362659066c855a42ef151278b6c87ce41a56172b05858322c19561dab0475832e4cfb94627856985b4c13725d5104c882564f5060b2b0b9587c2c191609ab04758ec041a6615730bf287acc10aa0add0b32879944cb21feeb013c54ec16760b0b0645834ac11164ababbe3c2b4c3cca1e5929e351f1e11ca7bc7860482d12b78f15c10ee092f1e2dba16e5067454f1e10aa33a51b3250f1e157a0ad305f185f8c3fc608130419830cc14661f8f045787cfc2b7a17bd04e982f4c3aee0c852da3878943b2a0b9529bd9ed1c164a091f31bd820048e8e446526bd9631cb28e0c8b0b1582fac111a1f0d059a87a043eb21ea10b9c5631e1a16170b044582c2c3e160c8b0b25857ac17b615db04e5856c413624347044651d1edea2167ebda3c5984e68d5b47b1a3859843d4a73478f7089a3c3b7d63478f529291a868f17c928ca82e44189a16a90b7182f4410c565478400856c4ad7609b0aca3c20041496094b04e587b6c3bb61fdb0ad8826c447c2459528c687c8c2dc62ebd043187a0450ae62baa523db41c123e648722239e7643d5a09ad0fdd859fc3b7e15fb29ba8e1a2888f7b870fca8f7242d961ecb04e582c2c3e160c8b0695857ac17b615db04f198decc8364d6b04315ee1eb30e4387045590fec1316167f0ff591d42870f0801045c87ce4cb0e094b064582fac80c165878400856c4f5ba09b0acc3c76fce30e43fb2bae5c61e100208b90f9c85964b50e1e81065085a843d4209b10b2582c2c2d361decad43c25642cde08e504c982424118a1f870423856ec177609bb04fd8fbdc17916487840085f241a16170b044582c2c3e160c8b0b25830ac1a56092b0eb58272c11721f391ee494dec2b6209b10660832843eb229a53246820e42bd20be90ee25b41e10021f8529a89601c1a16170b044582c2c3e160c8b05c58592c16960d2b0535857ac17b615db04e5822e43e723dc90eac94dec2b6209b106509f01c2c8a540731bd5f01e2b2a096504f18b66c13f20862aa03c5f2414d217f13a0d85942b00f17c929bd9b7ec2b2a1f9531bd98fec1a560b2b0b9582c2c3e160c8b0b358252c148a16450ad8826c43ab20a6915b258feebbf6225aa1fdc34aca176172aaefdd63ec10016dfbad7d826547b920d190b6582c2c2c960b4b0695829ac11360adb05ed822e4db1a16450af1875642d6217f10f9182934189a1facad7dd8decc8c254fb10ad82cac2e5644650f858322c2db61fdb0f918578aa9f708010600943ec88ca58fb8f9c9b6343d422a7104d8543ee10021e81174a8278c2bc61f23056d85b6c16161f0b04ed8792c7aad5b7b84a0886043f121da1041254dee135a637bbe8a876fa86f71f9306995f5ee2e4a720d286a9fb629af74f3b14345d5ee1a161e8b05858262c2bd60bdb04ad8d52a92f70ad33bcc999ec1616164b05ed916542bc61dcb3e608348c73e1667b8b65854ecd1757a7b8f4589734c4b24ba2a53dd3a6c74f9727b9ee485b2c13961dcb05858322c13160bdb0b2d87cec6719647bb36e8278a88f7085f21728297ab0f708e504ea858542f0a0b090fa2581ee3ace17e716375feee157a167d3c7c8760c712177bb855e82a0c2b06335704f15eeeeefa60abeadddc81142b896bbb8ee09a7ca97770a73252a5ceee168e0a6715e8822f42da679c10ef98f3529b7708010be4826b492b22771338c8bafc6e7215b10fe48fa8414d277031476822843d020a311aad85c2aad770ac13c6c59aee2d9609cb05858322c1a564abb8b2d9966ae5773dc922ca54aee9d2a15c6b15dc5f242d521e911f5082ac4155a0a30ba5dc20042f9216a10f4083304c8ca0ab0b45dc2b4c8b2a771914ac542ee16160c8b0b658252c8b295f3b8f4982a4c83414f3b85ed830ec1616098b0ea591232f6770aad0be88c5c413614b3b8b5e820d4186a0a8d0aef50cee131a459b0f46574ee2cc60a04b69dc7ab4179e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bb0add87bec3b920bc904049ccbaeb5f79af0ee482f24835e21bcbcd7c7bec3bf615bb063d8259c3b8e30d7219d506be2da608610bd082e24ee820d2d04f9854f2cd5f74af2357c5af413760a7b1d3e856ec2cf61ec705b38c35c131a1e8d0f5a8790c17f974af926a952be3df61dfb0add831ec12ce1dc736de522be8e5e09410aa88202414e20bc90f7d877ec2b760c7b04b38771c56e1472f8bd095af2f65f1e3105d8825043c12324ab997c93542d7a16d304b187bec3bf615bb063d826ec178e09270b738771c12821d8d0bd0833d4ee820d2d0f46827ccae795e2fa70d879dadc5f470f3bcc8b842ec5f0a091525558bea93646ceb317c2af415a609b9304d9f984d6e25270b917ca1e484c1522f9a2291c3cde81422fb7e782af2f85f69eb2a17570be3f4609e305ed94b3c3fb5542f8f5289bccf3b1442f8b919826c2bc5582f840082af43d061d8305ec89734559a0b0d0f6087a02df9f0d0b12e68d29416161e83144851f3e157a0d2b0b9582c2c19160c5b0fed8cb242cf943cfbbcc9f73e65ca470eaee7c242ccb9d6dcf84728b8c4d35975cf845c92b3c3e7165cfbcec9b9143f7615c70eb39466a939f750f05695c73e17b6165b0f9d91e72839f17c90569822543fca08150b5490d541a6566cf99729caea8d9f15e318108788c1a463886a567c20046dae0abca967c2c2c19161dab062d85cac8e9d6ccf8400895e43f467d1b244d9026c3d0178cf8f2c8799416726a8d1a1a5c33e1a56172b05858322c19561dab062d854ec3fb67d1b17f259d3e108a1584a3a7d3774cb357b4f9f5e9961c11716b4f848585af4e276164921e39f15ce49e460f042c831643eee0ccf0417834bc2d6e0c8530a79d55c179e4ccd27365853e8e1e0bcf26669293c4ee27e0f338c92564eaf6154f0b6891adcd71e7faca527d5d742b9d724f8b5e820d4186a0a350b0782e7c107e153f0fdb83214db1e0bdf2cf688f2468c21fbb06338571c17760a2729c793e3caeba15dea7c7df83cce3249593abd85b448d6e0b2d35c7cf7243d462acd2e5b54e3e2cc24b3b1de68288c2dba0b4cb6c7d8b648e1e15df0b3094aec1519458fbd3d82af2f31f748f377b9c9ec10020abd3d9d826c42ba20bd139469f23c16160bdb04f18d6342b461d3b0f9d859f43e16098b312c8312c3b96670ebe47c20041a16084b0b6599c3ae91f0801040587e5463d2251b3d9d854ec3a761f3b058587c2c1316164b06258772c136215d105e899c3ec5761e80a387dde64ba1e1f9518f4854ec3e760b0b04c58592c3b964594ae87c2b4c92f63dc93a87c5b2c3b967cc105858262c17b61f3b1f865243e3b2a0d253a7b5443e172a1f95305b9f83e3f2a31e90a9d82cec16160c8b04459b3da8c1f0abd044295b5c2cc25dd729fb876dc116e0a77303b821dca1fa0c77101788f243f7615fb05c38791c2fce7bf705ca8c7a4c8c2153b0585834ac2bd608b912e1822343e1a0a033fdd5efdea0b21e250692856dc8c2e3460a9fbd51dc3c4a1d9505ca9f5dc8dee0d253cfb917dccc9a0abea2fbd25ecb3ed79f7be8a8217ab3ef7d15065f880bc47921fbb0afd82e1c3c8e17e7270b5bbde2c961d4b05858262c1876647aa37bc57d4a1fa757b069282c9485ee7bbb37a88207a85ef74f7052f9bd442bdd6cf78b25857acb96d74f7840082af483da4959338c972dc2bd61deb05f587fac559a0b0b0f858322c13161e2b062d828ac3fb608ab0af198ddc3d7a08030b9c8328410716377855e8b9944ec57d77840085f2416e217710fb8823c43e5208a90b008340410521e291f5f82c94fa2a0d0f287e99c642b625c77058582e2c15d615eb044d8766c17b60a3b0b28822342bc60b230f898f5b2b8ef0abd062d859f419062e4eaa3bc5f24b0ee1f29045492c0ab0ef17c9265b858a480ee0abf303bdb9147ded4077bbe9943f4c8c2202f11e487eec2bf60b870f2385f9c3d4a45b70fca9d35cc5ae0b0b068590e1c2e5608ab06458262c12961feb2e5b516decb12757b29448d18418ce0bbb0ffd82b9cbd4e0c9f32cd95d04115609e304c587fac4e9946b78b658272c3b960b0b06458262c2bd60bdb0b2d87cec47715cb784469951c3e194cb7a69b87fcc10161f952c5b99934c16d58b785699313493ba0d332a2691932c16f08010be4828a488f6085f05c699184e9ae62d705858342c870e50d70b95822ac1916098b04a587fac2b620ac10446534de2f920abd056987a94fa2a7c370ed282e9488f6085f101788f24c8c265890fdd859f42bf60b870f2385f9cef763461063382eec3ff60ae72f538347c3bb25bbabe1bd4164d5ba675724ee8f72416de1daf24bd82a14197e6f1b39dd8d184b3da1fbb04338319c3af615fb068382e1c188e1e470bf3856ec17764e17060b87fec190e0ae7068b83314954d5dd7855e82b4c2b861dc30b19878cc2b1e09772aab85b8c137e0bdb061d94dd41616098b063f8342c2d961d4b395d55b5e3d4a5e40b36bc7dac11d60b0b06458342c18b6172b1972895e2c5af0b8b0b25834ac2bd615b112e185942e9af3425286b8342c16160d2b0af5822e43e1a15593fdd5435e100243870f4085cac11560c8b04c58252c3fd63b14b3abd6d5c65ca6add34ee56d5e1a16088b0f45880b416160c8b04c582f6c1676095b264e5355e92f67557bbcc8cb92aaaf0abd05698570c3b86158f04bb85b8c17b61fdb061d8ba5416160c8b04c587d842d960beb0ea5884b411197a5792b887b84d5ba3dc9282c93134a89a464d18f45f15ef3b21fbb0bdd875ec2bf60d0705c38311c3c8e15c706538269c3ace17e704429065c3f6e16b730cb8ed5cb3da34610433856ec16f60c170b8b9625c3d4a1f5d35d0828242d7a16d33e8995d442b4249a10649894f43d6608430f1e8d24451621fe918c55865e7dee57e8a0cbc7ab4135a5c972b4b87ddc105e5496ab4bdca5cd52e5497041f8fbdc157d6a978b078fbdc1a1d7297a59d9f25ca92e57e906875f25eafd20abeae4bc333c173e085f310b8297aa92f68970b309625a892f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8270ec6b720411a617830421822b3b90316bd0521b2003d90316d35580856ec2d4e17670ef3adc05a102169378008f7fc3ea61dad0fdd82bcc114e1fc7059382eec3b1a0ac704fa822b3a10316bd0b698258c17fa16c30ab38759c11a60bbb0fdd82bcc158e0d270fe3827d46ef5b7018b5e8294c18c608d305f98210c3e2e089705dd831ec2f8e17271bbd6ac06198e0bc7049387c9c12ce17170ec6876b42d7a16d34c0082ff413ea1693045687db415e61ea73bbe87d4bea03d5011b509f44baa0316d30f0482425f0021da105d0826853c021715050c8301c140e16070add82eec18f608670ef385f1c2e4e173d0ec6825b4115a0af30fa9678062da642d50fdd82e1c3c8e15e70bf382e148cceba010649825b43d6632910b9e6e80643362f0ced00c78f524019a018ad082923d40316bd0b7d85f9c7bfe253d05249cc4411a592018b69828249a827d130ad0be0042f82b801064987acc182e16170add87eec2d4e0ca70ed69cbfbc8030cdd050485cf4521a09c8fc00de4f42c21b8018be08a3247bfd98018b5e8318c17e6c8018f21822b3100338c93e687c0062d7a16931b4387db3200316bd0f618763c125e175f05bf85ffc12fa177d048587a9419da62ff053f94bfcb3fe15773e68826ec10f615bb063d87bec118e16a7043385d9c3bce0aa70ed69dbfab3ff6e2f15ac8316c2cb6095b05858322c1316164b04e587a2cf9fd76ff84b187f842d8608753d7fc334ce5fe7d1304b6832f2e5ff1749250f54bfeeb2a5032b17fc2e343eba58febe7fcb844e5755cffb099855dad9ff613305db533fe2d7a16d30be18208c71ea55950b13563feb2fe1543287f8230cb07d50ffafbf87c44152208c3293f57dfe9efe08c337ef53dfe2d7a737f041a830d43f3e0c3f25bf8230c2bbd4b7f968c83232e6ff08c326bf9f5fca15a16bebebfdf8fc18be1ea528b0535fe13321f770ae797c341422575d0b5b565fed63e15a92adf8210418821f11044883244152217a90f4b8765c16ae0cd70beb878dc126e17370f9b909fca4ff1ed70b5a880c284ff7fbf054b832f457a20c670b3387eec17760c7b0bf387a94144e0ae7067d823343ce21e853d415fefe2d7a2571062b8b504b3da2bd104338319c3f7615bb05dd8759c3d0e0a27046685d342e060bfd053182cb412867facaadfc5b4ce47e09a50fd28219414ca1ff7046782b3c2f3e1f9f04af87d7c11be16df0f6f9f8fc18be16bd065e8219c18ce0a670f33856ec17761fbb0b3d826ec3d0e1f2704b387a9c2bf61f470ed690c7c128209213d9f9247c13421da105db895c42ade7fad06028298c3eaa2ca1318f5ecfeaa7e0bb70f5298c7c13aa09930b4287a143bde0b250ab787abc6f524142aa9fc5af44ae2156f059887a94c63e1dc90b4987e8417fa0a633fd65f8fe197a086706338299c2b760bbb0fdd826ec3e4e09670f538571cc42d723f8b5e91f7cdfbe583f201f820d4186a160f0b678577cfeba0a112bae87edab07f16bd0b698304c2c260bbf3ff797832807f6c9f0ae78282474916fdf8b5e85b4c2f86082326de856fa8fbf16bd0b69857d495be0afd0b7e87bf43d861fc304118308c3b1e092f0baf824fc16fe17ff288f895c42dde2d41224e8219c18ce15bb05dd87a1c124e1f270f53876b4863e094105989feb418c20b2ca56fd0b7c133216cf0f979b27a85bf0abd2baf85754141e1ecf0ecf85f7c3c7e0b3f0b9f876f481be17b70f528b574c1bf166124465037e4792491f0fdd99cf42bf61f55126a55d7ec53e6b5f39af822bc3e7e6c9eb5afc34bc2a7e6c9eb9afd117c3d4a795f0fdb88f24197a1fbb06338269c17760a2705739580af2bf16bd0b698258cd93e178105be833f42d6e23c9065e87eec10ce16fb0afd85b1c3ece17e70b61856ec13ea0cd304698249c182e0c93258687acc15e61e530f96824c4833d445fa02f87a94a0be6c9f0fbb820bcbf3d505f8b07820fcbf3d405f866782e7cd93d5f9f8b5e85b4c12c625710f7097a7cd93e178105be833f42a9e59ed34198af443f760c470b6387d9c2fce09f5337385b0c989a6add06698f724192609b10f5985b44def9419f85248282413915e9f8b5e85b4c186a0a350efe875f43ade59ed34198db4419267e16b94fd163c5c22798eb14fc7a94551a70d30bf35727ec2660b76b64fd67b4d066449d15e88badc3f7615fb06538269c3b5a431f04a085af42da61ea535d098c7cfbb2090306498268417420bfd1a4887acad63f17c90554828dc1a6e7698b18fd94347ba1431f8f048da32fa3f1ee506498eec4122e0b170add87eec3e4e09a71ee8876b4ca19491fbe688fa6c1979511f8b5e85b4c2f8608232081855dadc3f681f05bb5387e2da209a104d88584452b215c10be08288cd4194a1f866e82db2e43f533d0ba89526c2af20a230af15707eb6ae401eb60fc54ec1676602705858322ced361e6ebc0fc299c2c2e653cb40fc5af42da60c13050997fbac03f41ef15465007e6fca662ebff7de6f43d4d5fef8f529a7bc2daa75ef29f782f24e7de7bef84dd856ec2ef615690ab85cfbe6fd63054a9f7c7bec2bf615bb0fdd823ec2ae26a931cd45d7be3b921efb0afd856ec3f7609bb27e95a7be83de1f52a4f7c5dec60aa08090b429ccba83df17e7040b87eec2cf60a6705fd8c852addf1fff0eff820dc3d1e7cef2db75abbe3ffe09ad1bf2879dc4af2168506775f3be3ffe0d25059285a7c143e7b6f124087eec2c2e38690fff87bec17f615bb0b3d8259c102e576f0f5f85ab4d196087eabb7c5b4c74563fe9352a5edbe3ffe4b6eadb7c7ffc86de4b6f860e856743d7e09ad2f1750dbe3ffe0ced2fd787afc2d5a09ad043f879dc2d0a1e85270d833bc10de160d040695e0c1a560b2b1bf582c2c3e160d0b0ac589af4a4de1dc904fd82eec3ff67b2f2b5e549bee8de0bc904fd82eec3ff6472f3d9795a4ae8df08010fff827c43c12090904a08287c124217a10f2c87a0414e2169104e057ebe3ffe4b550fdd87f1c164e1fa73357821fc3b1a1ead0f3b85a14eb5e) (ReplayFast.packedGroup 6 0xdae18b5e8c35c9c1a2cd71d3e72b8615321e76c570c5b2c52ae09cad970e53849c1abce1417082354110ad8e0c170c22143e32d0e0de70c78948d5e54af7670c7ffc3e32680d0ee482f24143e092543b065386182e16170add87eec3d8e17bb0eb39b6f3b1c31fff587087894164a46af050f952bcd019b0e18f52b43868d5e4b552a5787eec11f616270b0bae5843ffe164934068772417920a1f0b84922bc3ceec3212ac68c7a5f6c28761987185a7bf6c335df0fff8764d0ac20cef4eb09a0f4b33666bb069582cac2e563dc9058587c2c19160cab04d5823ad4ac19d618fff832c465ca0d0b044582c2c19161eab0fb582aad4ac30ab93be3b4f030ac3583d0b6c8cc5372c3154335ee87b1c3b8e15bb063d8259c3fce5da0d8b0c5a64bc01d1618b4c8242c3d4a70d325aa705863cca1e59326d7f9863ffe09ff064ca39833cc31f6b358d823ab5cc30aad6090739863eba6fdec730c7a9499fdf66184dd8f3b4179236150b6a9efbb4cc30b3d0f6a874f30cc315bb04dd8fbdb74c3169929ba769863eba16b50ba68309c144e16270add82eec3f761f2704b38271c134e480d04c67f1862b760c26de30d9a4cd7760940ce30c585c48123ef6d630c2af43d7a22a4c630dac7cf80609ad35e98325b28c34e1b045b791861326587ad230c230c10bdc4618fca906d308c30cd310cdb018370c3153b0e9d82cec16161f0b0645834ac1256165b045c87ce472f2c4a1041c701862d7a096305fe8aed42d85dfa18461876fb3f431da104a07be862d2a3b5b18f473e8619e20bc8c7d0c302419cab440dbd0ea304137dd7a19e17a76032f43a1a173d0c5eec3af615fb068382e1c188e1e470bf3b868410bed5a1221e9385c198a0d251a30967b410ce0c670add82eec182e1ffb064382b9c1a2e4aa71ee48272c7c2266baead0d1c3c197e34612cf69385c10ce0c670662834942b760bbb356e8305c3ff60c8705738345c7b924aa6f0d0c26b55181a1a18fff876742fae0a8f04178257c2fbe083f04bf82dfc19fefca15d5082afbad43090b332665a8610021e810b2883284156186a18aac8256475adbaa18b4ea6a83b543169935a766a86193238c924808c3243f767818f950c7a65654330c90fdd85eec2b8e1d671f6b8e87b054330d73a067f2862bea16994650829dc190aaca184d6b3286113aa8c0c650c267412161ea57250822155181e4a18b569cbac2f7dc4a1840082af43d420bd905868280c2cf9e8a18617830fd2141c8a1a79d91e74bdda09b122a6856c3214316bd0b698317414ba1e5d047787ebc3a7a086724098319b5e43161d479073c86193223c8c790cbafceaf67d7b26dd75c8612161f530bf387eed8e430a67064c8d183f64316bd041a830d4187e1d3f05ef9fd742bbd8b218fb5833ac1616168b062d854ec1076479ce190c7ffc3d4aa7c10f5fae0859a419d2184c687a34144238dce690c7ffdfc42a521067792774deba1d9520f6694863ffeb12119729f73da582087f23579e6bcd01a0a1f059299d5da781b1218fff880b44b9a15632dabb4f038243798f22c78cb93fc431fff0aa18b1e5b1820c5b0b2d8256c16160c8b04c58592c13961e8b1ee48cb948b2a15b104d8821fc2da27b6d28c6833bc10de0a850b5e9025496aa46af0fdd9e6bcd7ba0b270fd38585c3b921ec70ee3856ec18f61ee70ff39c4cc11a60b150fe282d4d07820a6322396e0863ffe4e0d060b8585c2b761fbb0f6385eec3ace30d76be08b1e418b6165b04ad82c2c1916098b0b258272c3d163dc9197291654d7ba087eebe0c7ffcd7ba43cf043f69f063ffe15f56a60967fc10fe08c355e089a6c9c19abc18f70b4b043ffee3c12e0fb4f0610de0a85152b78f063ffe7ccad1e0de95ceaf6490ec1e0c5b4c2de60c190a9e77706157a81c104de82ef411860801792082f6c2fb61fdb061d82c2c3e160c8b04c58342c2d961e2b051585cac3a962e111ee489d8c136265870650822e41a4a0838c0e0efb0415fea8c0df60c5b4cb3fea8c1062e829743cba1fbf059e8219c18ce0a670add82eec3f7609bb04938289c2bf61dc905e4bcb0412821fc110867cb062f420861069674b063fe6080b05ca87e54b16dc2c18fff877fc1216601ede60c242ceb2a1ee11432857ac161616cb1ee48b50496e9d4c18fff87bfc2bfe1e8f166c833bb09831fff0f7f857fcb3fdd8c197838b3ecdd827ba0d460e230411866b1ec460c5b4d948209a50fd28219418ca1ff704678257c3ebe08df0b6f8242c3d4ab9410b308230dba820bb72cff895c42cbe156f317f8b50410ce0a670f33856ec3f76167b04dd8291c2bf6cc410fa382c7c13aa0d25301382a1463d25c1f0f5777506f9a209bb0add87e1c3a8e09d50b4287a142ade1eaf143c90774164a1def0484966f3728308c340a0877bd1282165f0592a4503128362ff16a08219ca7b20a66c8a0d67fcef320bb71bf2af9030283090904c98ba2b7c830abd4d208c7a42a760b3b301382c2c19160b1f06958596c11721f39194b960bc3bde167d0bfe8f8fb3483562f22178a1149205ca41c800ab104f85df241855e9537415a5d2418f7d82fec2b76167b04b38305c102e5da0de20c2c941a4a15f717bf82fdb58830ced5ec07310618925b7b0f0482723688315fb04e4856841892f80105e08e8030883090b0f5285af42da6df81388087eec134e6ea1051ea01043d660c931ee88340c141266d8c020c305c2b76086714f677e062da60b330b29858f5ef0234153e687de07af021fbb3c0f75e062d7a1da70bf39ba8499c6253d0fa985e0c10861e6d0b36820742e7a15a104338319df00215bb05dd85704616a1ffb062a833a37b031ea50485a76062da662ff4400b68055d02918105998e7b43f760a090b7d857ec194e09a70bf3827243b5a15a14d00bc005f0022e99048a85f05d4019181f20090b542e9215a10fddbe004194e09a70be0876b4943dae818b5e85b4dea0217490ad0820643fd2f8010be0bb20485aa1fbb04d385f9c7bfe66d9284687acc142e1e1705dd831ec1a4e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ab0415823ac63d271c2f2d8eacc5a96273bb0fdd85eec2bf61d6744d88d1bc10ee7cd11506626c63e621ead6b1885b5c1a1e09bf065fbfac50363166116c57fac7434251610aa1b9e8449a9eeb1840085f24157aa1a10b4a8565411c631e91f52854ec3a760b3b058587c2c19160b8b0465834ac1896088b0b2d87ce41172ccb13a5d90e042d821e81065082f641562167d0534855652d41ccb1840085f2416e2177121c0752c7be628e317858792c65d6e73bb186b87eecc0f63bbd0b5e85a4c3eba16b505fe8790c96fdf0b18b6b8343c137e087750d0833b4c5fea231065f7fcc62d7a5f3b0b6977cc6f39216d704df859243ffea1a105d6aecc42a866b4f69e887874197e099b38f4a1843766388016a1876cc63e8e167b0f33940cb566315f57a98b3283166331e90a9d9809c16160d2b0af587ce586638d31045c60cc74342562f18f4854ec16760b0b0645834accd358d31ac17ae183ea6309ad0b569ceec3f7617bb4498be4c411866b4efc98c28342c922a573e68831dd0882c9318fae9b27b126309d722498325b6263a1a10f0685834d69e0a374630704c6199e0b9f47188217d59421db7665085ab489260a5ec718dceec3f761d676b18d81ec777a683324d0698c610e60c8b055d618c74342e230fd18c28442d6dba31d0d082a547b921ecb0ae587c2c2d160bab0b55888c3a463c2c12f20648c74462575cf118c7ab54463bae1163c8316c2cb6095b05858322c1316164b04e587a2ccd9df431840085a050861d4318504ae0c328631efb5ff0b490348632cfb186bb63030863803104e77e0c7b0625c7cdc18f49041791d8318faea60c787a20cbcf418c5a9c3d4e09a70add82eec3f760c1705f392c3485a9a0318642967fb80637e0f5ee8600c63ffe09990ecb823dc119e16cf0fe7828bc125e1f2f0485822142d321ea555e887554133aa8c104d685ab4156e55430ee76af4759420ab7665085ab489261dcee9e8ce0bc54ad93d18b5682cf487c61fbee1e8c9bcc14cd83d18f98984cbfba3fe61053f6f7463ffec2510f3b89dc4135a729f0677a130410fe1ea54e688765533a2086f0542b874411ca0b25050f66746b6ae2e1164508316c2cb60b0b06458592c13967f8cf0e8c7ffdf9a21ee151e087c941a4a0b25060e85a7c143ec6d10fdd8329c134e17e75028aeb443daaa7c0e368c2d1c2c2e1f192d596eb462f760c470f238329c134e17e7502887b542c168fa104c9824247bfebc610bda8ba63f9a31fff0b0ab73461a4a169ece68eb344183a7a56d668ead4412aa17550b6a87b549c1a0c17050b8585c2b760bbb0fdd8221c130e17bb646882c651021c8d18fffa9f042cc26757356e93134845e086f1ee4826c42b6216d10b48b1d45dea30bdb0bed87f6c16161f0b0645878ac18b60a2b0b95922538ea315e304f18288c3d461779048282f053f41ab518f8c87ffcf4ae1ee133ab9ab74989a422f04378f724136215b10542919342da2161d53e085b4c3ffe0bad0676b484564a21eb3060b8285c2c2e15bb05dd87eec2ff61f870ea38261c2f760b8772308287cae426d8d0af18278c1a560b2b0b95822ac3d460b0b0f858322c13160c5b0b75823ac3fd6c651062a9d8bb8ca30ad304ea824142cca1da1042a825043ee615412c5b8e084c131b251858aa48443d0e15bb0ea3944cb84a31fff0f989386c183afb11043f87a958722b451270682a6508a1b451860b8585c2b761fbb0f7d85eed46218451e42887ffc1a4a0b250b4f8287cf9a268cae428c26ec10f615bb063d85a9c3bce0aa75028c7ffc1a4a0b250b4f8287c132609090fa9a11843aa69910c7c8c5af43aa60c495dc89f3443b92d8c10f7d8d10c1886313eddc8c5af413761dbb17c1856ec17761e7d0f7d8779c2c8e846104e4855144f35c3918fffb02442c1a0bf5040682a65fd2216d50eaa85a143d0a0cef043795e0c1a560b2b058587c2c18b61f5b0ead82af4addecb113e68826ec14f615bb0b3d8779c16ce9c910fa9b92445f05fe91f748938342c2e7ba925b17ba463ffecb116a48826ec3b760a7b0add82eec2cf6177b0bfd8309c19ce1de70f8b82d9ca97a0cef05a8a5c4410de15dd050495e0c19d20d2b062a82c2c97e60c5b0fada72463b2649a1423085ff519233be123e79caac1705d491be688dfac7b29e49186418244c9d25c4918ba885b4c1a621e710bbd87dec19f615bb05dd831ec182e0d170ba39c4cc18aa0b1578087024615321fff6588938353422e7113e68826ec2b765c1f0bfd821bc2ea297118b729222bce231fff1bf59707c572a086efd88c5ab4ef321ea5618887b549c1acb11860b8585c2b761fbb0f7d85eecf9a224d4d188df345d9c1c3118fff833b59422161d788883494164a169f050f8264c1212e9113e68826ec10f615bb063d85a9c3bce0aa74230a64463b5af000f488c5af417923e3f3c45b4903e2239a110fff93394b83e562f0437833bc54ae7cd10ef0826ec3b7617bb0add82eec3f761efb0ea382bec2c2e71330b0a83454833d8611855e82b4c133653dd0acd668463ffe1e852e0f821bb94231fff0f5f85ab50982cae0e908c2774fa3d9211840082af42ae616632c5b8241415b226570f9c834ac1656172b045582c2c3e160c8b04c58316c13b616eb0fed87fad58c208630af1982642d060ac11de2620462dc2af20f808c7acc2bba5ea0e808c57d50022efe15008c7ffd65c2087ec008c2e3419dadfe0dff0cd8f461addfe1e770abf85dfc316992ee76bf863d4a79af0f8cb4f843ffe1dc905e4a1f843cee1ead619061f87e7c230d7219d87b1c2b760bc7049382e9d17c31d8d3ad77cf8612ce15bb24f774f8615a61fff7770879dd23c209670add85dec7b2a16850f42833bc10de7b1b338da79842e460ae30bd191a6c41ae57831f74834ac165670cf069982c2c3e160b650b65826ac621223c4c8f0cc35c86761ec70ee3856ec18f60c170ff393834bb41eee18f5682c649aadcee184dd829ec2b76167b0f6382d9c2d7a30d70f468263411ea3d06dd70c7ab4879d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x154f0b5b91c74cdae1dc905e485c25b052174f0ef285b650ac2331504e2a50a42b0a398506358cb942d160a8aca14c2b4d4342558d45708c7a47b922c8121bd760a62da6d4f10f5982a8c7e31c8298fff8258c1372b6c90fbc826143e62efc90fa9aa3243b2615ad0ee485c25a391efc98400a868412265f0d0aa185d4c184a174f0ef285b643b920bc95ae49696c2e1209f17ee48a1e483ba29110a9d82c2c1a560a6b042982ce4efba174113a27f7263ffea1a10ad682c6c16160c5b0a9d8c61463d2c160dae4c7ffc3b920bc90b84827c5a39215ad64e48b1e418b60b0b05359df74d4cdc9c9d0d09696c50f2df4920ee747261636171b0f8d82c2c3e160c8b068587eac2ad60c5b0b3585cacb07a2c79242d95e0b6d93154f0b4285adc2f920ad30b69a8684179209f146648334c2e8a15430ea787994ab1a8ae176848c7a47b920855566485d3da9e21eb304d9821a44e6a0d32d664c5f25434237bcc664c244cbe1a15433d2d9df7414d6166b14dd82c2c3e161e6106858316c165675ced464e86843ea60cd30ba28764c2a861d4f143c82c9483ba1dc92d2d85c25be93722f1488a5525f891af4985e7a18c42d6e1e994178859543aaa1e850b428793c2a9e17230508907bcb476e5496a24a8684f3b21ea90fdd85bec2bf61e470ae38772417921709472487d4c19a61d930aa1a0cc4b4b639917e248578d2a9316d977d079527434279d90fdd85bec2bf60c470f238571c3b920bc90b8487aa51c921f53066985d143b2615430ea7879954c9231e90e9d8fba43e16fc490eb5960f31c93156d04c692e6c2ea61f750612829234c930ad350d08334c2e8a15430ea79696c3cb20ae324ad85e8cc9b6174f6a78b09241a66fc491f74709262da609b358787f1262a760b3b05858322c1a560a6b0445821ac90b5f449c3189e87368931fbb61847512743421e8b1a729de6348931e975460711261932d608c224c33c415e27d12dc24c93fc1375d849867882bc42b91e8498b3087ffdc7121f11044882a442f521d97066b830dc12168049850885a64152e86310aeb94374b3da1fbb0eb38eef4c0f616bd0b69a2e2557120bfd044987ad416061eb30fa6bf184182dab898b6985bcda7118b898b5e823d414860b2ce9c4c2bcc2e599389ab1e8af43c71316d30fffbb6241216160b06058757d38c21eb2f6c4e66251b1208cf36ca636276b12179f58b06d626db2a3ef7050885a6413760bb70adda18c410ce2d410b2f666263ffea1a105178757c147ece8918f4854ec16760b0b0645834ac1116165b458485a7c58f2659af744e18c55cc2eeb0e744c7ffd4342c4891f7b8284516121543163c826ec3b7617bb053d8e9f494f61e770b4f8316c14b6165b0add82eec3f76167b058587c2c19161de7069385e9c13ce161705b387dac2f9609cb059d8334c7b92ff314f848287b891388890fffa18c43cee0a1150d0b4043d1131fff50d0af7443d7d8889d0d0a80447dee17bb053d87eec2cf6161705b39383461ae1ea5508467c262f9216bd0569a86843d5208690b5482f9413122c810699855cc892e153d05a985b4411ea0a430f966ac262d0a1e8535c162c267deeb9090bdd825542eaa16d50fddb1b4386130c99186460c279e421fbb0bdd8571c3ace82a0f684c7dac11d60b0b06458342c18b67d40ea84c2af5ac120a7d7b04875dd1c128e310edf6e4262da63ef71def826ec2f763a7d0add87eec3ca61de70b0b888ac3d65a10984dd85eec14f63a7d0add87eec2cf61de70b0b82d9cdb418e098afaab283ec1379c96fd097babac130801055eb1fc577e215d50eea82f542faa1f57050787b3c3b3e1e3f0f0082c043b7a1fbd50d082215501217b73ce48277d58121ddf0b56b1184ca69ac0991e48badc3f7609a71a308219c18ce16670add82eec18f60c170ffd8289c15ce0cfb2dc16a0263e629ff10eefb92c5434209df22e08230c3dc20b0d0af582c2c2d963dc931ba67fc743420b8d0f56994d47b9216cb0585857ac9b2a09df0f708a1938fe309990b679f455e861bbf18442b6fc62d7ac1314378820d4186a0a350b1a9ceec3f7609a70b69b6cc4d0667ec12c1987acc10ce1e3d0add8249c125a15f3066e827543ad20b6ccaf8c258c3f6ef9f10b6193a543ecdf9f1ecf8ae7c6cb7a0bdeecf8e8684ef3237e56918833b5a3e208d3274a85f9ba3e316d3577887c7c1a4a83310eb79e7641a621fbb353e8579c6a35aef18b698794dd0627ec10f598305c2b761efb04338779cf5fd86f18b5eb96c43f320859062c829642b2e1f770697856042f020b7d067ea0bc3c5e309630bb38779c531582f1b9dd87eec3af615fb06238791c2d8e1f670af385f9c2c92d0f0ea78c794c122a0c24f278c272c59e220f8e278c550c58f208d3062d8796c3b260b0b0b45834ac3ed60c6b43386c3c6d0661eb2e878fc9c5d4e2c0f105088935381e316b70f5682f3c999a346133738219c18ce15bb05dd8305c3ff60c8759b8a06c54342db710fca8c7a4b4ce4a66edb8e868596e23dc9457091b9b96e3a1a125339699ce5cdb3718b69a86842a862c79047182d8c11a60cd3062d8296c2cb61e5b04ad8764c16161f0b064585a2c13160d2b0f5587dac3ad61ebb04e582aac16760c6b0f458f72465ca9e710ba7a19c42a9e0ab915fa87acc1526ec710ea79df1c3c9d9e718be482b4c2da6a1a10f2987acc10d24d2104d985aa42bca224b0699619c62db21de50ae2834e4ce9e0854f538e868449aa0a11491885adbe4e315cf663885845a4619271d0d0a67447b9216cb04e58772c16160c8b04c59c73bd8e31ee50551825e398e3096350d087cc4118616c304698334c3b26cfb13373aa1c42cc237e51848be0c42a9da871d0d0908bd1662a1a133178793d4342efb105e7958bc2a9e579b15fa8585419da0b52f7d8dc87c7c623460e7d8c5b4d434216ad589882f3c68c259ed04338319c2cce1e670add82eec18f6167b060b8321c19f61f473373952f42a9e68c3069582cac2e560b0b0f858322c19561dab0ab58316c2a76) (ReplayFast.packedGroup 6 0x15bb063d8249c182e1667201c64d6786b216ff51acf75642d7dc35984cebd1657bd2855905df775663d3aa7e8ceacc2275e8b285590b4ca55650c62a2590f52a11632ab3a1a10b30828448e1e1576c2ace86857bd2d6990b30828448e1e0b76d4ace86843f5209370f9b87a75d9321661050891c3c152dc15985caa86852cb2be5985d485e3c161e169d6b4c859848e1e0a11065b6d9662c2a6dcf0b7b659678cb21ed70f8eba9638cb3169d752c87ea4126e1f3743f4b5a63d4b3f459662cbd3a394b315f50acebc967d092d698d92cc2c941a4a0c1f124082a7b44b382594318855db04b3a7e96b4c82efb78b31fff04ff877fc2afeec990f5f731663efe16ff53f47d1663ffe1d5f046f87b7d6231e45985e4877242b8e9d20c22ce8685a89225b30b6a85a143d0a41ef0b77829bc2e46f7990aa187d0c58f20cd3062d8244c16160bdb045d87b8c59120b650439825753061f799d0d09273c8d9e2879459082f6c2fb61fdb058587c2c19160cab0ed58206c1236153b04d58786c1976172b52cc82c941a4a1e1f04cf892043f760a67065e822f412ba0acd0ac699685c6d21e350f16889a34b33a1a14198b2fa55d32a4190f0fbc6642b1a5c2f04cfbefa44901f199840082b4d4342094d0aa687d043d021ed9069082ce4d62a23b50ed99073b5d330801054a826542cf2093939ed75a662d7a16d30fffbb2643bc60c130b0982cdc3e6e084f052787cbc15be173f05ff877fdb9320c85714ce18c43cfe090b414cf1c843f7609a72f067726616ee1e99340f7b2663ffed49904d282d5c101eefe10aaf752663ffeb8990b9b8313c2dbe15ff7c4cc242cdb29b8998fffac2643c6e0b8f0faf87bfc12160c9932e76c267fc3208850fffbac643f021e110f8882244152217a90f4b8765c19ae0c370b4cb69842bae8631054b859c48cfa177b067d856ec18f60c170b33960cbd6331fff708cb4c643d1e098f0517b0863a633f1190eb8833c415e21ef10ed4823dc3c1ec5190f8787d742d6a0b6d0b5387a9c2b760bbb04b38271c61ae098ce28cee4643d328631065b6e46712320cd513008305c2b761efb6c24624670c321ec8f88cfbf8562331ff7046785e7d4fd1e1198fff85a5c3aaeefe1041b7f8663ffe0b05056a85b543eaad6190f0885a5c3aae5e01041b758663ffeaa190ed48263d9f4286198f7d857ec2b761fbb060b8299cb065aa198fffb506524321d9704679973c145d92198fffbf064186ec2198eaf828fd8831fc19fa0c87c4415220cd76d308575d0c62463d054b7d0674fd2179f2f00750663ffe1ff7378087a3b48330b253c67710663ffea1a1500882e350c621e77054c87a953fd280190b6aa90c496aa1fbb0fe382c9c3f4e8be0c00cdfef596224e0d4a1899f633fd309bb0bdd829ec2b761fbb0b3d87b1c3bce161705b3b6b834fd315a963f4c26a57bd187e98f52ba123f7d31fbb0533822f4197a17dd04ae9b33b97d308010be4a86843a8208510f4085aa4590e17210ff29ac541671bde98b4ca17a5ad420cbf101788f243f7615fb048587a94bc8216613e68bfac410ed85e9c318b67a497ea5dceecf4c21dc1216559af4f4c5af43ffe0835061a828d43f3e0c3f0b1f876043afa15df0b4ca8685d9d2863105efbec84405e23c90b3087eec2bf60d0705c38311c3c8e15c70bf38323412161ea50aa18d18418ce0bbb0ffd9cf9cc02e40171ee48272dc9e2206545708322c2cb26d17044599aebd9d36b9b0fdb6b3a62da60c5d052ea9983e9d3a1a10bf985a542b2a0b950fca8c7a47d4a153b0e9d82cec2e760b0b0f858322c2d160c2b069587aac2bd6161b04cd82f6c12560bab04458596c2d560a1b57b4c5af42da6da690b7e85f0c3f860c23163cba5a5dad2166119728df942d3215770adf87a95ecc23e0d0b4285bbd86d24e0171b4c23ec5a1a0a70e1b4c20042da21e31307e825042e427ac0f6b4c95e4cb3675cf045c87ce42dde099f0f0f8596415b2e0690b0a829bc150a08e518e8825e3d2d3eda90adfae9a42aee1e997734859847dae2579045c87ce42f7616ef703487eec2d0a59d8f734e86843d4a3e0d376e85a143d0a0a7f0b77829bced2a1723059c8ba142dc5ba6999729ed3bb4d316bd0b69b11a413fa0a130f09bf1a43d321ea54934caa343bce15bb04dd9f344d03dfc6985bb87a94551a1de70add8291c58f232e52dee8faf4cb361eef056c97df42b3dc469963cb01a441ae431b2d609d73c11721f3922c8b81a5a0d234456224741a74342ee896960781a6100286a1055e701a610020abd53d485a646fcaeda9194b9966c11721f3912bc826b48b22d60943508d1134f5316990fff9ad3c175a1e1cddd4c5af43ffe1e410fcc8216418b20a5905cb833dc159e0c2f0b1782cbc195e15810bc082df419fa099d7ad47b6a7434237e50f9c9966d8661f5a98f528242d0b520b050642b58243d3216b6c2d4f32a42b9e08c354d4ad124188e66e6d4d4c258d4342e2a90b5b984cc3d3282f10f4285a143c9e154f795482fd4101a160d2bc18fba4f3b20d2b05958c7a43f760b0b0f8587d9c2fce0c5b0fad8756c2d860cd304698244c3b26373746487caa743423091143c8df9483b9e2a9d0d0826b459b21ee16960998bc2a9e1e4f0b4c82a1505e1cca98afaabd24171acf210fdd857ec188e1e470bf385a6505e24ccd0b2a875551c521661605482c941a4a5a3b0ea785d3c2d6e6d3b7a24702a74342ed290aa785a14150a16b70f27bd12468c208670633856ec17760c170ffd8321de652ab290ba7820942e924a670fcab6dc35653a1a130138c7a5b6e1f329963c87d8c18b6165b05858322c3d560aab055ca74a4f78e1d4ece94c7994efe9ed298fbcb94a41372fa3104b187cc4130a6e490ac3794a743421e4f0f4285adde892346104338319c2b760bbb060b87fec190ece290ba785b64662ade2972789b07c7b9231e92893778a616c608e36278822c57461ce29ec1492e9b1c530acd1a308219c18ce16670add82eec18f60c1706438561ccdcec8290f2782a143d0a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab050afaa0f44183a090b422487a943df609fb0afd82fec2b760bbb0fdd859ec148e09670f7387a9c14ce08177582832f4117a553d0b6992eec4519eb05f45c85af3560bb7b9058772c162d7a16d30fffba0142dfa0ab30b1b824bc12fa177d04ff87a65c40a15bf737c87894192a1e950b4ea868412160d2505928267c3c3e0a111f06b3de44902f6617ee8875542d0a1e85065e822f43f7616ef0537825742e46680d04fd877ec17760c7b71b483024108e1dc70b68878b43c620a8d04a0878d42a82162104628244d140a15591b9b8a1d54c620b5ac502e8685a772bf7905859da4c5911e2058afaa0f44183a090b6e0287895cdf1dc05f37c8258c164a1e1f4202856ec13767cd13406907bc3bf60c7b0473b6013080b09630bb38779db00b16c304c98334bd00b16d30fffb4fe418ba0a5d0f2e82f5c3f9e0c3f0abf85ccc3e661e994bdc857d507a20c1d048585cf410ce0a670b33856ec3f760c7b04dd857ec19f61ea550d0a4f44f9a21dc905e4ac96460aa5c1f0f4287ebba7f31fff737c87895fbf216cf6d7c828bbfbf39ef90f4cbd7e411aecdf95bdc85b5b9bf3a1a125499f00bebf3def9769cbdae4183a85f90485b45e525b185f98b69bfbe43f4a0c650f6f8242c164a1def58fc9f3450281b1f984dd856ec10ce0cbd446087d742d5a165eff7cc242d24d27c1aef7cc57d54b719ef98fff877fc106e1d5f0b1fba2242bea159d4b7ce0ee578b1e6f98fffbabe5e5f216cf0517824bdb5f3d5b95bdc8273bd5f308010b808755c2c6ead78f97cf8be42c1e1f9f0e9fab5e3c5f39c79417c8763dd8f182f98b5e85b4c3ffef7790be18308c13fe1e990485b03e42beac8f90b309f3442f761fbb507ca86842d5ad44941989707c508a59d8e47ce86843d4a3e0d0f42829bcb83e16ad507cd447c14fdc0f98adf87a94142252fedfbce868415c62fe90bed82d947efdcf79853387eecb481f779f63cb9de41332159745dc79de63ffea1a156bc8755c119e179f0fcf8757c3dbec9b90f4cb71e578f2090b060e87a948a0616850f42855bc3d5e5c1f0b56858348286165ed6bcc7ffd6af21dff041bb01e36af3a1a10f4ca45e42baa08d70b67822fd9372dc790485830742bead1792e0f856bc3d0a1ea56df8745e62d5ab9f0c8bcc5af42da64a33050987cbc2e7e157d0fbeb26e412160c1d370fa59e43d4a7cd11140b8bc32cf315f55bdc799e7434216d73e0188f24bc922eb70fdd8269c68c208670633856ec17760c170ffd8289c15ce82790faa96e0b04f386f10eaaaac2378f31ea575dc771e73a729c79860eb26e3d8f308010be487ffc19020a810b9487ddc3fee160f0f478213d93721e99060eb21e565420d0f1e179f0bb90f3907910178badceb7aa8c10687641e62e1ea8d90afaaa30380f30a2f051f858fdd112c9b90afa87a956b71afb98fff858fc3a7efbb90aef6dee63d3a0a116b4c65ee62dfe16bf05eb8323c3cbea3b8fddcc575415ae090f485c66ee62f3edd58f5dcc57d42d3af258e5dcc7ab56eb18bb98f67aeea3e7731e9d25fab5a63a77308010685a56e43d01a3b98fff85a3dba7183b98fff8263c3abe8b390f52856751612dcd0e6dcc242c2d3a8298fadcc32659cc1b5b9860ebc963ab7315f54018656e63b560c5b671c696e62d7a090b0b4eaa6e413fa2a8d6b4ca19843bcda9b9f06cb756393731fff595c857d53572beb90eb88263d07a2dab9065b606e62d32099d26896fae63ffef6b90ffb8323c3d1e1d8f0427a04e3ed731fff5dd4beae413fe1dff0eaf858fc2afee888fd5cf94e4b93edab984d6a78e3357308010fff85c042d2e0837059bac4e365731fff4a5c85a5c2b2e1d57046b82f5c106e1637059b85b5cd63e169d6b4cb52e43d5a830904eb752e7e5420c96ca5cc7ffde672bba9769ca22e41752098f6c5cc242c2d3ac8b8f45cc9e6de0020bfce45cc5a649a5988b98fffb82e42c7e1d3f485cc22fdc1b1e0b98fffa5ce413fe090b0b4e85a643d4a52ff05088fbdc2aee17bb431887eed8e420a7ecb9cc5b4c3ffecb390459877fc1216169d6b4c87a947deeb849154672ce77a728b398f52b2963e6731fff0eb887fdc191e1e8f0ec78213c1a1e169d6d506f4e63ffedd39eeac855fb3a73e9e953f47b4e63ffe1ebf0aef856fc2d7e0b0f05dfbc4e32a730937471c794e7627215df0adf8317c2d7e15cf0b6bbc4e4190a08770f4ca24e63e3a6b4ef89cc7c758fd1b139c1e8bf8e4d9fe0c972e7f859dd02731f1d6d507f8e6190a09ad358fa78e743421ee12887a8f039c733679055e638e63ffe08410620878443e220891054885ea43d2e0b57061b878dc2e6e1f3705c087c74110aa8396e1c85ab4135a15d7054b8242c3d321ea574ec9384bb8731ed75c4c8242dd07287e9461cc7894164a0d250b2b8255c142269ad054b87eec3d5a0a670b0b89f542bade839846aa01235073a9d90aeba80e43daed6990485bd12414220a96d01cc57d41216169950d087a956fb237e50f708c244152e0c570b429744b6fb3a1a173ecbe764845de7d9855ea8685cbb2d2c113b8a49c4a1ba59ed7cec87eec989a6add0b638f724f69eef510695822ac2bc609e305858262c3d460c5b0ff585cb4165a0a3d063a827d450ca0c831f8a7976743420a977cecb7b6573b1f9d985929494b73b3a1a1331787e5dd3b31e8536896a767434277995bac857d540620a97048587a643d4aa1a11bf2b5b64172aded998f4854ec16760b0b0645834ac2bd6b6d98b2dbb6a3adb3a1a17d6ca0cc4cc5e0c571a22a6d63f5b316bd05928595c121209930676a4e243f7617e71ee88da1c7bfd92d98b5e820d4146a16350fcf830fc117e1d7d047e87edc12161e990f52a57c43d0a16850ad7875bde5520b250bf78c324132609090fdd8269c3ed9a8d9d06c82b5c2c1e090f0e9f822fc2bbee0d98b8eba7a341b3b7590eb887a5c3fee0c8f0ec78213c1a1e171d67acf5a642d324395354b6dd674342c1595f2c85b4d76b20ab3049ba75642b7dbb59c9acaa5643dad9b598f3885dec19f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccf0ecf82e7c3cbe155f05af85d7c19be0adf4f928217c12160885523085a657dca1f5540f2ab2843b6d81e5c1e883074f835bee5c49c830743d4ac130f772f1394183af6e50acbac593edcb1fff7d728335c186e1e370b9b85a75974a1ed6fd72c7ffdc5ca1e0f04c782e3c189e1e9d05878230d3a4a83d10642832dbc5cb1fff4672af3943bc6aba50aff6f3963ffe099d0f7f828fd974a0c9d0f5f633963ffe1ec3049f85ffc13fecba50b4e856fb89cb16bd0b6987ffd8f4ac9650b7e87bf43d860ab30b59824dc2f1e093f0bff827fc2d328f650642b2e950c6215bf053fbf7447dee090b224e63d961002a1a10abbb2e942b7e0a117ee8822153a4af4e90aa18b1e418b60a5b0b2d8256c3d4a090b058587c2c1916098b7b30a11644b6641ef045d82eac13960b3b0f4582d8c3ec61685066985bbc122641cf54b287eedc6d216d10f1887fe412821ed93d606a5962bf6e458e4b2fc594185e8ba4f8b2e459562cb1ecf0457ace9322cb1fff57328783c131e0b8f062785a65974a0b0f0485934b35ccb1fff593287bfc2bfe1dff061b828fc2c7e9a650f3bb2e943ffebc59050887afb34cb1fff0642a74941186bc5941dc87afb64cba0654a32a09942e7e17b70642a0e9304cb16bd0b69aae943bc60c130b0982ffc16ee0c854e928230dc5320bbeca32c31042f520cd70f1b85cdc3e6e8e39054b832142d3208c30f6bb5a650c62090b0f5295d751872ebb8d032e7e9418820cd7471c8230d6f721ed6cfd2ebe942e7eaba4d7d2c5af5574a09fd0ef182ffc110a9d250461adee4177dc7a58fff878442d2e1597041b858dc166eaba58442a0e93974b0885405262e963efe088569d26ce961a5ebba8e9d2c7ffc3fae168f0abf85bfd074bb5a505eb8323c3f9e1fdf061f85dfc15fe9d250461a8d636b4b080144d285a04132e1777046785b3c3c5e172f6adc8273c3d3ad6990485b3893134b0abd4b52829f42dbe1f3f5b52876fc1216169904ce87a95aa121d556650826b42d5a1d772aa1859fb6d4b15f5137abb8932d4b08017552822043aae08d7051ba749411869f250b6b7aa96157a8ca5063e87d7c2a7e16996652857d41216099d0f52b6fc43aaab7a104d685ab412ee5543063f73297e77209bec652f12943fee179f0fcfa749411869bb9062f71297fe4a15f55052a029410020abd0aea8775417aa17d50f0082c043b7a1fbd0461a3c93414b08010540a029611869d24ff92fbc942c1e0d0f4f92c7a75f131ef25d7dcaea8413bef138c792c277c12161f1d619285edc3d321ea56a8487555564af7790fca9550d4342d324d592e86843b2a0d250b8fb8c95a64b1ddf0b5692dd3c64b3db104389706b864ba1a104d685a643d4a60df5e60674963ffea1a171a2a4d15624a1d71067882bc43b520ba90b4b823dc131e178f0527832ddb1720b0f04d69b8bc3e1e1ea540dc6c4963ffed625046785b3c3f9e0a2f049787cbdab7209cf0f4ebb897ad32169925fa738963d4ab90975dc83494169dd6258b5e85b4c3ffefc25057e85bf4156616370ec7827fc2aee9225729c856fc183a09ad0b4caa303244b15f565dc829fc3d3a090b7adc7f0963ffe8fc50eff820dc3d1e1d5f0b1f855fc3ceea0257212857d52df1e4258fffa86843d7ee88904d685a542b2a0b950fca8c7a47d4a153b059d82c2c19160d2b0445ae9a3404ba1a1060e85675da72e88904d68c7a580620b3b1f088b8431f8b16d360e28317414ba165d0f2e82f5c191e0c3f0b7f859dd978a0c1d729c857d52f71cbc58b5ea86854fd215f504d689dc4dc5e1fbf0485ab3a410ce0a670add87eec2d321ea506638249c2b4e1d7b6ee085985a582927144e2876541a4a4e1f054f834b42e5a7a9305d09a4f3138ba1a126269ab747b924e1f0ad885a45d141c1c5db6287fdc2c1e084f045b826759d8acf59068773b162bea09ad0b4ca91236d8b16bd0b69a8684133abb4547a2857d41216b2c506098284c16ee09ad3717879fc3d4ad720d962e8685198a0b9518f4bd3a42a760b3b05db82c2c191609ad0695857ac1116b6d8c662f93143f3e0bb704d685a659941e4c5f46287edc2d321ea52f20a11059942c9311dab7a317434209ad166ca49c5a18a1ea56062743162b5e1d6f054287a958891c0c58f7085a654342dbf12917b3c843f76a1a14bd0afb031e8b16bd0b69a74e5da7209fd06098584c16eecbb966dc879fb768b1d57046b82cdcd63e0c970f56826b413ae16d75d30b4583268b1f3141a278d163f021fa90ecba54e3068b1fff50d0a1a142fe616950aca82e543f2a31e91f52854ec3a760b3b0b9d82c2c3e160c8b0b45830ac1a561eab0af58586c13360bdb049582eac1116165b0b558286d988a16410eb8876a417521697047b8263c2f1e0a4f0f4ca9914183a169d270dbb4e34c8be2450587bb2642cc275cf3013895e43e7208b90efb916442fee09f7703485a156cb1e2459bf2895e5db521f39045c827dc2d5ae0690b429ac4c3e1dcc45f2c2857d500624e1b060ea2e143d3298450b6982acc2d6616370ec7bd3a3308bf0450eab8235c17ae0b37733c7c1162da6c0455fc2822cc1966084f7a74701162c1e1f9f061fabda37f0b8f850ffb8323c3d4acca11e17979031f0b16d37dc2abda418ba0a5d0f2e85ccc3e6693d176d47ee163d4a37e50f9c822e472f2e06914229140b170b1fff04ff877fc106e1e8f0eaf855fc15321ea51bf287ffc3e7208b91cbcbb6a5c0d20cef0b569abbc10dec491043f796163ffea98504ff877fc106e1e8f0b1f855fd16721ebed4c2c7a64d02a81850eab8235c17ae1637059b85b5c2d3ad4b8c0c2c5af5dd0a16fd0ec7b19642b7dee85db42a3a142e3aed38c742fa964117e9d38db42c7fdc2c1e0c8f04278343c2d3ab2a0c342c20043ffe94850640875c43fee160f064787a3c3b1e084f0f4ca8a156f720d0ed142c57d528c2f779060e8242c3c4a86f10b2a83494164a0bf70afba3e45af42bc40ca42c7ffd960a1641067882bc42de21ef10ed482ea411ee098f0bc78293c3d32) (ReplayFast.packedGroup 1 0x3ffee3e504cc8765c11ee1f4f0517824bc3e5eaba4f1f2c5f243ffecde50eb887ca43d2e1f770f478763c109eaba4e6f2c7ffdddca09a50aab82d5c101e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| neg 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| neg 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| neg 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124)) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b65 : f 65 = true) (b76 : f 76 = true) (b77 : f 77 = true) (b78 : f 78 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 87, 113, 120, 131, 153, 155, 157, 168, 193, 207, 208, 213, 249] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| neg 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 131 ||| 2 ^ 153 ||| 2 ^ 155 ||| 2 ^ 157 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h157 : (2 ^ 157 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h87, h113, h120, h131, h153, h155, h157, h168, h193, h207, h208, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 157/2=78 by decide, show 157%2=1 by decide] at ek; simp [b78] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b78 : CertH5.Sinz.extAssign p w 78 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b56 b60 b65 b76 b77 b78 b84 b96 b103 b104 b106 b124
